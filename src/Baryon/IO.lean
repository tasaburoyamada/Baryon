import Baryon.Core

namespace Baryon.Binary

structure DecodeResult (α : Type) where
  val : α
  rest : List UInt8

partial def decodeUIntLEB128 (bytes : List UInt8) (shift : Nat := 0) (res : UInt64 := 0) : Except String (DecodeResult UInt64) :=
  match bytes with
  | [] => Except.error "Unexpected end"
  | b :: rest =>
    let byte := b.toUInt64
    let val := res ||| ((byte &&& 0x7f) <<< shift.toUInt32)
    if (byte &&& 0x80) == 0 then Except.ok { val := val, rest := rest }
    else decodeUIntLEB128 rest (shift + 7) val

partial def decodeIntLEB128 (bytes : List UInt8) (shift : Nat := 0) (res : Int := 0) : Except String (DecodeResult Int) :=
  match bytes with
  | [] => Except.error "Unexpected end"
  | b :: rest =>
    let byte := b.toUInt64
    let val := res + ((byte.toNat &&& 0x7f) <<< shift)
    if (byte &&& 0x80) == 0 then
      if shift < 64 && (byte &&& 0x40) != 0 then Except.ok { val := val - (1 <<< (shift + 7)), rest := rest }
      else Except.ok { val := val, rest := rest }
    else decodeIntLEB128 rest (shift + 7) val

def takeBytes (n : Nat) (bytes : List UInt8) : Except String (DecodeResult (List UInt8)) :=
  let taken := bytes.take n
  if taken.length < n then Except.error "Unexpected end"
  else Except.ok { val := taken, rest := bytes.drop n }

def magic : List UInt8 := [0x00, 0x61, 0x73, 0x6d]
def version : List UInt8 := [0x01, 0x00, 0x00, 0x00]

inductive SectionId
  | custom | type | import | function | table | memory | global | export | start | element | code | data | dataCount

def SectionId.ofByte (b : UInt8) : Except String SectionId :=
  match b.toNat with
  | 0 => Except.ok SectionId.custom | 1 => Except.ok SectionId.type | 2 => Except.ok SectionId.import | 3 => Except.ok SectionId.function | 4 => Except.ok SectionId.table
  | 5 => Except.ok SectionId.memory | 6 => Except.ok SectionId.global | 7 => Except.ok SectionId.export | 8 => Except.ok SectionId.start | 9 => Except.ok SectionId.element
  | 10 => Except.ok SectionId.code | 11 => Except.ok SectionId.data | 12 => Except.ok SectionId.dataCount | n => Except.error s!"Unknown section ID: {n}"

def decodeHeader (bytes : List UInt8) : Except String (List UInt8) := do
  let r ← takeBytes 4 bytes
  if r.val != magic then Except.error "Invalid magic"
  let r2 ← takeBytes 4 r.rest
  if r2.val != version then Except.error "Unsupported version"
  Except.ok r2.rest

structure SectionHeader where id : SectionId; size : UInt64

def decodeSectionHeader (bytes : List UInt8) : Except String (DecodeResult SectionHeader) := do
  match bytes with
  | [] => Except.error "Unexpected end"
  | b :: rest =>
    let id ← SectionId.ofByte b
    let r ← decodeUIntLEB128 rest
    Except.ok { val := { id := id, size := r.val }, rest := r.rest }

def decodeValType (bytes : List UInt8) : Except String (DecodeResult ValType) :=
  match bytes with
  | [] => Except.error "Unexpected end for ValType"
  | b :: rest =>
    match b.toNat with
    | 0x7f => Except.ok { val := ValType.i32, rest := rest } | 0x7e => Except.ok { val := ValType.i64, rest := rest } | 0x7d => Except.ok { val := ValType.f32, rest := rest } | 0x7c => Except.ok { val := ValType.f64, rest := rest }
    | n => Except.error s!"Unknown ValType: {n}"

def decodeVec {α : Type} (decoder : List UInt8 -> Except String (DecodeResult α)) (bytes : List UInt8) : Except String (DecodeResult (List α)) := do
  let r ← decodeUIntLEB128 bytes
  let mut currentBytes := r.rest
  let mut res := []
  for _ in [0:r.val.toNat] do
    let r_item ← decoder currentBytes
    res := res ++ [r_item.val]; currentBytes := r_item.rest
  Except.ok { val := res, rest := currentBytes }

def decodeFuncType (bytes : List UInt8) : Except String (DecodeResult FuncType) := do
  match bytes with
  | [] => Except.error "Unexpected end for FuncType"
  | b :: rest =>
    if b != 0x60 then Except.error s!"Invalid FuncType prefix: {b}"
    let r1 ← decodeVec decodeValType rest
    let r2 ← decodeVec decodeValType r1.rest
    Except.ok { val := { params := r1.val, results := r2.val }, rest := r2.rest }

def decodeLocals (bytes: List UInt8) : Except String (DecodeResult (List ValType)) := do
  let r ← decodeVec (fun b => do
      let r1 ← decodeUIntLEB128 b
      let r2 ← decodeValType r1.rest
      Except.ok { val := (r1.val.toNat, r2.val), rest := r2.rest }
    ) bytes
  let locals := r.val.map (fun (c, t) => List.replicate c t) |>.join
  Except.ok { val := locals, rest := r.rest }

def decodeCodeBody (bytes : List UInt8) : Except String (DecodeResult CodeBody) := do
  let r1 ← decodeUIntLEB128 bytes
  if r1.rest.length < r1.val.toNat then Except.error "Insufficient bytes"
  let bodyBytes := r1.rest.take r1.val.toNat
  let r_locals ← decodeLocals bodyBytes
  if r_locals.rest.isEmpty || r_locals.rest.getLast! != 0x0B then Except.error "Missing 0x0B"
  Except.ok { val := { locals := r_locals.val, body := r_locals.rest }, rest := r1.rest.drop r1.val.toNat }

def decodeLimits (bytes : List UInt8) : Except String (DecodeResult Limits) := do
  match bytes with
  | [] => Except.error "Unexpected end"
  | b :: rest =>
    if b == 0x00 then
      let r ← decodeUIntLEB128 rest
      Except.ok { val := { min := r.val.toUInt32, max := none }, rest := r.rest }
    else if b == 0x01 then
      let r1 ← decodeUIntLEB128 rest
      let r2 ← decodeUIntLEB128 r1.rest
      Except.ok { val := { min := r1.val.toUInt32, max := some r2.val.toUInt32 }, rest := r2.rest }
    else Except.error "Invalid limits flag"

def decodeGlobalType (bytes : List UInt8) : Except String (DecodeResult GlobalType) := do
  let r1 ← decodeValType bytes
  match r1.rest with
  | [] => Except.error "Unexpected end"
  | b :: rest2 =>
    if b == 0x00 then Except.ok { val := { type := r1.val, isMutable := false }, rest := rest2 }
    else if b == 0x01 then Except.ok { val := { type := r1.val, isMutable := true }, rest := rest2 }
    else Except.error "Invalid mutability"

def decodeTableType (bytes : List UInt8) : Except String (DecodeResult (ValType × Limits)) := do
  let r1 ← decodeValType bytes
  let r2 ← decodeLimits r1.rest
  Except.ok { val := (r1.val, r2.val), rest := r2.rest }

def decodeName (bytes : List UInt8) : Except String (DecodeResult String) := do
  let r ← decodeVec (fun bs => Except.ok { val := bs.head!, rest := bs.tail! }) bytes
  Except.ok { val := String.mk (r.val.map (Char.ofNat ∘ UInt8.toNat)), rest := r.rest }

end Baryon.Binary
