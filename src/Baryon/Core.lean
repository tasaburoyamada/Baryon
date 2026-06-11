import Lean
import Std

namespace Baryon

/-- WASM Value Types -/
inductive ValType where
  | i32 | i64 | f32 | f64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- WASM Numeric Values -/
inductive Value where
  | i32 : UInt32 -> Value
  | i64 : UInt64 -> Value
  | f32 : Float -> Value
  | f64 : Float -> Value
  deriving Repr, BEq, Inhabited

instance : Lean.ToJson Value where
  toJson
  | .i32 v => Lean.Json.num v.toNat
  | .i64 v => Lean.Json.num v.toNat
  | .f32 v => Lean.Json.str (toString v)
  | .f64 v => Lean.Json.str (toString v)

abbrev StackSig := List ValType
abbrev LabelStack := List StackSig

/-- GADT for WASM Instructions and Expressions -/
mutual
  inductive Instr (L : LabelStack) (S : StackSig) : StackSig -> StackSig -> Type where
    | nop : Instr L S α α
    | i32_const (n : Int) : Instr L S [] [.i32]
    | i32_add : Instr L S [.i32, .i32] [.i32]
    | unreachable : Instr L S α β
    | br (i : Nat) (target : StackSig) (h : List.get? L i = some target) : Instr L S (target ++ α) β
    | drop {t} : Instr L S [t] []
    | local_get (idx : Nat) (t : ValType) : Instr L S [] [t]
    | block {α β} : Expr (β :: L) S α β -> Instr L S α β
    | loop {α β} : Expr (α :: L) S α β -> Instr L S α β

  inductive Expr (L : LabelStack) (S : StackSig) : StackSig -> StackSig -> Type where
    | nil : Expr L S α α
    | cons {α β γ} : Instr L S α β -> Expr L S β γ -> Expr L S α γ
end

infixl:65 " >> " => Expr.cons

/-- WASM Module Structures -/
structure FuncType where
  params  : List ValType
  results : List ValType
  deriving Repr, Inhabited

structure AnyValidatedBody where
  S : StackSig
  α : StackSig
  β : StackSig
  expr : Expr [] S α β

instance : Repr AnyValidatedBody where
  reprPrec _ _ := "AnyValidatedBody"
instance : Inhabited AnyValidatedBody where
  default := { S := [], α := [], β := [], expr := Expr.nil }

structure Func where
  typeIdx : Nat
  locals  : List ValType
  body    : AnyValidatedBody
  deriving Repr, Inhabited

structure Global where
  type    : ValType
  isMutable : Bool
  init    : AnyValidatedBody
  deriving Repr, Inhabited

structure Memory where
  min : UInt32
  max : Option UInt32
  deriving Repr, Inhabited

structure Table where
  type : ValType
  min : UInt32
  max : Option UInt32
  deriving Repr, Inhabited

structure DataSegment where
  memIdx : Nat
  offset : AnyValidatedBody
  init   : List UInt8
  deriving Repr, Inhabited

structure ElementSegment where
  tableIdx : Nat
  offset   : AnyValidatedBody
  init     : List Nat
  deriving Repr, Inhabited

inductive ImportDesc where
  | func   : Nat -> ImportDesc
  | table  : Nat -> ImportDesc
  | mem    : UInt32 -> Option UInt32 -> ImportDesc
  | global : ValType -> Bool -> ImportDesc
  deriving Repr, Inhabited

structure Import where
  module : String
  name   : String
  desc   : ImportDesc
  deriving Repr, Inhabited

inductive ExportDesc where
  | func : Nat -> ExportDesc
  | table : Nat -> ExportDesc
  | mem : Nat -> ExportDesc
  | global : Nat -> ExportDesc
  deriving Repr, Inhabited

structure Export where
  name : String
  desc : ExportDesc
  deriving Repr, Inhabited

structure Module where
  types   : List FuncType
  funcs   : List Func
  globals : List Global
  memories: List Memory
  tables  : List Table
  imports : List Import
  exports : List Export
  data    : List DataSegment
  elems   : List ElementSegment
  start   : Option Nat
  deriving Repr, Inhabited

end Baryon
