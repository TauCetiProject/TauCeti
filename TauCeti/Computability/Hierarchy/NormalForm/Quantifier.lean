/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.NormalForm.Basic
import TauCeti.Data.PFun.Basic

/-!
# Effective quantifier addition on arithmetical normal-form codes

This file implements number quantification of the first free variable as a primitive recursive,
oracle-independent map on displayed normal-form codes (`NormalFormCode`):

* `NormalFormCode.addExists`: existential quantification, with prefix
  `nf.quantifiers.addExists`;
* `NormalFormCode.addForall`: universal quantification, with prefix `nf.quantifiers.addForall`.

When the new quantifier has the same kind as the leading block of the prefix (`∃` in front of
`sigma n`, `∀` in front of `pi n`), the two adjacent quantifiers are contracted into one through
`Nat.pair`, so the prefix stays alternating and the depth does not grow; otherwise the prefix gains
one alternation. The matrix program is the original one, precomposed with a program adapting the
variable list (`QuantifierPrefix.expandExists`, `QuantifierPrefix.expandForall`) that unpairs the
contracted bound variable. In particular `Σ⁰ₙ₊₁(Z)` is effectively closed under `∃`, `Π⁰ₙ₊₁(Z)`
under `∀`, and an `∃` in front of a `Π⁰ₙ(Z)` code yields a `Σ⁰ₙ₊₁(Z)` code, uniformly in the code
and for every oracle `Z`.

## Main results

* `NormalFormCode.primrec_addExists`, `NormalFormCode.primrec_addForall`: the transformations are
  primitive recursive.
* `NormalFormCode.evalList_addExists`, `NormalFormCode.evalList_addForall`: the semantic equations,
  which hold for every code and every oracle.
* `NormalFormCode.IsValid.addExists`, `NormalFormCode.IsValid.addForall`: validity is preserved when
  there is a free variable to quantify.
* `NormalFormCode.holds_addExists`, `NormalFormCode.holds_addForall`: the semantic equations on
  tuples.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

namespace NormalFormCode

/-! ### The variable-list adapter -/

private theorem exists_expandExistsBase :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) (p : QuantifierPrefix) (l : List ℕ),
      Code.eval O c (Nat.pair (encode p) (encode l)) = Part.some (encode (p.expandExists l)) := by
  have hprim : Primrec fun n : ℕ =>
      encode (((decode (α := QuantifierPrefix) n.unpair.1).getD .zero).expandExists
        (ofNat (List ℕ) n.unpair.2)) :=
    Primrec.encode.comp
      (QuantifierPrefix.primrec₂_expandExists.comp
        (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
          (Primrec.const QuantifierPrefix.zero))
        ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨c, hc⟩ := Code.exists_code_of_computable hprim.to_comp
  exact ⟨c, fun O p l => by simpa [encodek] using hc O (Nat.pair (encode p) (encode l))⟩

private noncomputable def expandExistsBase : Code :=
  exists_expandExistsBase.choose

-- The program sending an encoded variable list `l` to the encoding of `p.expandExists l`.
private noncomputable def expandExistsCode (p : QuantifierPrefix) : Code :=
  Code.curry expandExistsBase (encode p)

private theorem eval_expandExistsCode (O : ℕ →. ℕ) (p : QuantifierPrefix) (l : List ℕ) :
    Code.eval O (expandExistsCode p) (encode l) = Part.some (encode (p.expandExists l)) := by
  rw [expandExistsCode, Code.eval_curry]
  exact exists_expandExistsBase.choose_spec O p l

private theorem primrec_expandExistsCode : Primrec expandExistsCode :=
  Code.primrec₂_curry.comp (Primrec.const expandExistsBase) Primrec.encode

-- Precomposing a matrix with the adapter evaluates the matrix on the adapted list.
private theorem eval_comp_expandExistsCode (O : ℕ →. ℕ) (c : Code) (p : QuantifierPrefix)
    (l : List ℕ) :
    Code.eval O (Code.comp c (expandExistsCode p)) (encode l) =
      Code.eval O c (encode (p.expandExists l)) := by
  rw [Code.eval_comp, eval_expandExistsCode, PFun.some_bind]

/-! ### Existential quantification -/

/-- Effective existential quantification of the first free variable of a normal-form code. The
prefix becomes `nf.quantifiers.addExists`, contracting the new quantifier into a leading
existential block through `Nat.pair`, and the arity drops by one. -/
noncomputable def addExists (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers.addExists, nf.arity - 1, Code.comp nf.matrix (expandExistsCode nf.quantifiers)⟩

/-- Existential quantification applies `QuantifierPrefix.addExists` to the prefix. -/
@[simp]
theorem quantifiers_addExists (nf : NormalFormCode) :
    nf.addExists.quantifiers = nf.quantifiers.addExists := (rfl)

/-- Existential quantification binds one free variable. -/
@[simp]
theorem arity_addExists (nf : NormalFormCode) : nf.addExists.arity = nf.arity - 1 := (rfl)

private theorem matrix_addExists (nf : NormalFormCode) :
    nf.addExists.matrix = Code.comp nf.matrix (expandExistsCode nf.quantifiers) := (rfl)

/-- Existential quantification builds its matrix program from `nf.matrix` precomposed with an
oracle-independent program applying `QuantifierPrefix.expandExists` to the variable list. -/
theorem exists_matrix_addExists (nf : NormalFormCode) :
    ∃ c : Code, nf.addExists.matrix = Code.comp nf.matrix c ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c (encode l) = Part.some (encode (nf.quantifiers.expandExists l)) :=
  ⟨expandExistsCode nf.quantifiers, matrix_addExists nf, fun O l => eval_expandExistsCode O _ l⟩

/-- Existential quantification is primitive recursive on normal-form codes. -/
theorem primrec_addExists : Primrec addExists :=
  primrec_mk.comp
    ((QuantifierPrefix.primrec_addExists.comp primrec_quantifiers).pair
      ((Primrec.nat_sub.comp primrec_arity (Primrec.const 1)).pair
        (Code.primrec₂_comp.comp primrec_matrix
          (primrec_expandExistsCode.comp primrec_quantifiers))))

-- The matrix program of `nf.addExists` runs `nf.matrix` on the adapted variable list.
private theorem eval_matrix_addExists (O : ℕ →. ℕ) (nf : NormalFormCode) (l : List ℕ) :
    Code.eval O nf.addExists.matrix (encode l) =
      Code.eval O nf.matrix (encode (nf.quantifiers.expandExists l)) := by
  rw [matrix_addExists, eval_comp_expandExistsCode]

/-- The matrix of `nf.addExists` evaluates the matrix of `nf` on the adapted variable list. -/
@[simp]
theorem matrixHolds_addExists (Z : Set ℕ) (nf : NormalFormCode) (l : List ℕ) :
    nf.addExists.MatrixHolds Z l ↔ nf.MatrixHolds Z (nf.quantifiers.expandExists l) := by
  rw [matrixHolds_iff, matrixHolds_iff, eval_matrix_addExists]

/-- Semantic equation for existential quantification: `nf.addExists` holds of `xs` exactly when
`nf` holds of `y :: xs` for some `y`. This holds for every code and every oracle. -/
@[simp]
theorem evalList_addExists (Z : Set ℕ) (nf : NormalFormCode) (xs : List ℕ) :
    nf.addExists.EvalList Z xs ↔ ∃ y, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff]
  rw [quantifiers_addExists, ← QuantifierPrefix.eval_addExists]
  exact QuantifierPrefix.eval_congr fun l => matrixHolds_addExists Z nf l

/-- Existential quantification preserves validity when `nf` has a free variable to bind. -/
theorem IsValid.addExists {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) : nf.addExists.IsValid Z := by
  refine isValid_iff.2 fun l hl => ?_
  rw [quantifiers_addExists, arity_addExists] at hl
  have hle : nf.quantifiers.addExists.depth ≤ l.length := by omega
  have hlen := QuantifierPrefix.length_expandExists hle
  obtain ⟨b, hb⟩ := isValid_iff.1 h (nf.quantifiers.expandExists l) (by omega)
  exact ⟨b, by rwa [eval_matrix_addExists]⟩

/-- Binding one free variable lowers a positive arity by exactly one. -/
theorem arity_addExists_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) :
    nf.addExists.arity + 1 = nf.arity := by
  rw [arity_addExists]
  omega

/-- Semantic equation for existential quantification on tuples: the bound variable is the first
coordinate of the tuples of `nf`. -/
theorem holds_addExists (Z : Set ℕ) {nf : NormalFormCode} (ha : nf.arity ≠ 0)
    (x : Fin nf.addExists.arity → ℕ) :
    nf.addExists.Holds Z x ↔
      ∃ y, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_addExists_add_one ha).symm) := by
  simp only [holds_iff, evalList_addExists, Function.comp_def]
  refine exists_congr fun y => ?_
  rw [← List.ofFn_congr (arity_addExists_add_one ha) (Fin.cons y x), List.ofFn_cons]

/-! ### Universal quantification -/

/-- Effective universal quantification of the first free variable of a normal-form code. The
prefix becomes `nf.quantifiers.addForall`, contracting the new quantifier into a leading universal
block through `Nat.pair`, and the arity drops by one. -/
noncomputable def addForall (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers.addForall, nf.arity - 1,
    Code.comp nf.matrix (expandExistsCode nf.quantifiers.dual)⟩

/-- Universal quantification applies `QuantifierPrefix.addForall` to the prefix. -/
@[simp]
theorem quantifiers_addForall (nf : NormalFormCode) :
    nf.addForall.quantifiers = nf.quantifiers.addForall := (rfl)

/-- Universal quantification binds one free variable. -/
@[simp]
theorem arity_addForall (nf : NormalFormCode) : nf.addForall.arity = nf.arity - 1 := (rfl)

private theorem matrix_addForall (nf : NormalFormCode) :
    nf.addForall.matrix = Code.comp nf.matrix (expandExistsCode nf.quantifiers.dual) := (rfl)

/-- Universal quantification builds its matrix program from `nf.matrix` precomposed with an
oracle-independent program applying `QuantifierPrefix.expandForall` to the variable list. -/
theorem exists_matrix_addForall (nf : NormalFormCode) :
    ∃ c : Code, nf.addForall.matrix = Code.comp nf.matrix c ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c (encode l) = Part.some (encode (nf.quantifiers.expandForall l)) :=
  ⟨expandExistsCode nf.quantifiers.dual, matrix_addForall nf, fun O l => by
    rw [eval_expandExistsCode, QuantifierPrefix.expandExists_dual]⟩

/-- Universal quantification is primitive recursive on normal-form codes. -/
theorem primrec_addForall : Primrec addForall :=
  primrec_mk.comp
    ((QuantifierPrefix.primrec_addForall.comp primrec_quantifiers).pair
      ((Primrec.nat_sub.comp primrec_arity (Primrec.const 1)).pair
        (Code.primrec₂_comp.comp primrec_matrix
          (primrec_expandExistsCode.comp
            (QuantifierPrefix.primrec_dual.comp primrec_quantifiers)))))

-- The matrix program of `nf.addForall` runs `nf.matrix` on the adapted variable list.
private theorem eval_matrix_addForall (O : ℕ →. ℕ) (nf : NormalFormCode) (l : List ℕ) :
    Code.eval O nf.addForall.matrix (encode l) =
      Code.eval O nf.matrix (encode (nf.quantifiers.expandForall l)) := by
  rw [matrix_addForall, eval_comp_expandExistsCode, QuantifierPrefix.expandExists_dual]

/-- The matrix of `nf.addForall` evaluates the matrix of `nf` on the adapted variable list. -/
@[simp]
theorem matrixHolds_addForall (Z : Set ℕ) (nf : NormalFormCode) (l : List ℕ) :
    nf.addForall.MatrixHolds Z l ↔ nf.MatrixHolds Z (nf.quantifiers.expandForall l) := by
  rw [matrixHolds_iff, matrixHolds_iff, eval_matrix_addForall]

/-- Semantic equation for universal quantification: `nf.addForall` holds of `xs` exactly when
`nf` holds of `y :: xs` for every `y`. This holds for every code and every oracle. -/
@[simp]
theorem evalList_addForall (Z : Set ℕ) (nf : NormalFormCode) (xs : List ℕ) :
    nf.addForall.EvalList Z xs ↔ ∀ y, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff]
  rw [quantifiers_addForall, ← QuantifierPrefix.eval_addForall]
  exact QuantifierPrefix.eval_congr fun l => matrixHolds_addForall Z nf l

/-- Universal quantification preserves validity when `nf` has a free variable to bind. -/
theorem IsValid.addForall {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) : nf.addForall.IsValid Z := by
  refine isValid_iff.2 fun l hl => ?_
  rw [quantifiers_addForall, arity_addForall] at hl
  have hle : nf.quantifiers.addForall.depth ≤ l.length := by omega
  have hlen := QuantifierPrefix.length_expandForall hle
  obtain ⟨b, hb⟩ := isValid_iff.1 h (nf.quantifiers.expandForall l) (by omega)
  exact ⟨b, by rwa [eval_matrix_addForall]⟩

/-- Binding one free variable lowers a positive arity by exactly one. -/
theorem arity_addForall_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) :
    nf.addForall.arity + 1 = nf.arity := by
  rw [arity_addForall]
  omega

/-- Semantic equation for universal quantification on tuples: the bound variable is the first
coordinate of the tuples of `nf`. -/
theorem holds_addForall (Z : Set ℕ) {nf : NormalFormCode} (ha : nf.arity ≠ 0)
    (x : Fin nf.addForall.arity → ℕ) :
    nf.addForall.Holds Z x ↔
      ∀ y, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_addForall_add_one ha).symm) := by
  simp only [holds_iff, evalList_addForall, Function.comp_def]
  refine forall_congr' fun y => ?_
  rw [← List.ofFn_congr (arity_addForall_add_one ha) (Fin.cons y x), List.ofFn_cons]

end NormalFormCode

end TauCeti.ArithmeticalHierarchy
