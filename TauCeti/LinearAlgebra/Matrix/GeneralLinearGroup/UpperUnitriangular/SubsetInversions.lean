/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Basic
public import TauCeti.RingTheory.Idempotents.Radical

/-!
# Unitriangular matrices supported on the inversions of a set

Let `I` be a set of indices in a finite linear order. The inversions of `I` are the pairs `a < b`
with `a ∈ I` and `b ∉ I`, that is, the inversions (`Finset.inversions`) of the word
`i ↦ decide (i ∈ I)`. For a function `x` on them this file defines the unitriangular matrix `u_I(x)`
with entries `x` at the inversions of `I` and `0` at the other places off the diagonal.

The rows of these entries lie in `I` and the columns outside `I`, so the matrices multiply by adding
the entries: for fixed `I` they form a commutative group isomorphic to the additive group of
functions on the inversions of `I`. For `I = {0, …, j - 1}` in `Fin n` it is the unipotent radical
of the standard maximal parabolic subgroup with blocks of sizes `j` and `n - j`. The matrices
`u_I(x)`, multiplied by diagonal matrices, represent the left cosets in the double cosets of
minuscule diagonal matrices over a discrete valuation ring.

## Main definitions

* `TauCeti.inversionUnipotent I x`: the matrix `u_I(x)`, as an element of `GL ι A`.

## Main results

* `Finset.mem_univ_inversions_decide_mem`: the inversions of `i ↦ decide (i ∈ I)` are the pairs
  `a < b` with `a ∈ I` and `b ∉ I`.
* `TauCeti.inversionUnipotent_apply_self`, `TauCeti.inversionUnipotent_apply_of_mem`,
  `TauCeti.inversionUnipotent_apply_of_notMem`: the entries of `u_I(x)`.
* `TauCeti.inversionUnipotent_eq_radicalHom`: `u_I(x)` as an element of the unipotent radical
  attached to the projection to the coordinates in `I` (`IsIdempotentElem.radicalHom`).
* `TauCeti.inversionUnipotent_add`, `TauCeti.inversionUnipotent_injective`: the map `u_I` is an
  injective homomorphism from the additive group of functions on the inversions of `I`.
* `TauCeti.map_inversionUnipotent`: base change along a ring homomorphism.
-/

public section

open Finset Matrix

/-- The inversions of the word `i ↦ decide (i ∈ I)` are the pairs `a < b` with `a ∈ I` and
`b ∉ I`. -/
theorem Finset.mem_univ_inversions_decide_mem {ι : Type*} [Fintype ι] [LinearOrder ι]
    {I : Finset ι} {p : ι × ι} :
    p ∈ univ.inversions (fun i ↦ decide (i ∈ I)) ↔ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∉ I := by
  simp [Bool.lt_iff, and_comm]

namespace TauCeti

open UpperUnitriangularGroup

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Ring

variable {A : Type*} [Ring A]

/-- The unipotent matrix `u_I(x)` in `GL ι A` with entries `x` at the inversions of `I`, the pairs
`a < b` with `a ∈ I` and `b ∉ I`. For `I = {0, …, j - 1}` in `Fin n` these are the positions of the
upper right block of size `j × (n - j)`. -/
noncomputable def inversionUnipotent (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) : GL ι A :=
  (isUpperUnitriangular_unitDiagonalMatrixOfEntries
    (· ∈ univ.inversions fun i ↦ decide (i ∈ I))
    (fun _ h ↦ (mem_univ_inversions_decide_mem.1 h).1) x).toGL

-- Not `@[simp]`: the entries of `u_I(x)` are given by the `inversionUnipotent_apply` lemmas.
/-- The matrix of `u_I(x)`. -/
theorem coe_inversionUnipotent (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    (inversionUnipotent I x : Matrix ι ι A) =
      unitDiagonalMatrixOfEntries (· ∈ univ.inversions fun i ↦ decide (i ∈ I)) x := by
  rw [inversionUnipotent, IsUpperUnitriangular.coe_toGL]

/-- The matrix `u_I(x)` is upper unitriangular. -/
theorem inversionUnipotent_mem_upperUnitriangularGroup (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I x ∈ upperUnitriangularGroup ι A := by
  rw [inversionUnipotent]
  exact toGL_mem_upperUnitriangularGroup _

/-- The diagonal entries of `u_I(x)` are `1`. -/
@[simp]
theorem inversionUnipotent_apply_self (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) (a : ι) :
    inversionUnipotent I x a a = 1 := by
  rw [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_self]

/-- The entry of `u_I(x)` at an inversion `p` of `I` is `x p`. -/
@[simp]
theorem inversionUnipotent_apply_of_mem {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι}
    (h : (a, b) ∈ univ.inversions fun i ↦ decide (i ∈ I)) :
    inversionUnipotent I x a b = x ⟨(a, b), h⟩ := by
  rw [coe_inversionUnipotent,
    unitDiagonalMatrixOfEntries_apply_of_mem _ _ (mem_univ_inversions_decide_mem.1 h).1.ne h]

/-- The entries of `u_I(x)` off the diagonal and off the inversions of `I` are `0`. -/
@[simp]
theorem inversionUnipotent_apply_of_notMem {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b)
    (h : (a, b) ∉ univ.inversions fun i ↦ decide (i ∈ I)) : inversionUnipotent I x a b = 0 := by
  rw [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_of_notMem _ _ hab h]

/-- The rows of `u_I(x)` outside `I` are those of the identity matrix. -/
@[simp]
theorem inversionUnipotent_apply_of_notMem_left {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b) (ha : a ∉ I) :
    inversionUnipotent I x a b = 0 :=
  inversionUnipotent_apply_of_notMem x hab fun h ↦ ha (mem_univ_inversions_decide_mem.1 h).2.1

/-- The columns of `u_I(x)` in `I` are those of the identity matrix. -/
@[simp]
theorem inversionUnipotent_apply_of_mem_right {I : Finset ι}
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) {a b : ι} (hab : a ≠ b) (hb : b ∈ I) :
    inversionUnipotent I x a b = 0 :=
  inversionUnipotent_apply_of_notMem x hab fun h ↦ (mem_univ_inversions_decide_mem.1 h).2.2 hb

/-- The matrix `u_I(x)` is the element `1 + e X (1 - e)` of the unipotent radical attached to the
projection `e` to the coordinates in `I`, where `X` has the entries `x` at the inversions of `I` and
`0` elsewhere. -/
theorem inversionUnipotent_eq_radicalHom (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I x = (isIdempotentElem_diagonal_indicator_one (I : Set ι)).radicalHom
      (Multiplicative.ofAdd (Matrix.of fun a b ↦
        if h : (a, b) ∈ univ.inversions fun i ↦ decide (i ∈ I) then x ⟨(a, b), h⟩ else 0)) := by
  ext a b
  rw [IsIdempotentElem.coe_radicalHom, toAdd_ofAdd, coe_inversionUnipotent,
    unitDiagonalMatrixOfEntries_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.add_apply,
    Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.one_apply, Matrix.of_apply]
  by_cases h : (a, b) ∈ univ.inversions fun i ↦ decide (i ∈ I)
  · obtain ⟨hab, ha, hb⟩ : a < b ∧ a ∈ I ∧ b ∉ I := mem_univ_inversions_decide_mem.1 h
    simp [hab.ne, h, ha, hb]
  · simp [h]

/-- `u_I(x + y) = u_I(x) u_I(y)`. -/
theorem inversionUnipotent_add (I : Finset ι)
    (x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (x + y) = inversionUnipotent I x * inversionUnipotent I y := by
  simp only [inversionUnipotent_eq_radicalHom, ← map_mul, ← ofAdd_add]
  congr 2
  ext a b
  simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp

/-- `u_I(0) = 1`. -/
@[simp]
theorem inversionUnipotent_zero (I : Finset ι) :
    inversionUnipotent I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) = 1 := by
  simpa using inversionUnipotent_add I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) 0

/-- `u_I(-x) = u_I(x)⁻¹`. -/
theorem inversionUnipotent_neg (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (-x) = (inversionUnipotent I x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inversionUnipotent_add, neg_add_cancel, inversionUnipotent_zero]

/-- The matrix `u_I(x)` determines `x`. -/
theorem inversionUnipotent_injective (I : Finset ι) :
    Function.Injective (inversionUnipotent (A := A) I) := fun x y h ↦ by
  ext ⟨⟨a, b⟩, hab⟩
  simpa only [inversionUnipotent_apply_of_mem _ hab] using
    congrArg (fun g : GL ι A ↦ (g : Matrix ι ι A) a b) h

end Ring

section CommRing

variable {A : Type*} [CommRing A]

/-- A ring homomorphism `f` carries `u_I(x)` to `u_I(f ∘ x)`. -/
@[simp]
theorem map_inversionUnipotent {B : Type*} [CommRing B] (f : A →+* B) (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    GeneralLinearGroup.map f (inversionUnipotent I x) = inversionUnipotent I (f ∘ x) := by
  ext a b
  simp only [GeneralLinearGroup.map_apply, coe_inversionUnipotent,
    unitDiagonalMatrixOfEntries_apply, Function.comp_apply]
  split_ifs <;> simp

end CommRing

end TauCeti
