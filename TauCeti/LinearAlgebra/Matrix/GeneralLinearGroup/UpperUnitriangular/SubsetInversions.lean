/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finset.Inversions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import Mathlib.Tactic.NoncommRing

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

* `TauCeti.inversionUnipotent_add`, `TauCeti.inversionUnipotent_injective`: the map `u_I` is an
  injective homomorphism from the additive group of functions on the inversions of `I`.
* `TauCeti.map_inversionUnipotent`: base change along a ring homomorphism.
-/

public section

open Finset Matrix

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
    (· ∈ univ.inversions fun i ↦ decide (i ∈ I)) (fun _ h ↦ (mem_inversions.1 h).2.2.1) x).toGL

/-- The matrix of `u_I(x)`. -/
@[simp]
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

/-- `u_I(0) = 1`. -/
@[simp]
theorem inversionUnipotent_zero (I : Finset ι) :
    inversionUnipotent I (0 : (univ.inversions fun i ↦ decide (i ∈ I)) → A) = 1 := by
  ext a b
  simp [unitDiagonalMatrixOfEntries_apply, Matrix.one_apply]

/-- `u_I(x + y) = u_I(x) u_I(y)`. -/
theorem inversionUnipotent_add (I : Finset ι)
    (x y : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (x + y) = inversionUnipotent I x * inversionUnipotent I y := by
  -- `u_I(x) - 1` is supported on the block with rows in `I` and columns outside `I`
  have hblock (z : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
      ((inversionUnipotent I z : Matrix ι ι A) - 1).StrictBlockTriangular
        fun i ↦ decide (i ∉ I) := fun a b hab ↦ by
    rcases eq_or_ne a b with rfl | hne
    · simp
    · have h : (a, b) ∉ univ.inversions fun i ↦ decide (i ∈ I) := fun h ↦
        hab.not_gt (by simpa [Bool.lt_iff, and_comm] using (mem_inversions.1 h).2.2.2)
      simp [hne, h]
  have hzero := (hblock x).mul_eq_zero (hblock y)
  have hadd : (inversionUnipotent I (x + y) : Matrix ι ι A) =
      inversionUnipotent I x + inversionUnipotent I y - 1 := by
    ext a b
    simp only [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply, Pi.add_apply]
    split_ifs <;> simp
  refine Units.ext ?_
  rw [Units.val_mul, hadd, ← sub_eq_zero, ← neg_eq_zero, ← hzero]
  noncomm_ring

/-- `u_I(-x) = u_I(x)⁻¹`. -/
theorem inversionUnipotent_neg (I : Finset ι)
    (x : (univ.inversions fun i ↦ decide (i ∈ I)) → A) :
    inversionUnipotent I (-x) = (inversionUnipotent I x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inversionUnipotent_add, neg_add_cancel, inversionUnipotent_zero]

/-- The matrix `u_I(x)` determines `x`. -/
theorem inversionUnipotent_injective (I : Finset ι) :
    Function.Injective (inversionUnipotent (A := A) I) := fun x y h ↦ by
  ext ⟨⟨a, b⟩, hab⟩
  have hne : a ≠ b := (mem_inversions.1 hab).2.2.1.ne
  simpa only [coe_inversionUnipotent, unitDiagonalMatrixOfEntries_apply_of_mem _ _ hne hab] using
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
