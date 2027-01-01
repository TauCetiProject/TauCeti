/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Elements of the general linear group acting on vectors

Let `H` be a subgroup of `GL n R`. The matrix of a product `g * h` in `H` acts on a column vector
by `h` and then by `g` (`Matrix.GeneralLinearGroup.coe_subgroup_mul_mulVec`). Proofs that follow
vectors through products of elements of `H` use this instead of pushing the product through the
coercions `H → GL n R → Matrix n n R` by hand.

The linear automorphism `Matrix.GeneralLinearGroup.toLin g` of `n → R` acts on a vector as
multiplication by the matrix `g` (`Matrix.GeneralLinearGroup.toLin_smul_eq_mulVec`), and so does its
linear equivalence (`Matrix.GeneralLinearGroup.toLinearEquiv_toLin_apply`).

An element of `GL n R` sends nonzero row vectors to nonzero row vectors
(`Matrix.GeneralLinearGroup.vecMul_ne_zero`). It sends an `R`-linearly independent family `v` in
an `R`-module to the `R`-linearly independent family of combinations `∑ j, g i j • v j`
(`Matrix.GeneralLinearGroup.linearIndependent_sum_smul`). For an `R`-algebra `A` and `v : n → A`
this family is `g *ᵥ v`, the entries of `g` acting through `algebraMap R A`
(`Matrix.GeneralLinearGroup.linearIndependent_map_mulVec`).

For `A ∈ GL₂(R)`, the coordinates of `A • v` are `A i 0 * v 0 + A i 1 * v 1`
(`Matrix.GeneralLinearGroup.smul_fin_two_apply`).
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [DecidableEq n] [Fintype n] [Semiring R]

/-- For a subgroup `H` of `GL n R`, the matrix of a product `g * h` in `H` acts on a vector by `h`
and then by `g`. This is `Matrix.mulVec_mulVec` read backwards, for elements of `H`. It is not a
simp lemma: `simp` pushes the coercions through the product instead. -/
theorem coe_subgroup_mul_mulVec {H : Subgroup (GL n R)} (g h : H) (v : n → R) :
    (((g * h : H) : GL n R) : Matrix n n R) *ᵥ v =
      ((g : GL n R) : Matrix n n R) *ᵥ (((h : GL n R) : Matrix n n R) *ᵥ v) := by
  rw [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec]

/-- The action of the linear automorphism `toLin g` on a vector is multiplication by the matrix
`g`. -/
@[simp]
theorem toLin_smul_eq_mulVec {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R] (g : GL n R)
    (v : n → R) : toLin g • v = (g : Matrix n n R) *ᵥ v := by
  rw [Units.smul_def, Module.End.smul_def, toLin_apply, mulVecLin_apply]

/-- The linear equivalence of an invertible matrix `g` is `z ↦ g *ᵥ z`. -/
@[simp]
theorem toLinearEquiv_toLin_apply {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    (g : GL n R) (z : n → R) :
    (toLin g).toLinearEquiv z = g.val *ᵥ z := by
  rw [LinearMap.GeneralLinearGroup.coe_toLinearEquiv, toLin_apply, mulVecLin_apply]

/-- An element of the general linear group sends nonzero row vectors to nonzero row vectors,
since multiplication by an invertible matrix is injective
(`Matrix.vecMul_injective_of_isUnit`). -/
theorem vecMul_ne_zero (g : GL n R) {v : n → R} (hv : v ≠ 0) : v ᵥ* (g : Matrix n n R) ≠ 0 := by
  simpa only [zero_vecMul] using (vecMul_injective_of_isUnit g.isUnit).ne hv

/-- **An invertible matrix preserves linear independence.** If `v : n → M` is linearly independent
over `R` and `g ∈ GL n R`, then so is the family of combinations `∑ j, g i j • v j`. -/
theorem linearIndependent_sum_smul {n R M : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [AddCommGroup M] [Module R M] (g : GL n R) {v : n → M} (hv : LinearIndependent R v) :
    LinearIndependent R fun i ↦ ∑ j, (g : Matrix n n R) i j • v j := by
  -- The family is the image of the independent rows of `g` under the injective map
  -- `c ↦ ∑ j, c j • v j`.
  convert (linearIndependent_rows_of_isUnit g.isUnit).map' (Fintype.linearCombination R v)
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective) using 1
  ext i
  simp [Fintype.linearCombination_apply]

/-- **An invertible matrix preserves linear independence in an algebra.** If `v : n → A` is
linearly independent over `R` and `g ∈ GL n R`, then so is the family `g *ᵥ v`. -/
theorem linearIndependent_map_mulVec {n R A : Type*} [DecidableEq n] [Fintype n] [CommRing R]
    [Ring A] [Algebra R A] (g : GL n R) {v : n → A} (hv : LinearIndependent R v) :
    LinearIndependent R ((g : Matrix n n R).map (algebraMap R A) *ᵥ v) := by
  convert linearIndependent_sum_smul g hv using 1
  ext i
  simp [mulVec, dotProduct, Algebra.smul_def]

/-- The coordinates of `A • v`, for `A ∈ GL₂(R)` and a vector `v ∈ R²`. This is the `GL₂` version
of `Matrix.SpecialLinearGroup.smul_fin_two_apply`. -/
theorem smul_fin_two_apply {S : Type*} [Semiring S] (A : GL (Fin 2) S) (v : Fin 2 → S) (i : Fin 2) :
    (A • v) i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Units.smul_def, smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two]

end Matrix.GeneralLinearGroup
