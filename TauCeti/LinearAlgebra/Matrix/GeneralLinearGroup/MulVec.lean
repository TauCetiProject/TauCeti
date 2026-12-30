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
(`Matrix.GeneralLinearGroup.vecMul_ne_zero`).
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

/-- A change of coordinates over the base ring preserves the span of the entries of a
vector with coefficients in an algebra. -/
theorem span_range_map_mulVec {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    (g : GL n K) (v : n → L) :
    Submodule.span K (Set.range ((map (algebraMap K L) g).val *ᵥ v)) =
      Submodule.span K (Set.range v) := by
  have h (a : GL n K) (w : n → L) :
      Submodule.span K (Set.range ((map (algebraMap K L) a).val *ᵥ w)) ≤
        Submodule.span K (Set.range w) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [mulVec, dotProduct]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [GeneralLinearGroup.map_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  refine le_antisymm (h g v) ?_
  simpa only [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
    Units.val_one, one_mulVec] using h g⁻¹ ((map (algebraMap K L) g).val *ᵥ v)

end Matrix.GeneralLinearGroup
