/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic sums of inner products against positive semidefinite matrices

This file records the coordinate-splitting identity for a family of vectors weighted by a square
matrix `R : Matrix j j 𝕜` and its nonnegativity when `R` is positive semidefinite:

* `Matrix.sum_mul_dotProduct_eq_sum_dotProduct_mulVec`: over any commutative semiring with star,
  `∑ a, ∑ b, R a b * (star (c a) ⬝ᵥ c b) = ∑ x, star (fun a ↦ c a x) ⬝ᵥ R *ᵥ (fun a ↦ c a x)`.
* `Matrix.PosSemidef.sum_mul_dotProduct_nonneg`: for `R.PosSemidef`, the weighted dot-product sum
  `∑ a, ∑ b, R a b * (star (c a) ⬝ᵥ c b)` is nonnegative.
* `Matrix.sum_mul_inner_eq_sum_dotProduct_mulVec`: the corresponding coordinate splitting for
  vectors `c : j → EuclideanSpace 𝕜 α` over `[RCLike 𝕜]`.
* `Matrix.PosSemidef.sum_mul_inner_nonneg`: for `R : Matrix j j 𝕜` positive semidefinite over an
  ordered `[RCLike 𝕜]` and `c : j → EuclideanSpace 𝕜 α`, `0 ≤ ∑ a, ∑ b, R a b * ⟪c a, c b⟫_𝕜`.

## Provenance

Adapted from `New.Floors.PlaceData.headSumNormSq_eq_sum` and
`New.Floors.PlaceData.headSumNormSq_nonneg` in `grh/src/New/Spanning/Frames/TopFloor.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `scaledOrbitalIntegral` on
`EuclideanSpace ℂ (Z.Cosets × Z.Cosets)` to arbitrary families of vectors over commutative star
semirings and `EuclideanSpace 𝕜 α`.
-/

public section

namespace Matrix

/-- Summing `R a b * (star (c a) ⬝ᵥ c b)` over `a, b : j` splits over the coordinates `x : α` as
the sum of the quadratic forms `star (fun a ↦ c a x) ⬝ᵥ R *ᵥ (fun a ↦ c a x)`. -/
theorem sum_mul_dotProduct_eq_sum_dotProduct_mulVec {j α 𝕜 : Type*} [Fintype j] [Fintype α]
    [CommSemiring 𝕜] [StarRing 𝕜] (R : Matrix j j 𝕜) (c : j → α → 𝕜) :
    ∑ a : j, ∑ b : j, R a b * (star (c a) ⬝ᵥ c b) =
      ∑ x : α, star (fun a : j ↦ c a x) ⬝ᵥ R *ᵥ fun a : j ↦ c a x := by
  calc ∑ a : j, ∑ b : j, R a b * (star (c a) ⬝ᵥ c b)
    _ = ∑ a : j, ∑ b : j, ∑ x : α, star (c a x) * (R a b * c b x) := by
      simp [dotProduct, Finset.mul_sum, mul_left_comm]
    _ = ∑ x : α, ∑ a : j, ∑ b : j, star (c a x) * (R a b * c b x) := by
      simp only [Finset.sum_comm (γ := α)]
    _ = _ := by
      simp [mulVec, dotProduct, Finset.mul_sum]

/-- Summing `R a b * ⟪c a, c b⟫_𝕜` over `a, b : j` for vectors `c : j → EuclideanSpace 𝕜 α` splits
over the coordinates `x : α` as `∑ x, star (fun a ↦ c a x) ⬝ᵥ R *ᵥ (fun a ↦ c a x)`. -/
theorem sum_mul_inner_eq_sum_dotProduct_mulVec {j α 𝕜 : Type*} [Fintype j] [Fintype α]
    [RCLike 𝕜] (R : Matrix j j 𝕜) (c : j → EuclideanSpace 𝕜 α) :
    ∑ a : j, ∑ b : j, R a b * inner 𝕜 (c a) (c b) =
      ∑ x : α, star (fun a : j ↦ c a x) ⬝ᵥ R *ᵥ fun a : j ↦ c a x := by
  have hinner (a b : j) : inner 𝕜 (c a) (c b) = star (fun x ↦ c a x) ⬝ᵥ fun x ↦ c b x := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [hinner]
  exact R.sum_mul_dotProduct_eq_sum_dotProduct_mulVec fun a x ↦ c a x

namespace PosSemidef

/-- For a positive semidefinite matrix `R`, the weighted dot-product sum
`∑ a, ∑ b, R a b * (star (c a) ⬝ᵥ c b)` is nonnegative. -/
theorem sum_mul_dotProduct_nonneg {j α 𝕜 : Type*} [Fintype j] [Fintype α]
    [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [IsOrderedAddMonoid 𝕜]
    {R : Matrix j j 𝕜} (hR : R.PosSemidef) (c : j → α → 𝕜) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * (star (c a) ⬝ᵥ c b) := by
  rw [R.sum_mul_dotProduct_eq_sum_dotProduct_mulVec c]
  exact Finset.sum_nonneg fun x _ ↦ hR.dotProduct_mulVec_nonneg _

/-- For a positive semidefinite matrix `R : Matrix j j 𝕜` over an ordered `[RCLike 𝕜]` and vectors
`c : j → EuclideanSpace 𝕜 α`, the weighted inner-product sum `∑ a, ∑ b, R a b * ⟪c a, c b⟫_𝕜` is
nonnegative. -/
theorem sum_mul_inner_nonneg {j α 𝕜 : Type*} [Fintype j] [Fintype α]
    [RCLike 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    {R : Matrix j j 𝕜} (hR : R.PosSemidef) (c : j → EuclideanSpace 𝕜 α) :
    0 ≤ ∑ a : j, ∑ b : j, R a b * inner 𝕜 (c a) (c b) := by
  rw [R.sum_mul_inner_eq_sum_dotProduct_mulVec c]
  exact Finset.sum_nonneg fun x _ ↦ hR.dotProduct_mulVec_nonneg _

end PosSemidef

end Matrix
