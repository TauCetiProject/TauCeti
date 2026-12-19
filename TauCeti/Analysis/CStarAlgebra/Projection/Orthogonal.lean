/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Combinations of orthogonal projections in a C⋆-ring

If `p` and `q` are star-orthogonal star projections of a C⋆-ring, then
`star (p - q) * (p - q) = p + q` is again a star projection, so the C⋆-identity gives
`‖p - q‖ ≤ 1` (`IsStarProjection.norm_sub_le_one`). On a Hilbert space, `p - q` is the
self-adjoint contraction acting as `1` on the range of `p`, as `-1` on the range of `q`, and as `0`
on the orthogonal complement of both.

More generally, in a C⋆-algebra a combination `∑ᵢ cᵢ • pᵢ` of pairwise star-orthogonal star
projections has norm at most `M` whenever `0 ≤ M` and `‖cᵢ‖ ≤ M` for every `i`
(`TauCeti.norm_sum_smul_le_of_isStarProjection`): the summands are pairwise star-orthogonal, so
the norm of the sum is the largest norm of a summand (`IsStarOrtho.nnNorm_sum`). On a Hilbert space
the combination acts as multiplication by `cᵢ` on the range of `pᵢ`; with unimodular coefficients
it is a partial isometry. For instance `t ↦ ∑ᵢ e^{2πi λᵢ t} pᵢ` is a family of partial isometries
whose restrictions to the range of `∑ᵢ pᵢ` form a unitary group there; it is a unitary group on the
whole space only when `∑ᵢ pᵢ = 1`.

## Main results

* `IsStarProjection.norm_sub_le_one`: `‖p - q‖ ≤ 1` for star-orthogonal star projections.
* `TauCeti.norm_sum_smul_le_of_isStarProjection`: `‖∑ᵢ cᵢ • pᵢ‖ ≤ M` when `0 ≤ M` and `‖cᵢ‖ ≤ M`,
  for pairwise star-orthogonal star projections.
-/

public section

open scoped Function StarRing

/-- **The difference of orthogonal projections is a contraction**: `‖p - q‖ ≤ 1` for
star-orthogonal star projections `p` and `q` of a C⋆-ring, since
`star (p - q) * (p - q) = p + q` is a star projection. -/
theorem IsStarProjection.norm_sub_le_one {E : Type*} [NonUnitalNormedRing E] [StarRing E]
    [CStarRing E] {p q : E} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ⋆⟂ q) :
    ‖p - q‖ ≤ 1 := by
  have hsq : star (p - q) * (p - q) = p + q := by
    rw [star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, h.mul_eq_zero' hq.isSelfAdjoint,
      h.mul_eq_zero hq.isSelfAdjoint]
    abel
  have h1 := (h.isStarProjection_add hp hq).norm_le
  rw [← hsq, CStarRing.norm_star_mul_self] at h1
  nlinarith [norm_nonneg (p - q)]

namespace TauCeti

/-- **Combinations of orthogonal projections.** If the `p i`, `i ∈ s`, are pairwise star-orthogonal
star projections of a C⋆-algebra, `0 ≤ M`, and every coefficient satisfies `‖c i‖ ≤ M`, then
`‖∑ i ∈ s, c i • p i‖ ≤ M`. -/
theorem norm_sum_smul_le_of_isStarProjection {A ι : Type*} [NonUnitalCStarAlgebra A]
    {s : Finset ι} {p : ι → A} (hp : ∀ i ∈ s, IsStarProjection (p i))
    (hpo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on p)) {c : ι → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ M) : ‖∑ i ∈ s, c i • p i‖ ≤ M := by
  have h : (s : Set ι).Pairwise ((· ⋆⟂ ·) on fun i ↦ c i • p i) :=
    fun i hi j hj hij ↦ ((hpo hi hj hij).smul_left (c i)).smul_right (c j)
  rw [← coe_nnNorm, IsStarOrtho.nnNorm_sum h, ← NNReal.coe_mk M hM, NNReal.coe_le_coe]
  refine Finset.sup_le fun i hi ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk]
  calc ‖c i • p i‖ ≤ ‖c i‖ * 1 := (norm_smul_le _ _).trans (by gcongr; exact (hp i hi).norm_le)
    _ ≤ M := by simpa using hc i hi

end TauCeti
