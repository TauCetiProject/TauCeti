/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Kernels of positive operator compressions

For a symmetric operator `p` and a positive operator `q`, the kernel of `p * q * p` is the kernel
of `q * p` (`LinearMap.IsSymmetric.ker_mul_mul_of_isPositive`).

For an orthogonal projection `p` and a positive operator `q`, the zero eigenspace of
`p * q * p` on the range of `p` is `q.ker ⊓ p.range`
(`LinearMap.IsSymmetricProjection.ker_mul_mul_inf_range`). When `q` is also an orthogonal
projection, the unit eigenspace is `q.range ⊓ p.range`
(`LinearMap.IsSymmetricProjection.ker_sub_mul_mul_inf_range`). These are the two intersections
involving the range of `p` in Halmos's generic-position condition.
The bounded forms are `IsStarProjection.ker_mul_mul_inf_range` and
`IsStarProjection.ker_sub_mul_mul_inf_range`.

## References

* P. R. Halmos, *Two Subspaces*, Trans. Amer. Math. Soc. **144** (1969), pp. 381–389,
  Theorem 2 and its proof.
-/

public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {p q : E →ₗ[𝕜] E}

/-- For symmetric `p` and positive `q`, left multiplication by `p` leaves the kernel of
`q * p` unchanged. -/
theorem IsSymmetric.ker_mul_mul_of_isPositive (hp : p.IsSymmetric) (hq : q.IsPositive) :
    (p * q * p).ker = (q * p).ker := by
  ext x
  simp only [mem_ker, _root_.mul_apply_eq_comp]
  refine ⟨fun h ↦ hq.apply_eq_zero_of_inner_map_self_eq_zero ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← hp, h, inner_zero_left]

/-- On the range of an orthogonal projection, a positive operator and its compression have the
same kernel. -/
theorem IsSymmetricProjection.ker_mul_mul_inf_range
    (hp : p.IsSymmetricProjection) (hq : q.IsPositive) :
    (p * q * p).ker ⊓ p.range = q.ker ⊓ p.range := by
  rw [hp.isSymmetric.ker_mul_mul_of_isPositive hq]
  ext x
  simp only [Submodule.mem_inf, mem_ker, _root_.mul_apply_eq_comp]
  exact and_congr_left fun hx ↦ by rw [(IsIdempotentElem.mem_range_iff hp.isIdempotentElem).mp hx]

/-- For orthogonal projections `p` and `q`, the unit eigenspace of the compression of `q` to the
range of `p` is the intersection of the two ranges. -/
theorem IsSymmetricProjection.ker_sub_mul_mul_inf_range
    (hp : p.IsSymmetricProjection) (hq : q.IsSymmetricProjection) :
    (p - p * q * p).ker ⊓ p.range = q.range ⊓ p.range := by
  have hcompress : p * (1 - q) * p = p - p * q * p := by
    rw [mul_one_sub_mul, hp.isIdempotentElem.eq]
  have hcomplement : (1 - q).IsSymmetricProjection :=
    ⟨hq.isIdempotentElem.one_sub, LinearMap.IsSymmetric.one.sub hq.isSymmetric⟩
  rw [← hcompress, hp.ker_mul_mul_inf_range hcomplement.isPositive,
    ← LinearMap.IsIdempotentElem.range_eq_ker_one_sub hq.isIdempotentElem]

end LinearMap

namespace IsStarProjection

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {p q : E →L[𝕜] E}

/-- On the range of a bounded orthogonal projection, a positive operator and its compression have
the same kernel. -/
theorem ker_mul_mul_inf_range (hp : IsStarProjection p) (hq : q.IsPositive) :
    (p * q * p).ker ⊓ p.range = q.ker ⊓ p.range := by
  simpa only [toLinearMap_mul] using
    hp.isSymmetricProjection.ker_mul_mul_inf_range hq.toLinearMap

/-- The unit eigenspace of the compression of a bounded orthogonal projection `q` to the range of a
bounded orthogonal projection `p` is the intersection of their ranges. -/
theorem ker_sub_mul_mul_inf_range (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (p - p * q * p).ker ⊓ p.range = q.range ⊓ p.range := by
  simpa only [toLinearMap_sub, toLinearMap_mul] using
    hp.isSymmetricProjection.ker_sub_mul_mul_inf_range hq.isSymmetricProjection

end IsStarProjection
