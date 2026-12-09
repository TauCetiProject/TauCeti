/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import TauCeti.Geometry.Manifold.Boundary.BoundaryFlow.Global

/-!
# Integral curves of an inward field stay off the boundary

Let `M` be a manifold modeled on the Euclidean half-space `𝓡∂ (n + 1)` and `v` a vector field on
`M` pointing inward at every boundary point, in the sense that `-v a` points outward
(`TauCeti.IsOutwardPointing`). The statement is local: an integral curve defined on a left
neighbourhood of a time `t` cannot arrive at a boundary point at which the field points strictly
inward (`IsMIntegralCurveOn.not_isOutwardPointing_neg`): run backwards from `t`, the curve leaves
the boundary point with the outward velocity `-v (γ t)`, which
`TauCeti.not_isOutwardPointing_curveVelocityWithin_Ici` excludes.

The global flows are the forward integral curves `TauCeti.forwardIntegralCurve` of
`TauCeti/Geometry/Manifold/Boundary/BoundaryFlow/Global.lean`, which carry out the uniform-time
argument for compact manifolds without boundary (Lee, Lemma 9.15 and Theorem 9.16) and the
injectivity of the backward flow-out. On a compact Hausdorff manifold with boundary, the forward
flow of an inward field is `forwardIntegralCurve v`, with
`forwardIntegralCurve_zero`, `isMIntegralCurveOn_forwardIntegralCurve_of_isOutwardPointing_neg`,
`forwardIntegralCurve_mem_interior_of_isOutwardPointing_neg` and
`forwardIntegralCurve_add_of_isOutwardPointing_neg` giving the initial value, the integral curve
property, the interior at positive times and the semigroup law. The backward flow of an outward
field `V` is `fun x t ↦ forwardIntegralCurve (-V) x (-t)`, with
`IsOutwardPointingField.isMIntegralCurveOn_Iic_forwardIntegralCurve_neg`,
`IsOutwardPointingField.forwardIntegralCurve_neg_mem_interior` and
`IsOutwardPointingField.injOn_forwardIntegralCurve_neg`. For the Liouville field of a Liouville
domain this is the backward Liouville flow used to collar the boundary of the domain by the
negative half of its symplectization.

## Main results

* `IsMIntegralCurveOn.not_isOutwardPointing_neg`: an integral curve on a left neighbourhood of `t`
  does not meet the boundary at time `t` at a point where the field points strictly inward.
* `IsMIntegralCurveOn.apply_mem_interior_of_isOutwardPointing_neg`: if the field points inward at
  every boundary point, such a curve is in the interior of `M` at time `t`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Lemma 9.15,
  Theorem 9.16 and Theorem 9.34.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  §2(a) (the completion of a Liouville domain along the backward Liouville flow).
-/

public section

open Filter Function Manifold Set
open scoped ContDiff Manifold Pointwise Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

namespace IsMIntegralCurveOn

open TauCeti

variable {v : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {γ : ℝ → M} {s : Set ℝ} {t : ℝ}

/-- **Integral curves do not arrive at the boundary where the field points inward.** If `γ` is an
integral curve of `v` on a set `s` of times which is a neighbourhood of `t` on the left, then
`v` does not point strictly inward at `γ t`: either `γ t` is an interior point, or `-v (γ t)` is
not outward. -/
theorem not_isOutwardPointing_neg (hγ : IsMIntegralCurveOn γ v s) (ht : t ∈ s)
    (hs : s ∈ 𝓝[≤] t) : ¬IsOutwardPointing (γ t) (-v (γ t)) := by
  -- Reversed in time, `γ` runs for parameters `≥ -t` with velocity `-v (γ t)` at `-t`.
  have hs' : -s ∈ 𝓝[≥] (-t) := by
    obtain ⟨l, hl, hls⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hs
    refine mem_of_superset (Ico_mem_nhdsGE (neg_lt_neg (mem_Iio.mp hl))) fun r hr ↦ hls ?_
    exact ⟨lt_neg_of_lt_neg hr.2, neg_le.mp hr.1⟩
  have hc := ((hγ.comp_neg) (-t) (by rwa [Set.mem_neg, neg_neg])).mono_of_mem_nhdsWithin hs'
  have h := not_isOutwardPointing_curveVelocityWithin_Ici (n := n) (fun r ↦ γ (-r)) (-t)
  rw [Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt hc (uniqueDiffWithinAt_Ici _)] at h
  simp only [Pi.neg_apply] at h
  rwa [neg_neg] at h

/-- **Integral curves stay off the boundary of an inward field.** If `v` points inward at every
boundary point and `γ` is an integral curve of `v` on a set of times which is a neighbourhood of
`t` on the left, then `γ t` is an interior point. -/
theorem apply_mem_interior_of_isOutwardPointing_neg (hγ : IsMIntegralCurveOn γ v s) (ht : t ∈ s)
    (hs : s ∈ 𝓝[≤] t) (hin : ∀ a ∈ (𝓡∂ (n + 1)).boundary M, IsOutwardPointing a (-v a)) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with h | h
  · exact h
  · exact absurd (hin _ h) (hγ.not_isOutwardPointing_neg ht hs)

end IsMIntegralCurveOn

end
