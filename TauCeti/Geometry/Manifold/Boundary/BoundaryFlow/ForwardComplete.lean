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
# The forward flow of an inward field on a compact manifold with boundary

Let `M` be a compact Hausdorff manifold modeled on the Euclidean half-space `𝓡∂ (n + 1)` and `v`
a smooth vector field on `M` pointing inward at every boundary point, in the sense that `-v a`
points outward (`TauCeti.IsOutwardPointing`). Then the integral curve of `v` through every point
exists for all nonnegative times, and these curves form a forward flow `Φ x t`, `t ≥ 0`, with the
semigroup law `Φ x (t + u) = Φ (Φ x t) u`, whose curves lie in the interior of `M` at every
positive time (`TauCeti.exists_forwardFlow`). Running it backwards, the integral curves of a field
pointing outward at every boundary point exist for all nonpositive times
(`TauCeti.IsOutwardPointingField.exists_backwardFlow`), and the backward flow-out of the boundary
is injective on `∂M × (-∞, 0]`, by `TauCeti.injOn_flowOut_boundary` applied to the forward flow of
the negated field. For the Liouville field of a Liouville domain this is the backward Liouville
flow used to collar the boundary of the domain by the negative half of its symplectization; this
file supplies its global existence and the injectivity of its flow-out, not its smoothness.

The interior statement is local. An integral curve defined on a left neighbourhood of a time `t`
cannot arrive at a boundary point at which the field points strictly inward
(`IsMIntegralCurveOn.not_isOutwardPointing_neg`): run backwards from `t`, the curve leaves the
boundary point with the outward velocity `-v (γ t)`, which
`TauCeti.not_isOutwardPointing_curveVelocityWithin_Ici` excludes.

Both flows are read off from the global forward integral curves `TauCeti.forwardIntegralCurve` of
`TauCeti/Geometry/Manifold/Boundary/BoundaryFlow/Global.lean`, which carry out the uniform-time
argument for compact manifolds without boundary (Lee, Lemma 9.15 and Theorem 9.16) and the
injectivity of the backward flow-out.

## Main results

* `IsMIntegralCurveOn.not_isOutwardPointing_neg`: an integral curve on a left neighbourhood of `t`
  does not meet the boundary at time `t` at a point where the field points strictly inward.
* `IsMIntegralCurveOn.apply_mem_interior_of_isOutwardPointing_neg`: if the field points inward at
  every boundary point, such a curve is in the interior of `M` at time `t`.
* `TauCeti.exists_forwardFlow`: the forward flow of an inward field on a compact manifold.
* `TauCeti.IsOutwardPointingField.exists_backwardFlow`: the backward flow of an outward field on a
  compact manifold, with injective backward flow-out of the boundary.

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

namespace TauCeti

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] {v : (x : M) → TangentSpace (𝓡∂ (n + 1)) x}

/-- **The forward flow of an inward field.** Let `v` be a smooth vector field on a compact
Hausdorff manifold modeled on `𝓡∂ (n + 1)`, pointing inward at every boundary point. Then there is
a family `Φ x t` such that for every `x` the curve `t ↦ Φ x t` starts at `x`, is an integral curve
of `v` for all times `t ≥ 0`, and lies in the interior of `M` at every positive time, and
`Φ x (t + u) = Φ (Φ x t) u` for all `t, u ≥ 0`. Each of these curves is the only integral curve of
`v` on `[0, ∞)` from its starting point, by `IsMIntegralCurveOn.eqOn_of_isPreconnected`. -/
theorem exists_forwardFlow [CompactSpace M] [T2Space M]
    (hv : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hin : ∀ a ∈ (𝓡∂ (n + 1)).boundary M, IsOutwardPointing a (-v a)) :
    ∃ Φ : M → ℝ → M, ∀ x, Φ x 0 = x ∧ IsMIntegralCurveOn (Φ x) v (Ici 0) ∧
      (∀ t, 0 < t → Φ x t ∈ (𝓡∂ (n + 1)).interior M) ∧
      ∀ t, 0 ≤ t → ∀ u, 0 ≤ u → Φ x (t + u) = Φ (Φ x t) u :=
  ⟨forwardIntegralCurve v, fun x ↦ ⟨forwardIntegralCurve_zero v x,
    isMIntegralCurveOn_forwardIntegralCurve_of_isOutwardPointing_neg hv hin x,
    fun _ ht ↦ forwardIntegralCurve_mem_interior_of_isOutwardPointing_neg hv hin x ht,
    fun _ ht _ hu ↦ (forwardIntegralCurve_add_of_isOutwardPointing_neg hv hin x ht hu).symm⟩⟩

/-- **The backward flow of an outward field.** Let `V` be a smooth vector field on a compact
Hausdorff manifold modeled on `𝓡∂ (n + 1)`, pointing outward at every boundary point. Then there
is a family `Φ x t` such that for every `x` the curve `t ↦ Φ x t` starts at `x`, is an integral
curve of `V` for all times `t ≤ 0`, and lies in the interior of `M` at every negative time, and
`Φ x (t + u) = Φ (Φ x t) u` for all `t, u ≤ 0`. Moreover the backward flow-out
`(x, t) ↦ Φ x t` of the boundary is injective on `∂M × (-∞, 0]`. -/
theorem IsOutwardPointingField.exists_backwardFlow [CompactSpace M] [T2Space M]
    {V : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} (hV : IsOutwardPointingField V) :
    ∃ Φ : M → ℝ → M, (∀ x, Φ x 0 = x ∧ IsMIntegralCurveOn (Φ x) V (Iic 0) ∧
      (∀ t, t < 0 → Φ x t ∈ (𝓡∂ (n + 1)).interior M) ∧
      ∀ t, t ≤ 0 → ∀ u, u ≤ 0 → Φ x (t + u) = Φ (Φ x t) u) ∧
      InjOn (fun p : M × ℝ ↦ Φ p.1 p.2) ((𝓡∂ (n + 1)).boundary M ×ˢ Iic 0) :=
  ⟨fun x t ↦ forwardIntegralCurve (-V) x (-t), fun x ↦ ⟨by simp [forwardIntegralCurve_zero],
    hV.isMIntegralCurveOn_Iic_forwardIntegralCurve_neg x,
    fun _ ht ↦ hV.forwardIntegralCurve_neg_mem_interior x ht,
    fun t ht u hu ↦ by
      change forwardIntegralCurve (-V) x (-(t + u)) =
        forwardIntegralCurve (-V) (forwardIntegralCurve (-V) x (-t)) (-u)
      rw [neg_add, ← forwardIntegralCurve_add_of_isOutwardPointing_neg hV.contMDiff_neg
        hV.isOutwardPointing_neg_neg x (neg_nonneg.2 ht) (neg_nonneg.2 hu)]⟩,
    hV.injOn_forwardIntegralCurve_neg⟩

end TauCeti

end
