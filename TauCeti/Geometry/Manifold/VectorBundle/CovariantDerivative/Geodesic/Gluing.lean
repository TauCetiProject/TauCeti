/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Spray

/-!
# Gluing geodesics of a connection

A curve which is a geodesic of a connection on each of two closed parameter sets, with the same
velocity on their intersection, is a geodesic on their union. No matching of second derivatives is
required, because the geodesic equation determines them from the position and the velocity.

The velocity lifts of the two pieces are integral curves of the geodesic spray, and they glue to
an integral curve `z` on the union. The velocity of `z` is continuous on each piece, since the
pieces are `C²`, hence on the union; so the glued curve is again `C²`. No regularity of the
connection is assumed, and the manifold may have boundary and need not be Hausdorff.

## Main results

* `CovariantDerivative.IsGeodesicOn.union_of_isClosed`: geodesics on two closed parameter sets
  with matching velocities on the intersection glue to a geodesic on the union.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Wiley, 1963, Ch. III.
-/

public section

open Bundle Set
open TauCeti.Manifold
open scoped Manifold

namespace CovariantDerivative

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {s t : Set ℝ}

/-- Along an integral curve `z` of the spray which agrees with the velocity lift of a geodesic, the
spray is continuous: it is the velocity of that `C¹` lift. -/
private theorem IsGeodesicOn.continuousOn_geodesicSpray_comp (h : cov.IsGeodesicOn γ s)
    {z : ℝ → TangentBundle I M} (hz : IsMIntegralCurveOn z cov.geodesicSpray s)
    (hzγ : EqOn z (curveVelocityLiftWithin I γ s) s) :
    ContinuousOn (fun r ↦ (⟨z r, cov.geodesicSpray (z r)⟩ :
      TangentBundle I.tangent (TangentBundle I M))) s := by
  have hz1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 z s :=
    (h.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
      h.uniqueDiffOn.uniqueMDiffOn).congr hzγ
  refine (hz1.continuousOn_curveVelocityLiftWithin h.uniqueDiffOn.uniqueMDiffOn).congr
    fun r hr ↦ ?_
  rw [curveVelocityLiftWithin_apply,
    curveVelocityWithin_eq_of_hasMFDerivWithinAt (hz r hr) (h.uniqueDiffOn r hr)]

/-- **Gluing geodesics along closed sets of times.** A curve which is a geodesic of a connection
on each of two closed parameter sets `s` and `t`, with the same velocity within `s` and within `t`
at every parameter of `s ∩ t`, is a geodesic on `s ∪ t`. -/
theorem IsGeodesicOn.union_of_isClosed (hs : cov.IsGeodesicOn γ s) (ht : cov.IsGeodesicOn γ t)
    (hsc : IsClosed s) (htc : IsClosed t)
    (heq : ∀ r ∈ s ∩ t, curveVelocityWithin I γ s r = curveVelocityWithin I γ t r) :
    cov.IsGeodesicOn γ (s ∪ t) := by
  classical
  -- The velocity lifts of the two pieces agree on `s ∩ t`, so together they form one curve in
  -- the tangent bundle, an integral curve of the spray on `s` and on `t`.
  let z : ℝ → TangentBundle I M := fun r ↦
    if r ∈ s then curveVelocityLiftWithin I γ s r else curveVelocityLiftWithin I γ t r
  have hzs : EqOn z (curveVelocityLiftWithin I γ s) s := fun r hr ↦ by simp [z, hr]
  have hzt : EqOn z (curveVelocityLiftWithin I γ t) t := fun r hr ↦ by
    by_cases hrs : r ∈ s
    · simp only [z, hrs, ite_true, curveVelocityLiftWithin_apply, heq r ⟨hrs, hr⟩]
    · simp [z, hrs]
  have hIs := ((cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff hs.uniqueDiffOn
    hs.contMDiffOn).2 hs).congr hzs
  have hIt := ((cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff ht.uniqueDiffOn
    ht.contMDiffOn).2 ht).congr hzt
  have hI := hIs.union_of_isClosed hIt hsc htc
  have hu : UniqueDiffOn ℝ (s ∪ t) := fun r hr ↦ hr.elim
    (fun hr ↦ (hs.uniqueDiffOn r hr).mono subset_union_left)
    (fun hr ↦ (ht.uniqueDiffOn r hr).mono subset_union_right)
  have hproj : (fun r ↦ (z r).proj) = γ := funext fun r ↦ by
    by_cases hrs : r ∈ s <;> simp [z, hrs, curveVelocityLiftWithin_proj]
  have hzu : EqOn (curveVelocityLiftWithin I γ (s ∪ t)) z (s ∪ t) := fun r hr ↦ by
    simpa only [hproj] using
      (cov.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn (hu r hr) hI hr).symm
  -- The velocity of `z` is continuous on the union, so `z` is `C¹` there and `γ` is `C²`.
  have hz1 : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1 z (s ∪ t) := by
    have h := MDifferentiableOn.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 0)
      (fun r hr ↦ (hI r hr).mdifferentiableWithinAt) <| contMDiffOn_zero_iff.2 <|
        ((hs.continuousOn_geodesicSpray_comp hIs hzs).union_of_isClosed
          (ht.continuousOn_geodesicSpray_comp hIt hzt) hsc htc).congr fun r hr ↦ by
          rw [curveVelocityLiftWithin_apply,
            curveVelocityWithin_eq_of_hasMFDerivWithinAt (hI r hr) (hu r hr)]
    simpa using h
  have hγd : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (s ∪ t) := hproj ▸
    ((contMDiff_proj (TangentSpace I)).comp_contMDiffOn hz1).mdifferentiableOn one_ne_zero
  have hγ2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (s ∪ t) := by
    have h := hγd.contMDiffOn_succ_of_contMDiffOn_curveVelocityLiftWithin (n := 1)
      (hz1.congr hzu)
    simpa [one_add_one_eq_two] using h
  exact (cov.isMIntegralCurveOn_curveVelocityLiftWithin_iff hu hγ2).1 (hI.congr hzu)

end CovariantDerivative
