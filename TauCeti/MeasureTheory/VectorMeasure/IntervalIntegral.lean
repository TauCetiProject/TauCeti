/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Continuity of indefinite vector-measure integrals

An integrable function has a continuous cumulative integral at every point which is not an
atom of the variation measure, and also at every point which is isolated from the left, such as a
bottom element or a point with a predecessor. In particular, for an atomless vector measure,
integration over `(a,t]` gives a continuous path up to a finite horizon, even for merely L¹
integrands.

The endpoint condition concerns the variation, not just the value of the vector measure on a
large set: cancellation does not control the integral. These results apply to signed Stieltjes
measures and to continuous bilinear pairings with vector-valued integrators.

The proof adapts the dominated-convergence argument of Mathlib's
`intervalIntegral.continuousWithinAt_primitive` in
`Mathlib.MeasureTheory.Integral.DominatedConvergence` to vector measures on ordered spaces.
The finite-horizon result is the vector-measure counterpart of
`intervalIntegral.continuousOn_primitive` and `intervalIntegral.continuousOn_primitive_Icc`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace MeasureTheory.VectorMeasure

variable {α E F G : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [FirstCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : VectorMeasure α F} {f : α → E} {B : E →L[ℝ] F →L[ℝ] G}

/-- The cumulative integral of an L¹ function is continuous at any point `t` such that the
variation has no mass at `t` if `t` is not isolated from the left. No continuity of the integrand
is required. -/
theorem Integrable.continuousAt_primitive_Iic (hf : μ.Integrable f) {t : α}
    (ht : (𝓝[<] t).NeBot → μ.variation {t} = 0) :
    ContinuousAt (fun u ↦ ∫ᵛ x in Iic u, f x ∂[B; μ]) t := by
  simp_rw [← integral_indicator measurableSet_Iic]
  refine continuousAt_of_dominated
    (Eventually.of_forall fun u ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun u ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _)
    hf.norm ?_
  have hleft : ∀ᵐ x ∂μ.variation, x = t → ∀ᶠ u in 𝓝 t, t ≤ u := by
    rcases (𝓝[<] t).eq_or_neBot with h | h
    · have hfalse : ∀ᶠ _ in 𝓝[<] t, False := by simp [h]
      exact .of_forall fun _ _ ↦
        (eventually_nhdsWithin_iff.1 hfalse).mono fun _ hu ↦ not_lt.1 hu
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ht h)] with x hx hxt
      exact absurd hxt hx
  filter_upwards [hleft] with x hx
  rcases lt_trichotomy x t with hxt | rfl | htx
  · exact (continuousAt_const (y := f x)).congr_of_eventuallyEq
      ((eventually_gt_nhds hxt).mono fun u hu ↦ by simp [hu.le])
  · -- Here `x ≤ u` for all `u` near `x`.
    exact (continuousAt_const (y := f x)).congr_of_eventuallyEq
      ((hx rfl).mono fun u hu ↦ by simp [hu])
  · exact (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
      ((eventually_lt_nhds htx).mono fun u hu ↦ by simp [hu.not_ge])

/-- An L¹ function has a continuous cumulative integral against an atomless vector measure. -/
theorem Integrable.continuous_primitive_Iic (hf : μ.Integrable f)
    [NullSingletonClass μ.variation] :
    Continuous (fun t ↦ ∫ᵛ x in Iic t, f x ∂[B; μ]) :=
  continuous_iff_continuousAt.2 fun _ ↦
    hf.continuousAt_primitive_Iic fun _ ↦ measure_singleton _

/-- The indefinite integral of a function integrable only on `(a,b]` is continuous on `Iic b`, when
the variation measure has no atoms at the points of `(a,b]` which are not isolated from the left.
Atoms outside the integration horizon, including at `a`, are allowed. This includes an empty or
zero-length horizon. -/
theorem IntegrableOn.continuousOn_Iic_primitive_Ioc {a b : α}
    (hf : μ.IntegrableOn f (Ioc a b))
    (hμ : ∀ t ∈ Ioc a b, (𝓝[<] t).NeBot → μ.variation {t} = 0) :
    ContinuousOn (fun t ↦ ∫ᵛ x in Ioc a t, f x ∂[B; μ]) (Iic b) := by
  have hc : Continuous fun t ↦ ∫ᵛ x in Iic t, f x ∂[B; μ.restrict (Ioc a b)] := by
    refine continuous_iff_continuousAt.2 fun t ↦ hf.continuousAt_primitive_Iic fun ht ↦ ?_
    rw [variation_restrict measurableSet_Ioc]
    by_cases htab : t ∈ Ioc a b
    · simpa [Measure.restrict_apply, htab] using hμ t htab ht
    · simp [Measure.restrict_apply, htab]
  refine hc.continuousOn.congr fun t ht ↦ ?_
  dsimp only
  rw [restrict_restrict _ measurableSet_Iic measurableSet_Ioc, Iic_inter_Ioc_of_le ht]

omit [OrderClosedTopology α] [FirstCountableTopology α] in
/-- If `s ⋖ t` and the variation has no mass at `t`, then the cumulative integrals over `(a, s]` and
over `(a, t]` agree: the indefinite integral does not jump at `t`. -/
theorem _root_.CovBy.setIntegral_Ioc_vectorMeasure_eq [ClosedIicTopology α] {a s t : α}
    (hst : s ⋖ t) (ht : μ.variation {t} = 0) :
    ∫ᵛ x in Ioc a s, f x ∂[B; μ] = ∫ᵛ x in Ioc a t, f x ∂[B; μ] := by
  refine VectorMeasure.setIntegral_congr_set measurableSet_Ioc measurableSet_Ioc <|
    (measure_eq_zero_iff_ae_notMem.1 ht).mono fun x hx ↦ ?_
  rw [mem_singleton_iff] at hx
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.trans hst.le, fun h ↦ hst.le_of_lt (h.lt_of_ne hx)⟩

end MeasureTheory.VectorMeasure
