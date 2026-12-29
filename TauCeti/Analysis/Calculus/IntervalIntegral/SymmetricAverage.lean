/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Topology.MetricSpace.Lipschitz.Slope
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Symmetric interval averages

The average `⨍ t in x - r..x + r, f t` of a function over a moving interval of fixed radius is
differentiable in the center `x` when `f` is integrable on the interval, and strongly measurable
near and continuous at both ends. Its derivative is the centered difference quotient, which
converges to the original derivative as `r → 0` wherever that derivative exists. Symmetry and
concavity survive on intervals with room for the averaging window. This allows approximation of
concave graphs together with their arc lengths on compact subintervals.

The derivative comes from the two-endpoint fundamental theorem of calculus
`intervalIntegral.integral_hasFDerivAt`. The graph integral limit also uses Rademacher's theorem
in the form `LocallyLipschitzOn.ae_differentiableAt_of_mem`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {r x : ℝ}

/-- Reflection symmetry on the averaging window gives equal averages at opposite centers. -/
theorem intervalAverage_neg_sub_add_of_even (he : ∀ t ∈ uIcc (x - r) (x + r), f (-t) = f t) :
    ⨍ t in -x - r..-x + r, f t = ⨍ t in x - r..x + r, f t := by
  have h := intervalIntegral.integral_congr (μ := volume) he
  rw [intervalIntegral.integral_comp_neg, neg_add', neg_sub', sub_neg_eq_add] at h
  simp only [interval_average_eq, add_sub_sub_cancel, h]

variable [CompleteSpace E]

/-- The derivative of a symmetric interval average with respect to the center is the centered
difference quotient. The function must be interval integrable on the window and strongly measurable
near its two ends, but continuity is needed only at those ends. -/
theorem _root_.IntervalIntegrable.hasDerivAt_intervalAverage_sub_add
    (hf : IntervalIntegrable f volume (x - r) (x + r))
    (hma : StronglyMeasurableAtFilter f (𝓝 (x - r)))
    (hmb : StronglyMeasurableAtFilter f (𝓝 (x + r)))
    (ha : ContinuousAt f (x - r)) (hb : ContinuousAt f (x + r)) :
    HasDerivAt (fun y ↦ ⨍ t in y - r..y + r, f t) ((2 * r)⁻¹ • (f (x + r) - f (x - r))) x := by
  have hd := intervalIntegral.integral_hasFDerivAt hf hma hmb ha hb
  have hg := ((hasDerivAt_id' x).sub_const r).prodMk ((hasDerivAt_id' x).add_const r)
  simpa [Function.comp_def, Pi.smul_def, interval_average_eq, ← two_mul] using
    (hd.comp_hasDerivAt x hg).const_smul (2 * r)⁻¹

/-- The derivative of a symmetric interval average with respect to the center, for a function
continuous on an open set containing the interval. -/
theorem _root_.ContinuousOn.hasDerivAt_intervalAverage_sub_add {s : Set ℝ} (hf : ContinuousOn f s)
    (hs : IsOpen s) (h : uIcc (x - r) (x + r) ⊆ s) :
    HasDerivAt (fun y ↦ ⨍ t in y - r..y + r, f t) ((2 * r)⁻¹ • (f (x + r) - f (x - r))) x :=
  have ha := h left_mem_uIcc
  have hb := h right_mem_uIcc
  (hf.mono h).intervalIntegrable.hasDerivAt_intervalAverage_sub_add
    (hf.stronglyMeasurableAtFilter hs _ ha) (hf.stronglyMeasurableAtFilter hs _ hb)
    (hf.continuousAt (hs.mem_nhds ha)) (hf.continuousAt (hs.mem_nhds hb))

/-- Symmetric interval averages tend to the value at the center at points of continuity, for a
function strongly measurable near the center. -/
theorem _root_.ContinuousAt.tendsto_intervalAverage_sub_add (hf : ContinuousAt f x)
    (hm : StronglyMeasurableAtFilter f (𝓝 x)) :
    Tendsto (fun r ↦ ⨍ t in x - r..x + r, f t) (𝓝[≠] 0) (𝓝 (f x)) := by
  have hd := intervalIntegral.integral_hasFDerivAt IntervalIntegrable.refl hm hm hf hf
  have hg := ((hasDerivAt_id' (0 : ℝ)).const_sub x).prodMk ((hasDerivAt_id' 0).const_add x)
  have h := (hd.comp_hasDerivAt_of_eq 0 hg (by simp)).tendsto_slope_zero.const_smul (2⁻¹ : ℝ)
  convert h using 2
  · simp [interval_average_eq, ← two_mul, smul_smul, mul_comm]
  · simp [← two_smul ℝ (f x), smul_smul]

/-- A Lipschitz constant on the window controls the derivative of the moving average. -/
theorem _root_.LipschitzOnWith.norm_deriv_intervalAverage_sub_add_le {K : NNReal} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) (hs : IsOpen s) (h : uIcc (x - r) (x + r) ⊆ s) :
    ‖deriv (fun y ↦ ⨍ t in y - r..y + r, f t) x‖ ≤ K := by
  rw [(hf.continuousOn.hasDerivAt_intervalAverage_sub_add hs h).deriv]
  simpa only [slope_def_module, add_sub_sub_cancel, ← two_mul] using
    hf.norm_slope_le (h left_mem_uIcc) (h right_mem_uIcc)

end NormedSpace

/-- Symmetric averaging preserves concavity wherever the whole window stays in the domain. -/
theorem _root_.ConcaveOn.intervalAverage_sub_add {f : ℝ → ℝ} {r : ℝ} {s u : Set ℝ}
    (hf : ConcaveOn ℝ s f) (hu : Convex ℝ u) (hr : 0 ≤ r)
    (h : ∀ x ∈ u, ∀ t ∈ Icc (-r) r, x + t ∈ s) :
    ConcaveOn ℝ u (fun x ↦ ⨍ t in x - r..x + r, f t) := by
  have hc : ConcaveOn ℝ u fun x ↦ ∫ t in Icc (-r) r, f (x + t) := by
    refine integral_concaveOn_of_integrand_ae hu ?_ fun x hx ↦
      ((hf.translate_right x).subset (h x hx) (convex_Icc _ _)).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hf.translate_left t).subset (fun x hx ↦ by simpa [add_comm] using h x hx t ht) hu
  refine (hc.smul (inv_nonneg.2 (mul_nonneg zero_le_two hr))).congr fun x _ ↦ ?_
  simp only [interval_average_eq, add_sub_sub_cancel, ← two_mul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr),
    intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

open Metric

/-- On compact subsets of an open domain, symmetric averaging of a locally Lipschitz
graph preserves in the limit every integral with continuous integrand in position,
height and slope. This includes weighted arc length. -/
theorem _root_.LocallyLipschitzOn.tendsto_integral_intervalAverage_sub_add_deriv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E} {s k : Set ℝ}
    (hf : LocallyLipschitzOn s f) (hs : IsOpen s) (hk : IsCompact k) (hks : k ⊆ s)
    {F : ℝ × E × E → G} (hF : Continuous F) :
    Tendsto (fun r ↦ ∫ x in k, F (x, ⨍ t in x - r..x + r, f t,
        deriv (fun y ↦ ⨍ t in y - r..y + r, f t) x))
      (𝓝[>] 0) (𝓝 (∫ x in k, F (x, f x, deriv f x))) := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨U, hU, δ, hδ, hcU, hsub, hball⟩ := hk.exists_isOpen_closedBall_subset hs hks
  obtain ⟨K, hK⟩ := (hf.mono hsub).exists_lipschitzOnWith_of_compact hcU
  obtain ⟨M, hM⟩ := hcU.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨B, hB⟩ := (hk.prod ((isCompact_closedBall (0 : E) M).prod
    (isCompact_closedBall (0 : E) (K : ℝ)))).exists_bound_of_continuousOn hF.continuousOn
  have hdom : U ⊆ s := subset_closure.trans hsub
  have hw : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ k, uIcc (x - r) (x + r) ⊆ U := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr x hx
    rw [uIcc_of_le (by linarith [hr.1]), ← Real.closedBall_eq_Icc]
    exact hball x hx r hr.2
  let : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [hw] with r hr
    have hc : ContinuousOn (fun x ↦ ⨍ t in x - r..x + r, f t) k := fun x hx ↦
      (hf.continuousOn.hasDerivAt_intervalAverage_sub_add hs
        ((hr x hx).trans hdom)).continuousAt.continuousWithinAt
    exact hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk
      ((hc.aestronglyMeasurable hk.measurableSet).prodMk (aestronglyMeasurable_deriv _ _)))
  · refine ⟨B, ?_⟩
    filter_upwards [hw] with r hwin
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have h := hwin x hx
    have hb : ∀ t ∈ Ι (x - r) (x + r), ‖f t‖ ≤ M := fun t ht ↦
      hM t (subset_closure (h (uIoc_subset_uIcc ht)))
    refine hB _ ⟨hx, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact norm_setAverage_le_of_norm_le_const
        ((norm_nonneg _).trans (hM _ (subset_closure (h left_mem_uIcc)))) hb
    · rw [mem_closedBall, dist_zero_right]
      exact (hK.mono subset_closure).norm_deriv_intervalAverage_sub_add_le hU h
  · filter_upwards [ae_restrict_mem hk.measurableSet,
      ae_restrict_of_ae (hf.ae_differentiableAt_of_mem hs)] with x hx hd
    have hc := hf.continuousOn
    refine (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      ((((hc.continuousAt (hs.mem_nhds (hks hx))).tendsto_intervalAverage_sub_add
        (hc.stronglyMeasurableAtFilter hs x (hks hx))).mono_left
        (nhdsGT_le_nhdsNE 0)).prodMk_nhds ?_))
    refine ((hd (hks hx)).hasDerivAt.tendsto_centered_difference_quotient.mono_left
      (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [hw] with r hr
    exact (hc.hasDerivAt_intervalAverage_sub_add hs ((hr x hx).trans hdom)).deriv.symm

end TauCeti
