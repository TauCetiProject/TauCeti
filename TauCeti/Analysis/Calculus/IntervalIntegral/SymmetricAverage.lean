/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Integral

/-!
# Symmetric interval averages

Averaging a continuous real function over a moving interval gives a differentiable
approximation. Its derivative is the centered difference quotient, so it converges to
the original derivative wherever that derivative exists. Symmetry and concavity survive
on intervals with room for the averaging window. This allows approximation of concave
graphs together with their arc lengths on compact subintervals.

The graph integral limit uses the two-endpoint fundamental theorem of calculus
`intervalIntegral.integral_hasFDerivAt` and Rademacher's theorem in the form
`LocallyLipschitzOn.ae_differentiableAt_of_mem`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

/-- The average of `f` between `x - r` and `x + r`, with value zero at radius zero. -/
def symmetricAverage (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (∫ t in x - r..x + r, f t) / (2 * r)

variable {f : ℝ → ℝ} {r x : ℝ} {s : Set ℝ}

/-- The moving-interval formula for the symmetric average. -/
theorem symmetricAverage_apply (f : ℝ → ℝ) (r x : ℝ) :
    symmetricAverage f r x = (∫ t in x - r..x + r, f t) / (2 * r) := (rfl)

@[simp] theorem symmetricAverage_zero (f : ℝ → ℝ) : symmetricAverage f 0 = 0 := by
  ext
  simp [symmetricAverage_apply]

/-- Equivalently, average the translates of `f` over a fixed interval. -/
theorem symmetricAverage_eq_integral_add (f : ℝ → ℝ) (r x : ℝ) :
    symmetricAverage f r x = (∫ t in -r..r, f (x + t)) / (2 * r) := by
  rw [symmetricAverage_apply, intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

/-- Reflection symmetry on the averaging window gives equal averages at opposite centers. -/
theorem symmetricAverage_neg_of_even (he : ∀ t ∈ uIcc (x - r) (x + r), f (-t) = f t) :
    symmetricAverage f r (-x) = symmetricAverage f r x := by
  have h := intervalIntegral.integral_congr (f := fun t ↦ f (-t)) (g := f)
    (μ := volume) (a := x - r) (b := x + r) fun t ht ↦ he t ht
  rw [intervalIntegral.integral_comp_neg] at h
  simpa only [symmetricAverage_apply, neg_add, neg_neg, sub_eq_add_neg, add_comm] using
    congrArg (· / (2 * r)) h

/-- The derivative with respect to the center is the centered difference quotient. -/
theorem hasDerivAt_symmetricAverage (hs : IsOpen s) (hf : ContinuousOn f s)
    (h : uIcc (x - r) (x + r) ⊆ s) :
    HasDerivAt (symmetricAverage f r) ((f (x + r) - f (x - r)) / (2 * r)) x := by
  have ha := h left_mem_uIcc
  have hb := h right_mem_uIcc
  have hd := intervalIntegral.integral_hasFDerivAt (hf.mono h).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hs _ ha) (hf.stronglyMeasurableAtFilter hs _ hb)
    (hf.continuousAt (hs.mem_nhds ha)) (hf.continuousAt (hs.mem_nhds hb))
  have hg := ((hasDerivAt_id' x).sub_const r).prodMk ((hasDerivAt_id' x).add_const r)
  unfold symmetricAverage
  simpa [Function.comp_def] using (hd.comp_hasDerivAt x hg).div_const (2 * r)

/-- Symmetric averages tend to the original value at points of local continuity. -/
theorem tendsto_symmetricAverage (hs : IsOpen s) (hf : ContinuousOn f s) (hx : x ∈ s) :
    Tendsto (fun r ↦ symmetricAverage f r x) (𝓝[≠] 0) (𝓝 (f x)) := by
  have hm := hf.stronglyMeasurableAtFilter (μ := volume) hs _ hx
  have hc := hf.continuousAt (hs.mem_nhds hx)
  have hd := intervalIntegral.integral_hasFDerivAt IntervalIntegrable.refl hm hm hc hc
  have hg := ((hasDerivAt_id' (0 : ℝ)).const_sub x).prodMk ((hasDerivAt_id' 0).const_add x)
  have h := hd.comp_hasDerivAt_of_eq 0 hg (by simp)
  have hlim := h.tendsto_slope_zero.div_const 2
  convert hlim using 2
  · simp [symmetricAverage_apply, smul_eq_mul]
    ring
  · simp

/-- Centered difference quotients converge at any point of differentiability. -/
theorem _root_.HasDerivAt.tendsto_centered_difference_quotient {d : ℝ} (hd : HasDerivAt f d x) :
    Tendsto (fun r ↦ (f (x + r) - f (x - r)) / (2 * r)) (𝓝[≠] 0) (𝓝 d) := by
  have ha := hd.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add x) (by simp)
  have hb := hd.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_sub x) (by simp)
  have h := (ha.sub hb).tendsto_slope_zero.div_const 2
  simp only [Function.comp_apply, Pi.sub_apply, zero_add, sub_zero, add_zero, sub_self,
    smul_eq_mul, mul_one, mul_neg] at h
  convert h using 2 <;> ring

/-- Symmetric averaging preserves concavity wherever the whole window stays in the domain. -/
theorem _root_.ConcaveOn.symmetricAverage (hf : ConcaveOn ℝ s f)
    {u : Set ℝ} (hu : Convex ℝ u) (hr : 0 ≤ r)
    (h : ∀ x ∈ u, ∀ t ∈ Icc (-r) r, x + t ∈ s) :
    ConcaveOn ℝ u (symmetricAverage f r) := by
  have hi (x) (hx : x ∈ u) : IntervalIntegrable (fun t ↦ f (x + t)) volume (-r) r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self hr)).mpr
      (((hf.translate_right x).subset (fun t ht ↦ h x hx t ht) (convex_Icc _ _)).integrableOn_Icc)
  refine ⟨hu, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [symmetricAverage_eq_integral_add, smul_eq_mul, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi x hx).const_mul _) ((hi y hy).const_mul _)]
  refine intervalIntegral.integral_mono_on (neg_le_self hr)
    (((hi x hx).const_mul _).add ((hi y hy).const_mul _)) (hi _ (hu hx hy ha hb hab)) ?_
  intro t ht
  have ht' (z) (hz : z ∈ u) : t + z ∈ s := by rw [add_comm]; exact h z hz t ht
  exact (hf.translate_left t).2 (ht' x hx) (ht' y hy) ha hb hab

open Metric
open scoped NNReal

/-- A pointwise bound on a window also bounds the average over that window. -/
theorem norm_symmetricAverage_le {C : ℝ}
    (h : ∀ t ∈ uIcc (x - r) (x + r), ‖f t‖ ≤ C) :
    ‖symmetricAverage f r x‖ ≤ C := by
  have he : x + r - (x - r) = 2 * r := by ring
  rw [symmetricAverage_apply, norm_div, Real.norm_eq_abs (2 * r)]
  apply div_le_of_le_mul₀ (abs_nonneg _) ((norm_nonneg _).trans (h _ left_mem_uIcc))
  simpa only [he] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := x - r) (b := x + r) fun t ht ↦ h t (uIoc_subset_uIcc ht)

/-- A Lipschitz constant on the window controls the derivative of the moving average. -/
theorem _root_.LipschitzOnWith.norm_deriv_symmetricAverage_le {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : IsOpen s)
    (h : uIcc (x - r) (x + r) ⊆ s) : ‖deriv (symmetricAverage f r) x‖ ≤ K := by
  rw [(hasDerivAt_symmetricAverage hs hf.continuousOn h).deriv, norm_div]
  apply div_le_of_le_mul₀ (norm_nonneg _) K.coe_nonneg
  simpa only [show x + r - (x - r) = 2 * r by ring] using
    hf.norm_sub_le (h right_mem_uIcc) (h left_mem_uIcc)

/-- On compact subsets of an open domain, symmetric averaging of a locally Lipschitz
graph preserves in the limit every integral with continuous integrand in position,
height and slope. This includes weighted arc length. -/
theorem _root_.LocallyLipschitzOn.tendsto_integral_symmetricAverage_deriv
    (hf : LocallyLipschitzOn s f) (hs : IsOpen s) {k : Set ℝ} (hk : IsCompact k) (hks : k ⊆ s)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun r ↦ ∫ x in k, F (x, symmetricAverage f r x, deriv (symmetricAverage f r) x))
      (𝓝[>] 0) (𝓝 (∫ x in k, F (x, f x, deriv f x))) := by
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_cthickening_subset_open hs hks
  obtain ⟨K, hK⟩ := (hf.mono hsub).exists_lipschitzOnWith_of_compact hk.cthickening
  obtain ⟨M, hM⟩ := hk.cthickening.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨B, hB⟩ := (hk.prod ((isCompact_closedBall (0 : ℝ) M).prod
    (isCompact_closedBall (0 : ℝ) (K : ℝ)))).exists_bound_of_continuousOn hF.continuousOn
  have hthin := thickening_subset_cthickening δ k
  have hdom := hthin.trans hsub
  have hw : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ x ∈ k, uIcc (x - r) (x + r) ⊆ thickening δ k := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with r (hr : 0 < r) (hrδ : r < δ)
    intro x hx
    rw [uIcc_of_le (by linarith), ← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball hrδ).trans (ball_subset_thickening hx δ)
  let : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk.measure_lt_top (μ := volume)⟩
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [hw] with r hr
    have hc : ContinuousOn (symmetricAverage f r) k := fun x hx ↦
      (hasDerivAt_symmetricAverage hs hf.continuousOn
        ((hr x hx).trans hdom)).continuousAt.continuousWithinAt
    exact hF.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk
      ((hc.aestronglyMeasurable hk.measurableSet).prodMk (measurable_deriv _).aestronglyMeasurable))
  · refine ⟨B, ?_⟩
    filter_upwards [hw] with r hwin
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have h := hwin x hx
    refine hB _ ⟨hx, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact norm_symmetricAverage_le fun t ht ↦ hM t (hthin (h ht))
    · rw [mem_closedBall, dist_zero_right]
      exact (hK.mono hthin).norm_deriv_symmetricAverage_le isOpen_thickening h
  · filter_upwards [ae_restrict_mem hk.measurableSet,
      ae_restrict_of_ae (hf.ae_differentiableAt_of_mem hs)] with x hx hd
    refine (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (((tendsto_symmetricAverage hs hf.continuousOn (hks hx)).mono_left
        (nhdsGT_le_nhdsNE 0)).prodMk_nhds ?_))
    refine ((hd (hks hx)).hasDerivAt.tendsto_centered_difference_quotient.mono_left
      (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [hw] with r hr
    exact (hasDerivAt_symmetricAverage hs hf.continuousOn ((hr x hx).trans hdom)).deriv.symm

end TauCeti
