/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Function

/-!
# Concave functions have nonpositive distributional second derivatives

Let `u` be a Lipschitz function that is concave on an open set of a finite-dimensional real normed
space. For a nonnegative Lipschitz test function `η` with compact support in this set and any
direction `v`, the integral of `Dη(v) * Du(v)` is nonnegative
(`ConcaveOn.integral_fderiv_mul_fderiv_nonneg`). This is the weak form of the statement that the
second derivative of a concave function is nonpositive. It requires no second differentiability of
`u`, and applies for instance to the distance to the complement of a convex set.
-/

public section

open Metric Set MeasureTheory Filter
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {u η : E → ℝ} {C D : ℝ≥0}

/-- Difference quotients along a line of a Lipschitz function are uniformly bounded. -/
private theorem LipschitzWith.norm_inv_mul_sub_add_smul_le {f : E → ℝ} (hf : LipschitzWith C f)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    ‖t⁻¹ * (f (x + t • v) - f x)‖ ≤ C * ‖v‖ := by
  have h := hf.dist_le_mul (x + t • v) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg ht.le] at h
  rw [norm_mul, norm_inv, Real.norm_of_nonneg ht.le]
  calc t⁻¹ * ‖f (x + t • v) - f x‖ ≤ t⁻¹ * (C * (t * ‖v‖)) := by gcongr
    _ = C * ‖v‖ := by field_simp

/-- If `η` has compact support, its differences under translations of size at most one are
supported in a fixed compact neighbourhood of its support. -/
private theorem sub_add_smul_eq_zero_of_notMem_cthickening {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    {x v : E} (hx : x ∉ cthickening ‖v‖ (tsupport η)) : η (x + t • v) - η x = 0 := by
  have h1 : η x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (self_subset_cthickening _ h)
  have h2 : η (x + t • v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    refine mem_cthickening_of_dist_le x (x + t • v) ‖v‖ _ h ?_
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  rw [h1, h2, sub_self]

private theorem tendsto_inv_mul_sub_add_smul {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (v : E) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • v) - f x)) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
  have h : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  simpa using h.tendsto_slope_zero_right

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
/-- The finite second differences of a concave function are nonpositive when tested against a
nonnegative test function, for all sufficiently small translations. -/
private theorem ConcaveOn.integral_sub_mul_sub_nonneg (hu : ConcaveOn ℝ Ω u)
    (huL : Continuous u) (hηL : Continuous η) (hηc : HasCompactSupport η)
    (hη : ∀ x, 0 ≤ η x) {w : E}
    (hw : ∀ x ∈ tsupport η, x + w ∈ Ω ∧ x - w ∈ Ω) :
    0 ≤ ∫ x, (η (x + w) - η x) * (u (x + w) - u x) ∂μ := by
  have hint (g : E → ℝ) (hg : Continuous g) (a : E) :
      Integrable (fun x ↦ η (x + a) * g x) μ :=
    ((hηL.comp (continuous_id.add continuous_const)).mul hg).integrable_of_hasCompactSupport
      (hηc.comp_homeomorph (Homeomorph.addRight a)).mul_right
  have hA : Integrable (fun x ↦ η x * (u (x + w) - u x)) μ := by
    simpa using hint (fun x ↦ u (x + w) - u x) (by fun_prop) 0
  have hB : Integrable (fun x ↦ η x * (u (x + -w) - u x)) μ := by
    simpa using hint (fun x ↦ u (x + -w) - u x) (by fun_prop) 0
  have hB' : Integrable (fun x ↦ η (x + w) * (u x - u (x + w))) μ :=
    hint (fun x ↦ u x - u (x + w)) (by fun_prop) w
  have hpoint (x : E) :
      η x * (u (x + w) - u x) + η x * (u (x + -w) - u x) ≤ 0 := by
    by_cases hx : η x = 0
    · simp [hx]
    · obtain ⟨h1, h2⟩ := hw x (subset_tsupport η hx)
      have hm := hu.2 h1 h2
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hmid : (1 / 2 : ℝ) • (x + w) + (1 / 2 : ℝ) • (x - w) = x := by module
      rw [hmid] at hm
      simp only [smul_eq_mul, sub_eq_add_neg] at hm
      have hle : (u (x + w) - u x) + (u (x + -w) - u x) ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hη x) hle]
  have hsum : (∫ x, η x * (u (x + w) - u x) ∂μ) +
      (∫ x, η x * (u (x + -w) - u x) ∂μ) ≤ 0 := by
    rw [← integral_add hA hB]
    exact integral_nonpos hpoint
  have htrans : (∫ x, η (x + w) * (u x - u (x + w)) ∂μ) =
      ∫ x, η x * (u (x + -w) - u x) ∂μ := by
    rw [← integral_add_right_eq_self (fun x ↦ η x * (u (x + -w) - u x)) w]
    simp
  have hdiff : (∫ x, (η (x + w) - η x) * (u (x + w) - u x) ∂μ) =
      -((∫ x, η x * (u (x + w) - u x) ∂μ) +
        ∫ x, η (x + w) * (u x - u (x + w)) ∂μ) := by
    rw [← integral_add hA hB', ← integral_neg]
    congr 1
    funext x
    ring
  rw [hdiff, htrans]
  linarith

/-- Products of forward difference quotients converge under the integral to the integral of the
product of the directional derivatives. -/
private theorem tendsto_integral_differenceQuotient_mul (huL : LipschitzWith C u)
    (hηL : LipschitzWith D η) (hηc : HasCompactSupport η) (v : E) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (η (x + t • v) - η x)) *
        (t⁻¹ * (u (x + t • v) - u x)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ η x v * fderiv ℝ u x v ∂μ)) := by
  let K := cthickening ‖v‖ (tsupport η)
  have hK : IsCompact K := IsCompact.cthickening hηc
  apply tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ ↦ (D * ‖v‖) * (C * ‖v‖))
  · refine Eventually.of_forall fun t ↦ ?_
    have hη := hηL.continuous
    have hu := huL.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul (LipschitzWith.norm_inv_mul_sub_add_smul_le hηL ht.1 x v)
        (LipschitzWith.norm_inv_mul_sub_add_smul_le huL ht.1 x v) (norm_nonneg _)
        (by positivity)
    · rw [sub_add_smul_eq_zero_of_notMem_cthickening ht hx, mul_zero, zero_mul, norm_zero,
        indicator_of_notMem hx]
  · rw [integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK continuousOn_const
  · filter_upwards [hηL.ae_differentiableAt (μ := μ), huL.ae_differentiableAt (μ := μ)] with
      x hxη hxu
    exact (tendsto_inv_mul_sub_add_smul hxη v).mul (tendsto_inv_mul_sub_add_smul hxu v)

/-- **Concave functions have nonpositive weak second derivatives.** Let `u` be Lipschitz and
concave on an open set `Ω`, and let `η` be a nonnegative Lipschitz function with compact support
in `Ω`. Then for every direction `v`, the integral of the product of the derivatives of `η` and
`u` in the direction `v` is nonnegative. -/
theorem ConcaveOn.integral_fderiv_mul_fderiv_nonneg (hu : ConcaveOn ℝ Ω u) (hΩ : IsOpen Ω)
    (huL : LipschitzWith C u) (hηL : LipschitzWith D η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω) (hη : ∀ x, 0 ≤ η x) (v : E) :
    0 ≤ ∫ x, fderiv ℝ η x v * fderiv ℝ u x v ∂μ := by
  obtain ⟨δ, hδ, hδΩ⟩ := IsCompact.exists_cthickening_subset_open hηc hΩ hηΩ
  have hshift (x : E) (hx : x ∈ tsupport η) (w : E) (hw : ‖w‖ ≤ δ) : x + w ∈ Ω := by
    refine hδΩ (mem_cthickening_of_dist_le _ x δ _ hx ?_)
    simpa [dist_eq_norm] using hw
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ < δ := by
    have hc : Continuous (fun t : ℝ ↦ t * ‖v‖) := by fun_prop
    have : ∀ᶠ t : ℝ in 𝓝 0, t * ‖v‖ < δ :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    exact nhdsWithin_le_nhds this
  refine ge_of_tendsto (tendsto_integral_differenceQuotient_mul huL hηL hηc v) ?_
  filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htδ
  have hnorm : ‖t • v‖ ≤ δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact htδ.le
  have hfin := hu.integral_sub_mul_sub_nonneg (μ := μ) huL.continuous hηL.continuous hηc hη
    (w := t • v) fun x hx ↦ ⟨hshift x hx _ hnorm, by
      simpa [sub_eq_add_neg] using hshift x hx (-(t • v)) (by simpa using hnorm)⟩
  have heq : (fun x ↦ (t⁻¹ * (η (x + t • v) - η x)) * (t⁻¹ * (u (x + t • v) - u x))) =
      fun x ↦ (t⁻¹ * t⁻¹) * ((η (x + t • v) - η x) * (u (x + t • v) - u x)) := by
    funext x
    ring
  rw [heq, integral_const_mul]
  exact mul_nonneg (mul_self_nonneg _) hfin

end Measure
