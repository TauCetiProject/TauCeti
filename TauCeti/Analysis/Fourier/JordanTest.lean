/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.BoundedVariation
import TauCeti.Analysis.BoundedVariation.OneDimensional.IntegrationByParts
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.OneSidedLimits

/-!
# Jordan's test

An integrable function `f : ℝ → E` of bounded variation near a point `x` is recovered at `x`, in
the principal-value sense, as the mean `(f(x⁻) + f(x⁺)) / 2` of its one-sided limits: the
symmetric truncations `∫_{-T}^T 𝐞(t x) 𝓕 f(t) dt` converge to it as `T → ∞`. Continuity at `x` and
integrability of `𝓕 f` are not assumed.

The truncations are integrals of `f` against the sinc kernel. Away from `x` the Riemann–Lebesgue
lemma removes the kernel's tail. Near `x` the kernel folds onto `[0, δ]` as the Dirichlet integral
`∫_0^δ (sin (T v) / v) g(v) dv` of `g(v) = f(x + v) + f(x - v)`, which tends to `(π / 2) g(0⁺)`.
That limit is Jordan's theorem: integration by parts against the variation of `g` bounds the
Dirichlet integral over a short window by a multiple of the variation there, uniformly in `T`,
since the sine integral is bounded.

## Main results

* `BoundedVariationOn.norm_integral_sin_mul_div_smul_sub_le`: the Dirichlet integral over `(0, η]`
  differs from `Si(T η)` times the right limit at `0` by at most `4 Si(π)` times the variation.
* `BoundedVariationOn.tendsto_integral_sin_mul_div_smul`: Jordan's theorem for the Dirichlet
  integral.
* `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn`:
  pointwise Fourier inversion at a point of bounded variation.

## References

* E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, Chapter I (Fourier's
  integral formula under Jordan's condition).
* A. Zygmund, *Trigonometric Series*, Vol. I, Chapter II (the Dirichlet–Jordan test).
-/

public section

open MeasureTheory Set Filter Real
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Away from `0`, the Dirichlet kernel `sin (T v) / v` agrees with the continuous function
`T sinc (T v)`. -/
private theorem sin_mul_div_eq_mul_sinc (T : ℝ) {v : ℝ} (hv : v ≠ 0) :
    sin (T * v) / v = T * sinc (T * v) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  rw [sinc_of_ne_zero (mul_ne_zero hT hv)]
  field_simp

private theorem intervalIntegrable_sin_mul_div_smul [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ}
    (T : ℝ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun v ↦ (sin (T * v) / v) • g v) volume a b := by
  refine (hg.continuousOn_smul (f := fun v ↦ T * sinc (T * v))
    (by fun_prop : Continuous fun v ↦ T * sinc (T * v)).continuousOn).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
    with v hv
  rw [sin_mul_div_eq_mul_sinc T hv]

/-- Replacing the value at `0` by the right limit `l` and subtracting `l` gives a function vanishing
at `0` whose variation on `[0, η]` is that of `f` on `(0, η]`. -/
private theorem eVariationOn_update_sub {g : ℝ → E} {η : ℝ} (hη : 0 < η) {l : E}
    (hl : Tendsto g (𝓝[>] 0) (𝓝 l)) :
    eVariationOn (fun v ↦ Function.update g 0 l v - l) (Icc 0 η) = eVariationOn g (Ioc 0 η) := by
  set u : ℝ → E := fun v ↦ Function.update g 0 l v - l
  have hIoc : Icc 0 η ∩ Ioi 0 = Ioc 0 η := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  have hu (v : ℝ) (hv : 0 < v) : u v = g v - l := by simp [u, Function.update_of_ne hv.ne']
  have hlim : Tendsto u (𝓝[Icc 0 η ∩ Ioi 0] 0) (𝓝 0) := by
    rw [hIoc, nhdsWithin_Ioc_eq_nhdsGT hη]
    refine (sub_self l ▸ hl.sub_const l).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv using (hu v hv).symm
  have hsplit := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist
    (by rw [hIoc, nhdsWithin_Ioc_eq_nhdsGT hη]; infer_instance) (left_mem_Icc.2 hη.le) hlim
  rw [show Icc 0 η ∩ Ici 0 = Icc 0 η by ext; simp +contextual, hIoc] at hsplit
  rw [hsplit, show u 0 = 0 by simp [u], edist_self, add_zero,
    eVariationOn.eq_of_eqOn (f' := fun v ↦ g v - l) (fun v (hv : v ∈ Ioc 0 η) ↦ hu v hv.1)]
  exact eVariationOn.comp_eq_of_edist_eq (g := fun x ↦ x - l) (fun _ _ _ _ ↦ edist_sub_right _ _ _)

namespace BoundedVariationOn

variable [NormedSpace ℝ E] {f : ℝ → E}

/-- **The Dirichlet integral near a one-sided limit.** Let `f` have bounded variation on `(0, η]`
and tend to `l` at `0` from the right. Then for every frequency `T`,
`‖∫_0^η (sin (T v) / v) f(v) dv - Si(T η) l‖ ≤ 4 Si(π) V`, where `V` is the variation of `f` on
`(0, η]`. The value `f 0` does not matter, and the bound is uniform in `T`. -/
theorem norm_integral_sin_mul_div_smul_sub_le [CompleteSpace E] {η : ℝ} (hη : 0 < η)
    (hf : BoundedVariationOn f (Ioc 0 η)) {l : E} (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) (T : ℝ) :
    ‖(∫ v in 0..η, (sin (T * v) / v) • f v) - sineIntegral (T * η) • l‖ ≤
      4 * sineIntegral π * (eVariationOn f (Ioc 0 η)).toReal := by
  -- Compare `f` with `l` through `g`, which vanishes at `0` and varies as `f` does on `(0, η]`.
  set g : ℝ → E := fun v ↦ Function.update f 0 l v - l
  have hgvar : eVariationOn g (Icc 0 η) = eVariationOn f (Ioc 0 η) := eVariationOn_update_sub hη hl
  have hg : BoundedVariationOn g (Icc 0 η) := by rwa [BoundedVariationOn, hgvar]
  have hgη : ‖g η‖ ≤ (eVariationOn f (Ioc 0 η)).toReal := by
    simpa [g, dist_eq_norm, hgvar] using hg.dist_le (right_mem_Icc.2 hη.le) (left_mem_Icc.2 hη.le)
  have hk : IntervalIntegrable (fun v ↦ sin (T * v) / v) volume 0 η := by
    simpa using intervalIntegrable_sin_mul_div_smul (g := fun _ ↦ (1 : ℝ)) (a := 0) (b := η) T
      intervalIntegrable_const
  have heq : (∫ v in 0..η, (sin (T * v) / v) • f v) - sineIntegral (T * η) • l =
      ∫ v in 0..η, (sin (T * v) / v) • g v := by
    rw [show sineIntegral (T * η) • l = ∫ v in 0..η, (sin (T * v) / v) • l by
      rw [intervalIntegral.integral_smul_const, integral_sin_mul_div_eq_sub]; simp,
      ← intervalIntegral.integral_sub _ (intervalIntegrable_sin_mul_div_smul (g := fun _ ↦ l) T
        intervalIntegrable_const)]
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv _
      simp [g, Function.update_of_ne (show v ≠ 0 from hv), smul_sub]
    · refine (intervalIntegrable_sin_mul_div_smul T (BoundedVariationOn.intervalIntegrable hg
        (by rw [uIcc_of_le hη.le]))).add (intervalIntegrable_sin_mul_div_smul (g := fun _ ↦ l) T
          intervalIntegrable_const) |>.congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
      simp [g, Function.update_of_ne (show v ≠ 0 from hv), ← smul_add]
  rw [heq]
  refine (hg.norm_intervalIntegral_smul_le hη.le hk
    fun x _ ↦ abs_integral_sin_mul_div_le T 0 x).trans ?_
  rw [hgvar]
  have := sineIntegral_pi_nonneg
  nlinarith [ENNReal.toReal_nonneg (a := eVariationOn f (Ioc 0 η))]

omit [NormedSpace ℝ E] in
/-- For a function of bounded variation on `[0, δ]`, arbitrarily short windows `(0, η]` carry
arbitrarily small variation. -/
private theorem exists_eVariationOn_Ioc_lt {δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc 0 δ)) {r : ℝ} (hr : 0 < r) :
    ∃ η ∈ Ioc 0 δ, (eVariationOn f (Ioc 0 η)).toReal < r := by
  have h := (hf.tendsto_eVariationOn_Ioc_zero 0).mono_left
    (nhdsWithin_mono _ (Ioc_subset_Icc_self : Ioc (0 : ℝ) δ ⊆ Icc 0 δ))
  rw [nhdsWithin_Ioc_eq_nhdsGT hδ] at h
  obtain ⟨η, hη, hlt⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ).and
    (h.eventually_lt_const (ENNReal.ofReal_pos.2 hr))).exists
  refine ⟨η, hη, ENNReal.toReal_lt_of_lt_ofReal ?_⟩
  rwa [show Icc 0 δ ∩ Ioc 0 η = Ioc 0 η by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.le, h.2.trans hη.2⟩, h⟩⟩] at hlt

/-- **Jordan's theorem for the Dirichlet integral.** If `f` has bounded variation on `[0, δ]` and
tends to `l` at `0` from the right, then `∫_0^δ (sin (T v) / v) f(v) dv → (π / 2) l` as
`T → ∞`. The value `f 0` does not matter. -/
theorem tendsto_integral_sin_mul_div_smul [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Icc 0 δ)) {l : E} (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun T ↦ ∫ v in 0..δ, (sin (T * v) / v) • f v) atTop (𝓝 ((π / 2) • l)) := by
  have hS : sineIntegral π ≠ 0 := by linarith [pi_div_two_lt_sineIntegral_pi, pi_pos]
  have hC : 0 < 4 * sineIntegral π := by linarith [pi_div_two_lt_sineIntegral_pi, pi_pos]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- On a short window `(0, η]` the integral is close to `Si(T η) l`, and `Si(T η) → π / 2`.
  obtain ⟨η, ⟨hη0, hηδ⟩, hvar⟩ := exists_eVariationOn_Ioc_lt hδ hf
    (show 0 < ε / (2 * (4 * sineIntegral π)) by positivity)
  have hfη : BoundedVariationOn f (Ioc 0 η) :=
    hf.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hηδ))
  have hwin (T : ℝ) : ‖(∫ v in 0..η, (sin (T * v) / v) • f v) - sineIntegral (T * η) • l‖ <
      ε / 2 := by
    refine (norm_integral_sin_mul_div_smul_sub_le hη0 hfη hl T).trans_lt ?_
    calc 4 * sineIntegral π * (eVariationOn f (Ioc 0 η)).toReal
        < 4 * sineIntegral π * (ε / (2 * (4 * sineIntegral π))) := by gcongr
      _ = ε / 2 := by field_simp
  have hSi : Tendsto (fun T ↦ sineIntegral (T * η)) atTop (𝓝 (π / 2)) := by
    simpa [sign_of_pos hη0] using tendsto_sineIntegral_mul_atTop η
  -- Away from `0`, the Riemann–Lebesgue lemma applies to `f(v) / v`.
  have hfi : IntervalIntegrable f volume η δ := BoundedVariationOn.intervalIntegrable hf (by
    rw [uIcc_of_le hηδ]; exact Icc_subset_Icc hη0.le le_rfl)
  have hq : IntervalIntegrable (fun v ↦ v⁻¹ • f v) volume η δ :=
    hfi.continuousOn_smul (continuousOn_inv₀.mono fun v hv ↦ by
      rw [uIcc_of_le hηδ] at hv; exact (hη0.trans_le hv.1).ne')
  filter_upwards [Metric.tendsto_nhds.1 hq.tendsto_integral_sin_mul_smul_atTop (ε / 4)
    (by positivity), Metric.tendsto_nhds.1 hSi (ε / (4 * (‖l‖ + 1))) (by positivity)]
    with T hT₁ hT₂
  rw [dist_zero_right] at hT₁
  have hl' : ‖(sineIntegral (T * η) - π / 2) • l‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
    calc dist (sineIntegral (T * η)) (π / 2) * ‖l‖ ≤ ε / (4 * (‖l‖ + 1)) * (‖l‖ + 1) := by
          gcongr; linarith
      _ = ε / 4 := by field_simp
  have hright : ∫ v in η..δ, (sin (T * v) / v) • f v =
      ∫ v in η..δ, sin (T * v) • (v⁻¹ • f v) :=
    intervalIntegral.integral_congr fun v _ ↦ by simp only [div_eq_mul_inv, mul_smul]
  rw [dist_eq_norm, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_mul_div_smul T (BoundedVariationOn.intervalIntegrable hf
      (by rw [uIcc_of_le hη0.le]; exact Icc_subset_Icc_right hηδ)))
    (intervalIntegrable_sin_mul_div_smul T hfi), hright,
    show ∀ a b : E, a + b - (π / 2) • l =
      (a - sineIntegral (T * η) • l) + (sineIntegral (T * η) - π / 2) • l + b by
        intro a b; rw [sub_smul]; abel]
  calc _ ≤ _ := norm_add₃_le
    _ < ε / 2 + ε / 4 + ε / 4 := add_lt_add (add_lt_add_of_lt_of_le (hwin T) hl') hT₁
    _ = ε := by ring

end BoundedVariationOn

/-! ### Fourier inversion at a point of bounded variation -/

/-- A function of bounded variation on `[x - δ, x + δ]` tends to its right limit at `x`, read
through `u ↦ f (x + u)` as `u → 0⁺`. -/
private theorem BoundedVariationOn.tendsto_comp_add_rightLim [CompleteSpace E] {f : ℝ → E}
    {x δ : ℝ} (hδ : 0 < δ) (hf : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun u ↦ f (x + u)) (𝓝[>] 0) (𝓝 (Function.rightLim f x)) := by
  refine (hf.tendsto_rightLim_of_mem_nhdsGT (mem_of_superset (Ioo_mem_nhdsGT
    (lt_add_of_pos_right x hδ)) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left
      (by linarith))))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h := (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝[>] (0 : ℝ)) |>.mono_right
      nhdsWithin_le_nhds)
    rwa [add_zero] at h
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact lt_add_of_pos_right x hu

/-- A function of bounded variation on `[x - δ, x + δ]` tends to its left limit at `x`, read
through `u ↦ f (x - u)` as `u → 0⁺`. -/
private theorem BoundedVariationOn.tendsto_comp_sub_leftLim [CompleteSpace E] {f : ℝ → E}
    {x δ : ℝ} (hδ : 0 < δ) (hf : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun u ↦ f (x - u)) (𝓝[>] 0) (𝓝 (Function.leftLim f x)) := by
  refine (hf.tendsto_leftLim_of_mem_nhdsLT (mem_of_superset (Ioo_mem_nhdsLT
    (sub_lt_self x hδ)) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right
      (by linarith))))).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h := (tendsto_const_nhds (x := x)).sub (tendsto_id (x := 𝓝[>] (0 : ℝ)) |>.mono_right
      nhdsWithin_le_nhds)
    rwa [sub_zero] at h
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact sub_lt_self x hu

section Kernel

variable [NormedSpace ℝ E]

/-- The sinc kernel is bounded, so it pairs with integrable functions. -/
private theorem integrable_sinc_kernel_smul {f : ℝ → E} (hf : Integrable f) (x T : ℝ) :
    Integrable fun u ↦ (2 * T * sinc (2 * π * T * u)) • f (x - u) := by
  refine (hf.comp_sub_left x).bdd_smul (2 * |T|) (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)

/-- On a symmetric window the sinc kernel folds onto `[0, δ]`, where it is `sin (2πTu) / (πu)`. -/
private theorem intervalIntegral_sinc_kernel_smul {f : ℝ → E} (hf : Integrable f) (x T δ : ℝ) :
    ∫ u in -δ..δ, (2 * T * sinc (2 * π * T * u)) • f (x - u) =
      π⁻¹ • ∫ u in 0..δ, (sin (2 * π * T * u) / u) • (f (x + u) + f (x - u)) := by
  have hi (a b : ℝ) {g : ℝ → E} (hg : Integrable g) :
      IntervalIntegrable (fun u ↦ (2 * T * sinc (2 * π * T * u)) • g u) volume a b :=
    (hg.intervalIntegrable).continuousOn_smul (by fun_prop : Continuous fun u : ℝ ↦
      2 * T * sinc (2 * π * T * u)).continuousOn
  have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := δ)
    (fun u ↦ (2 * T * sinc (2 * π * T * u)) • f (x - u))
  simp only [neg_zero, mul_neg, sinc_neg, sub_neg_eq_add] at hneg
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-δ) 0 (hf.comp_sub_left x))
    (hi 0 δ (hf.comp_sub_left x)), ← hneg, ← intervalIntegral.integral_add
      (hi 0 δ (hf.comp_add_left x)) (hi 0 δ (hf.comp_sub_left x)),
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu _
  rw [sin_mul_div_eq_mul_sinc _ hu, ← smul_add, smul_smul]
  congr 1
  field_simp

/-- Off a window around `0`, the sinc-kernel integral tends to `0`, by the Riemann–Lebesgue
lemma applied to `f (x - u) / (π u)`. -/
private theorem tendsto_setIntegral_compl_sinc_kernel_smul {f : ℝ → E} (hf : Integrable f)
    (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T ↦ ∫ u in (Ioc (-δ) δ)ᶜ, (2 * T * sinc (2 * π * T * u)) • f (x - u))
      atTop (𝓝 0) := by
  set q : ℝ → E := fun u ↦ (Ioc (-δ) δ)ᶜ.indicator (fun u ↦ (π * u)⁻¹) u • f (x - u)
  have hq : Integrable q := by
    refine (hf.comp_sub_left x).bdd_smul (π * δ)⁻¹
      ((measurable_const.mul measurable_id).inv.indicator
        measurableSet_Ioc.compl).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Ioc (-δ) δ
    · simp only [hu, not_true_eq_false, not_false_eq_true, indicator_of_notMem, mem_compl_iff,
        norm_zero]
      positivity
    rw [indicator_of_mem (show u ∈ (Ioc (-δ) δ)ᶜ from hu), norm_inv, norm_mul,
      Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
    have hδu : δ ≤ |u| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with hu | hu
      · linarith [neg_le_abs u]
      · exact hu.le.trans (le_abs_self u)
    gcongr
  refine (hq.tendsto_integral_sin_smul_atTop).congr fun T ↦ ?_
  rw [← integral_indicator measurableSet_Ioc.compl]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ Ioc (-δ) δ
  · simp [q, hu]
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ ⟨by linarith, hδ.le⟩)
  simp only [q, indicator_of_mem (show u ∈ (Ioc (-δ) δ)ᶜ from hu), smul_smul]
  congr 1
  have h := sin_mul_div_eq_mul_sinc (2 * π * T) hu0
  calc sin (2 * π * T * u) * (π * u)⁻¹ = π⁻¹ * (sin (2 * π * T * u) / u) := by field_simp
    _ = _ := by rw [h]; field_simp

end Kernel

/-- **Fourier inversion at a point of bounded variation (Jordan's test).** If `f : ℝ → E` is
integrable and of bounded variation on `[x - δ, x + δ]` for some `δ > 0`, then the symmetric
partial inverse Fourier integrals `∫_{-T}^T 𝐞(t x) 𝓕 f(t) dt` converge to the mean
`(f(x⁻) + f(x⁺)) / 2` of the one-sided limits of `f` at `x`. Neither continuity at `x` nor
integrability of `𝓕 f` is assumed. -/
theorem MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun T ↦ ∫ t in -T..T, 𝐞 (t * x) • 𝓕 f t) atTop
      (𝓝 ((2 : ℝ)⁻¹ • (Function.leftLim f x + Function.rightLim f x))) := by
  have hadd : BoundedVariationOn (fun u ↦ f (x + u)) (Icc 0 δ) :=
    ne_top_of_le_ne_top hbv <| eVariationOn.comp_le_of_monotoneOn f _
      (fun _ _ _ _ h ↦ add_le_add_right h x) fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsub : BoundedVariationOn (fun u ↦ f (x - u)) (Icc 0 δ) :=
    ne_top_of_le_ne_top hbv <| eVariationOn.comp_le_of_antitoneOn f _
      (fun _ _ _ _ h ↦ sub_le_sub_left h x) fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h2π : Tendsto (fun T : ℝ ↦ 2 * π * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  -- The window `[-δ, δ]` gives the mean of the one-sided limits, the rest tends to `0`.
  have hwin := (((hadd.tendsto_integral_sin_mul_div_smul hδ
    (hbv.tendsto_comp_add_rightLim hδ)).comp h2π).add
    ((hsub.tendsto_integral_sin_mul_div_smul hδ (hbv.tendsto_comp_sub_leftLim hδ)).comp
      h2π)).const_smul π⁻¹
  have hlim : (2 : ℝ)⁻¹ • (Function.leftLim f x + Function.rightLim f x) =
      π⁻¹ • ((π / 2) • Function.rightLim f x + (π / 2) • Function.leftLim f x) + 0 := by
    rw [add_zero, ← smul_add, smul_smul, add_comm (Function.leftLim f x)]
    congr 1
    field_simp
  rw [hlim]
  refine (hwin.add (tendsto_setIntegral_compl_sinc_kernel_smul hf x hδ)).congr fun T ↦ ?_
  have hreal (u : ℝ) : (2 * T * sinc (2 * π * T * u) : ℂ) • f (x - u) =
      (2 * T * sinc (2 * π * T * u)) • f (x - u) := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [hf.intervalIntegral_fourierInv_fourier_eq_integral_sinc]
  simp_rw [hreal]
  rw [← integral_add_compl (s := Ioc (-δ) δ) measurableSet_Ioc
      (integrable_sinc_kernel_smul hf x T),
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral_sinc_kernel_smul hf,
    Function.comp_apply, Function.comp_apply, ← intervalIntegral.integral_add
      (intervalIntegrable_sin_mul_div_smul _ (hf.comp_add_left x).intervalIntegrable)
      (intervalIntegrable_sin_mul_div_smul _ (hf.comp_sub_left x).intervalIntegrable)]
  simp only [smul_add]
