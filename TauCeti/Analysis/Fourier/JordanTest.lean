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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Topology.Algebra.Order.Group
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
difference between the Dirichlet integral over a short window `(0, η]` and `Si(T η) g(0⁺)` by a
multiple of the variation of `g` there, uniformly in `T`, since the sine integral is bounded. As
`T → ∞`, `Si(T η) → π / 2`.

## Main results

* `BoundedVariationOn.norm_integral_sin_mul_div_smul_sub_le`: the Dirichlet integral over `(0, η]`
  differs from `Si(T η)` times the right limit at `0` by at most `4 Si(π)` times the variation.
* `BoundedVariationOn.tendsto_integral_sin_mul_div_smul`: Jordan's theorem for the Dirichlet
  integral.
* `MeasureTheory.Integrable.tendsto_integral_sinc_kernel_smul_of_boundedVariationOn`: Jordan's
  theorem for the integral of an integrable function against the sinc kernel.
* `MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_sin_mul_sub_div_smul`: the Dirichlet
  kernel limit on the positive half-line at an interior point.
* `MeasureTheory.Integrable.tendsto_integral_sin_mul_sub_div_smul_of_boundedVariationOn`:
  the Dirichlet kernel limit on `ℝ` for `sin (T (t - x)) / (t - x)`.
* `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier_of_boundedVariationOn`:
  pointwise Fourier inversion at a point of bounded variation.

## References

* E. C. Titchmarsh, *Introduction to the Theory of Fourier Integrals*, Chapter I (Fourier's
  integral formula under Jordan's condition).
* A. Zygmund, *Trigonometric Series*, Vol. I, Chapter II (the Dirichlet–Jordan test).
* The reduction to the sinc kernel,
  `MeasureTheory.Integrable.intervalIntegral_fourierInv_fourier_eq_integral_sinc`, and the
  treatment of its tail follow `TauCeti.Analysis.Fourier.Inversion`, which adapts the work of Robby
  Sneiderman in
  [PNT Laplace inversion](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/5754873e8dae73f3b50f8f2b7a4f0b15d4df58aa/PrimeNumberTheoremAnd/LaplaceInversion.lean).
-/

public section

open MeasureTheory Set Filter Real
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E]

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
  have hgvar : eVariationOn g (Icc 0 η) = eVariationOn f (Ioc 0 η) :=
    (eVariationOn.comp_eq_of_edist_eq (g := fun x ↦ x - l) fun _ _ _ _ ↦
      edist_sub_right _ _ _).trans (eVariationOn.update_Icc_eq_Ioc hη hl)
  have hg : BoundedVariationOn g (Icc 0 η) := by rwa [BoundedVariationOn, hgvar]
  have hgη : ‖g η‖ ≤ (eVariationOn f (Ioc 0 η)).toReal := by
    simpa [g, dist_eq_norm, hgvar] using hg.dist_le (right_mem_Icc.2 hη.le) (left_mem_Icc.2 hη.le)
  have heq : (∫ v in 0..η, (sin (T * v) / v) • f v) - sineIntegral (T * η) • l =
      ∫ v in 0..η, (sin (T * v) / v) • g v := by
    rw [show sineIntegral (T * η) • l = ∫ v in 0..η, (sin (T * v) / v) • l by
      rw [intervalIntegral.integral_smul_const, integral_sin_mul_div_eq_sub]; simp,
      ← intervalIntegral.integral_sub _ ((intervalIntegrable_const (c := l)).sin_mul_div_smul T)]
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv _
      simp [g, Function.update_of_ne (show v ≠ 0 from hv), smul_sub]
    · refine ((BoundedVariationOn.intervalIntegrable hg
        (by rw [uIcc_of_le hη.le])).sin_mul_div_smul T).add
          ((intervalIntegrable_const (c := l)).sin_mul_div_smul T) |>.congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
      simp [g, Function.update_of_ne (show v ≠ 0 from hv), ← smul_add]
  rw [heq]
  refine (hg.norm_intervalIntegral_smul_le hη.le (intervalIntegrable_sin_mul_div T 0 η)
    fun x _ ↦ abs_integral_sin_mul_div_le T 0 x).trans ?_
  rw [hgvar]
  have := sineIntegral_pi_nonneg
  nlinarith [ENNReal.toReal_nonneg (a := eVariationOn f (Ioc 0 η))]

/-- **Jordan's theorem for the Dirichlet integral.** If `f` has bounded variation on `(0, δ]` and
tends to `l` at `0` from the right, then `∫_0^δ (sin (T v) / v) f(v) dv → (π / 2) l` as
`T → ∞`. The value `f 0` does not matter. -/
theorem tendsto_integral_sin_mul_div_smul [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ)
    (hf : BoundedVariationOn f (Ioc 0 δ)) {l : E} (hl : Tendsto f (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun T ↦ ∫ v in 0..δ, (sin (T * v) / v) • f v) atTop (𝓝 ((π / 2) • l)) := by
  have hS : sineIntegral π ≠ 0 := by linarith [pi_div_two_lt_sineIntegral_pi, pi_pos]
  have hC : 0 < 4 * sineIntegral π := by linarith [pi_div_two_lt_sineIntegral_pi, pi_pos]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- On a short window `(0, η]` the integral is close to `Si(T η) l`, and `Si(T η) → π / 2`.
  obtain ⟨η, ⟨hη0, hηδ⟩, hvar⟩ := hf.exists_eVariationOn_Ioc_lt hδ
    (ENNReal.ofReal_pos.2 (show 0 < ε / (2 * (4 * sineIntegral π)) by positivity))
  replace hvar := ENNReal.toReal_lt_of_lt_ofReal hvar
  have hfη : BoundedVariationOn f (Ioc 0 η) := hf.mono (Ioc_subset_Ioc_right hηδ)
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
    rw [uIcc_of_le hηδ]; exact Icc_subset_Ioc hη0 le_rfl)
  -- Near `0`, `f` agrees a.e. with `Function.update f 0 l`, of bounded variation on `[0, η]`.
  have hfi₀ : IntervalIntegrable f volume 0 η := by
    have hu : BoundedVariationOn (Function.update f 0 l) (Icc 0 η) := by
      rwa [BoundedVariationOn, eVariationOn.update_Icc_eq_Ioc hη0 hl]
    refine (BoundedVariationOn.intervalIntegrable hu (by rw [uIcc_of_le hη0.le])).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
    exact Function.update_of_ne hv _ _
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
    (hfi₀.sin_mul_div_smul T) (hfi.sin_mul_div_smul T), hright,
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
    Tendsto (fun u ↦ f (x + u)) (𝓝[>] 0) (𝓝 (Function.rightLim f x)) :=
  (hf.tendsto_rightLim_of_mem_nhdsGT (Icc_mem_nhdsGT_of_mem ⟨by linarith, by linarith⟩)).comp
    (TauCeti.tendsto_const_add_nhdsGT_zero x)

/-- A function of bounded variation on `[x - δ, x + δ]` tends to its left limit at `x`, read
through `u ↦ f (x - u)` as `u → 0⁺`. -/
private theorem BoundedVariationOn.tendsto_comp_sub_leftLim [CompleteSpace E] {f : ℝ → E}
    {x δ : ℝ} (hδ : 0 < δ) (hf : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun u ↦ f (x - u)) (𝓝[>] 0) (𝓝 (Function.leftLim f x)) :=
  (hf.tendsto_leftLim_of_mem_nhdsLT (Icc_mem_nhdsLT_of_mem ⟨by linarith, by linarith⟩)).comp
    (by rw [Tendsto, map_subLeft_nhdsGT, sub_zero] : Tendsto (x - ·) (𝓝[>] 0) (𝓝[<] x))

/-- **Jordan's theorem for the sinc kernel.** If `f : ℝ → E` is integrable and of bounded variation
on `[x - δ, x + δ]` for some `δ > 0`, then `∫ 2T sinc (2πTu) f(x - u) du` converges to the mean
`(f(x⁻) + f(x⁺)) / 2` of the one-sided limits of `f` at `x` as `T → ∞`. Continuity at `x` is not
assumed. -/
theorem MeasureTheory.Integrable.tendsto_integral_sinc_kernel_smul_of_boundedVariationOn
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun T ↦ ∫ u, (2 * T * sinc (2 * π * T * u)) • f (x - u)) atTop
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
  have hwin := ((((hadd.mono Ioc_subset_Icc_self).tendsto_integral_sin_mul_div_smul hδ
    (hbv.tendsto_comp_add_rightLim hδ)).comp h2π).add
    (((hsub.mono Ioc_subset_Icc_self).tendsto_integral_sin_mul_div_smul hδ
      (hbv.tendsto_comp_sub_leftLim hδ)).comp h2π)).const_smul π⁻¹
  have hlim : (2 : ℝ)⁻¹ • (Function.leftLim f x + Function.rightLim f x) =
      π⁻¹ • ((π / 2) • Function.rightLim f x + (π / 2) • Function.leftLim f x) + 0 := by
    rw [add_zero, ← smul_add, smul_smul, add_comm (Function.leftLim f x)]
    congr 1
    field_simp
  rw [hlim]
  refine (hwin.add
    (hf.tendsto_setIntegral_compl_sinc_kernel_smul_comp_sub_left x hδ)).congr fun T ↦ ?_
  rw [← integral_add_compl (s := Ioc (-δ) δ) measurableSet_Ioc
      (hf.sinc_kernel_smul_comp_sub_left x T),
    ← intervalIntegral.integral_of_le (by linarith),
    hf.intervalIntegrable.intervalIntegral_sinc_kernel_smul_comp_sub_left,
    Function.comp_apply, Function.comp_apply, ← intervalIntegral.integral_add
      ((hf.comp_add_left x).intervalIntegrable.sin_mul_div_smul _)
      ((hf.comp_sub_left x).intervalIntegrable.sin_mul_div_smul _)]
  simp only [smul_add]

/-- **Jordan's theorem for the Dirichlet kernel.** If `f : ℝ → E` is integrable and of bounded
variation on `[x - δ, x + δ]` for some `δ > 0`, then `∫ (sin (T (t - x)) / (t - x)) f(t) dt`
converges to `(π / 2) (f(x⁻) + f(x⁺))` as `T → ∞`. Continuity at `x` is not assumed. -/
theorem MeasureTheory.Integrable.tendsto_integral_sin_mul_sub_div_smul_of_boundedVariationOn
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) :
    Tendsto (fun T ↦ ∫ t, (sin (T * (t - x)) / (t - x)) • f t) atTop
      (𝓝 ((π / 2) • (Function.leftLim f x + Function.rightLim f x))) := by
  have h := ((hf.tendsto_integral_sinc_kernel_smul_of_boundedVariationOn hδ hbv).comp
    (tendsto_id.atTop_div_const two_pi_pos)).const_smul π
  rw [smul_smul, ← div_eq_mul_inv] at h
  refine h.congr fun T ↦ ?_
  rw [← integral_sub_left_eq_self _ volume x, Function.comp_apply,
    ← MeasureTheory.integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
  have hT : 2 * π * (id T / (2 * π)) * u = T * u := by
    rw [id_eq]
    field_simp
  rw [Real.two_mul_mul_sinc_two_pi_mul hu, hT, smul_smul, sub_sub_cancel_left, mul_neg, sin_neg,
    neg_div_neg_eq]
  congr 1
  field_simp

/-- Jordan's theorem on the positive half-line at an interior point with prescribed
one-sided limits. -/
theorem MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_sin_mul_sub_div_smul
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : IntegrableOn g (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hbv : ∃ δ > 0, BoundedVariationOn g (Icc (r₀ - δ) (r₀ + δ))) {gm gp : E}
    (hm : Tendsto g (𝓝[<] r₀) (𝓝 gm)) (hp : Tendsto g (𝓝[>] r₀) (𝓝 gp)) :
    Tendsto (fun K : ℝ ↦ ∫ r in Ioi (0 : ℝ), (sin (K * (r - r₀)) / (r - r₀)) • g r) atTop
      (𝓝 ((π / 2) • (gm + gp))) := by
  obtain ⟨δ, hδ, hbv⟩ := hbv
  -- A window around `r₀` inside `(0, ∞)`.
  obtain ⟨η, hη, hηδ, hηr⟩ : ∃ η > 0, η ≤ δ ∧ η < r₀ :=
    ⟨min δ (r₀ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have heq : EqOn ((Ioi 0).indicator g) g (Ioi 0) := eqOn_indicator
  have hev : (Ioi 0).indicator g =ᶠ[𝓝 r₀] g := heq.eventuallyEq_of_mem (Ioi_mem_nhds hr₀)
  have hbv' : BoundedVariationOn ((Ioi 0).indicator g) (Icc (r₀ - η) (r₀ + η)) := by
    rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (heq.mono fun r hr ↦ by
      rw [mem_Ioi]; linarith [hr.1])]
    exact hbv.mono (Icc_subset_Icc (by linarith) (by linarith))
  have h := (hg.integrable_indicator measurableSet_Ioi
    ).tendsto_integral_sin_mul_sub_div_smul_of_boundedVariationOn hη hbv'
  rw [leftLim_eq_of_tendsto (hm.congr' (hev.symm.filter_mono nhdsWithin_le_nhds)),
    rightLim_eq_of_tendsto (hp.congr' (hev.symm.filter_mono nhdsWithin_le_nhds))] at h
  refine h.congr fun K ↦ ?_
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [indicator_apply]
  split_ifs <;> simp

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
  refine (hf.tendsto_integral_sinc_kernel_smul_of_boundedVariationOn hδ hbv).congr fun T ↦ ?_
  rw [hf.intervalIntegral_fourierInv_fourier_eq_integral_sinc]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [← Complex.coe_smul]
  norm_cast
