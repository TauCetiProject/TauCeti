/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LevyConcentration
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Fejer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Esseen's concentration inequality

For a finite measure `μ` on `ℝ`, every closed ball of radius `ε > 0` has mass at most
`(24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`
(`MeasureTheory.measureReal_closedBall_le_integral_norm_charFun`). The bound is uniform in the
centre, so it bounds the Lévy concentration function `sup_v μ (closedBall v ε)`. The bound is
`2 * (24 / 23) ^ 2` times the average of `‖charFun μ t‖` over `[-ε⁻¹, ε⁻¹]`, so it is small when
that average modulus is small; then every interval of length `2 ε` has small mass. This is the
analytic input of small-ball estimates for sums of independent random variables, whose
characteristic function is a product.

For a real probability measure `ν` and every radius `δ : ℝ`, using the frequency window
`[-π / δ, π / δ]` and Jordan's inequality `2 / π ≤ sinc` on `[-π / 2, π / 2]` bounds the Lévy
concentration function `ν.concentration δ` by
`(π * δ / 4) * ∫ t in (-π / δ)..(π / δ), ‖charFun (ν : Measure ℝ) t‖`
(`MeasureTheory.ProbabilityMeasure.concentration_le_integral_norm_charFun`).

Applied to the ball of radius `(y - x) / 2 + ε` about the midpoint of `[x, y]`, for `x ≤ y`, it
bounds the mass of `[x, y]` by `(24 / 23) ^ 2 * ((y - x) / 2 + ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`
(`MeasureTheory.Measure.measureReal_Icc_le_integral_norm_charFun`). For finite measures
`ρ i` and real scales `a i`, if the characteristic functions of `ρ i`, cut off to
`(-T a i, T a i]` for one `T > 0`, converge in `L¹` to an integrable function, then there is a
constant `C` such that eventually `a i * ρ i [c, c + H / a i] ≤ C` for every `c`
(`Filter.Tendsto.exists_eventually_mul_measureReal_Icc_le`).

The proof smooths `μ` with the Fejér kernel `T / 2 * sinc (T * (x - v) / 2) ^ 2`. Its integral
against `μ` is the oriented interval integral from `0` to `T`, weighted by `1 - t / T`, of the
real part of the characteristic function rotated by the phase `-t * v`
(`MeasureTheory.integral_mul_sinc_sq_eq_integral_re_charFun`).

## References

* C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966), 210–216.
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Advances in Mathematics 218 (2008), §4, where the inequality bounds the small-ball
  probability of a weighted sum through its arithmetic structure.
* Mathlib's `MeasureTheory.integral_charFun_Icc`, whose interchange of an interval integral with
  an integral against `μ` the Fubini step here adapts.
-/

public section

open Complex Filter Real Set Metric intervalIntegral
open scoped Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- For all real `v` and `T`, the integral of the Fejér kernel `T / 2 * sinc (T * (x - v) / 2) ^ 2`
against a finite measure `μ` on `ℝ` equals the oriented interval integral `∫ t in 0..T`, weighted
by `1 - t / T`, of the real part of the characteristic function of `μ` at `t` after rotation by
the phase `-t * v`. -/
theorem integral_mul_sinc_sq_eq_integral_re_charFun (v T : ℝ) :
    ∫ x, T / 2 * sinc (T * (x - v) / 2) ^ 2 ∂μ =
      ∫ t in 0..T, (1 - t / T) * (cexp (↑(-(t * v)) * I) * charFun μ t).re := by
  -- Fubini's theorem, swapping the interval integral with the integral against `μ` through
  -- `intervalIntegral_integral_swap`, as in the proof of Mathlib's
  -- `MeasureTheory.integral_charFun_Icc`.
  have hint : Integrable (Function.uncurry fun t x : ℝ ↦ (1 - t / T) * Real.cos (t * (x - v)))
      ((volume.restrict (uIoc 0 T)).prod μ) := by
    have hw : Integrable (fun t : ℝ ↦ |1 - t / T|) (volume.restrict (uIoc 0 T)) :=
      intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) 0 T)
    refine (hw.mul_prod (integrable_const (1 : ℝ))).mono' (by fun_prop)
      (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, mul_one, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  calc ∫ x, T / 2 * sinc (T * (x - v) / 2) ^ 2 ∂μ
      = ∫ x, (∫ t in 0..T, (1 - t / T) * Real.cos (t * (x - v))) ∂μ := by
        simp only [TauCeti.integral_one_sub_div_mul_cos_mul]
    _ = ∫ t in 0..T, ∫ x, (1 - t / T) * Real.cos (t * (x - v)) ∂μ :=
        (intervalIntegral_integral_swap hint).symm
    _ = ∫ t in 0..T, (1 - t / T) * (cexp (↑(-(t * v)) * I) * charFun μ t).re := by
        simp only [integral_const_mul, TauCeti.integral_cos_mul_sub_eq_re_exp_mul_charFun]

omit [IsFiniteMeasure μ] in
/-- For `T > 0`, the integral over `[0, T]`, weighted by `1 - t / T`, of the real part of the
characteristic function of `μ` at `t` after rotation by the phase `-t * v` is at most the
unweighted integral of `‖charFun μ t‖` over `[0, T]`. -/
private theorem integral_one_sub_div_mul_re_le {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ∫ t in 0..T, (1 - t / T) * (cexp (↑(-(t * v)) * I) * charFun μ t).re ≤
      ∫ t in 0..T, ‖charFun μ t‖ := by
  refine integral_mono_on hT.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  obtain ⟨ht₀, htT⟩ := Set.mem_Icc.mp ht
  have h₁ : 0 ≤ 1 - t / T := by
    rw [sub_nonneg, div_le_one hT]
    exact htT
  have h₂ : 1 - t / T ≤ 1 := by
    rw [sub_le_self_iff]
    exact div_nonneg ht₀ hT.le
  calc (1 - t / T) * (cexp (↑(-(t * v)) * I) * charFun μ t).re ≤
        (1 - t / T) * ‖charFun μ t‖ :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq
          (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])) h₁
    _ ≤ ‖charFun μ t‖ := mul_le_of_le_one_left (norm_nonneg _) h₂

/-- For `T ≠ 0`, `b > 0`, and a set `S` on which `b ≤ sinc (T * (x - v) / 2)`,
`μ.real S ≤ (T * b ^ 2)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖`. -/
private theorem measureReal_le_integral_norm_charFun_of_le_sinc {v T b : ℝ} (hT : T ≠ 0)
    (hb : 0 < b) {S : Set ℝ} (h : ∀ x ∈ S, b ≤ sinc (T * (x - v) / 2)) :
    μ.real S ≤ (T * b ^ 2)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ := by
  wlog hT₀ : 0 < T generalizing T
  · have hT' : 0 < -T := neg_pos.2 (hT.lt_or_gt.resolve_right hT₀)
    have h' : ∀ x ∈ S, b ≤ sinc (-T * (x - v) / 2) := fun x hx ↦ by
      simpa [neg_mul, neg_div, sinc_neg] using h x hx
    simpa [intervalIntegral.integral_symm T (-T), neg_mul, mul_neg] using this hT'.ne' h' hT'
  set E : Set ℝ := {x | b ≤ sinc (T * (x - v) / 2)}
  have hE : MeasurableSet E := (isClosed_le continuous_const (by fun_prop)).measurableSet
  set K : ℝ → ℝ := fun x ↦ T / 2 * sinc (T * (x - v) / 2) ^ 2
  have hK_int : Integrable K μ :=
    Integrable.of_bound (by fun_prop) (T / 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _)))
  have hsymm : ∫ t in -T..T, ‖charFun μ t‖ = 2 * ∫ t in 0..T, ‖charFun μ t‖ := by
    rw [intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun t ↦ by
      rw [charFun_neg, Complex.norm_conj]), smul_eq_mul]
  set c : ℝ := 2 / (T * b ^ 2) with hc
  have hc₀ : 0 ≤ c := by positivity
  calc μ.real S ≤ μ.real E := measureReal_mono h
    _ = c * ∫ x in E, T / 2 * b ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, hc]
        field_simp
    _ ≤ c * ∫ x in E, K x ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀
        exact setIntegral_mono_on integrableOn_const hK_int.integrableOn hE fun x hx ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hx 2) (by positivity)
    _ ≤ c * ∫ x, K x ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀
        exact setIntegral_le_integral hK_int (ae_of_all _ fun _ ↦ by positivity)
    _ ≤ c * ∫ t in 0..T, ‖charFun μ t‖ := by
        rw [integral_mul_sinc_sq_eq_integral_re_charFun v T]
        gcongr
        exact integral_one_sub_div_mul_re_le hT₀ v
    _ = (T * b ^ 2)⁻¹ * ∫ t in -T..T, ‖charFun μ t‖ := by
        rw [hsymm, hc]
        field_simp

/-- **Esseen's concentration inequality.** For a finite measure `μ` on `ℝ`, every closed ball of
radius `ε > 0` has mass at most `(24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`. -/
theorem measureReal_closedBall_le_integral_norm_charFun (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real (closedBall v ε) ≤ (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
  have hT₀ : 0 < ε⁻¹ := inv_pos.2 hε
  refine (measureReal_le_integral_norm_charFun_of_le_sinc (v := v) hT₀.ne' (b := 23 / 24)
    (by norm_num) fun x hx ↦ ?_).trans_eq (by field_simp)
  -- On the ball, `|ε⁻¹ * (x - v) / 2| ≤ 1 / 2`, where the kernel's `sinc` is near one.
  have hx' : |x - v| ≤ ε := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
  have hTx : |ε⁻¹ * (x - v) / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hT₀, abs_two, div_le_div_iff_of_pos_right two_pos]
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left hx' hT₀.le
  exact TauCeti.le_sinc_of_abs_le_half hTx

variable (μ) in
/-- **Esseen's concentration inequality for intervals.** For a finite measure `μ` on `ℝ`, `x ≤ y`
and `ε > 0`, the interval `[x, y]` has mass at most
`(24 / 23) ^ 2 * ((y - x) / 2 + ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`. -/
theorem Measure.measureReal_Icc_le_integral_norm_charFun {x y ε : ℝ} (hxy : x ≤ y) (hε : 0 < ε) :
    μ.real (Icc x y) ≤
      (24 / 23) ^ 2 * ((y - x) / 2 + ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
  -- `[x, y]` lies in the ball of radius `R = (y - x) / 2 + ε` about its midpoint, and `R⁻¹ ≤ ε⁻¹`.
  set R := (y - x) / 2 + ε
  have hεR : ε ≤ R := le_add_of_nonneg_left (by linarith)
  have hR : 0 < R := hε.trans_le hεR
  have hinv : R⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hεR
  calc μ.real (Icc x y) ≤ μ.real (closedBall ((x + y) / 2) R) := by
        rw [Real.Icc_eq_closedBall]
        exact measureReal_mono (closedBall_subset_closedBall (le_add_of_nonneg_right hε.le))
    _ ≤ (24 / 23) ^ 2 * R * ∫ t in -R⁻¹..R⁻¹, ‖charFun μ t‖ :=
        measureReal_closedBall_le_integral_norm_charFun _ hR
    _ ≤ (24 / 23) ^ 2 * R * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
        gcongr
        exact integral_mono_interval (neg_le_neg hinv) (neg_le_self (inv_pos.2 hR).le) hinv
          (ae_of_all _ fun _ ↦ norm_nonneg _) (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- **A uniform bound for the masses of short intervals.** Let `ρ i` be finite measures on `ℝ` and
`a i` real scales. If, for some `T > 0`, the characteristic functions of `ρ i`, cut off to
`(-T a i, T a i]`, converge in `L¹` to an integrable function, then there is `C ≥ 0` such that
eventually `a i * ρ i [c, c + H / a i] ≤ C` for every `c`. For `a i ≤ 0` the bound is trivial. -/
theorem _root_.Filter.Tendsto.exists_eventually_mul_measureReal_Icc_le {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (ρ i)] {a : ι → ℝ} {ψ : ℝ → ℂ} {T : ℝ}
    (hlim : Tendsto (fun i ↦
      ∫ t, ‖(Ioc (-(T * a i)) (T * a i)).indicator (charFun (ρ i)) t - ψ t‖) l (𝓝 0))
    (hT : 0 < T) (hψ : Integrable ψ) (H : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ∀ c, a i * (ρ i).real (Icc c (c + H / a i)) ≤ C := by
  refine ⟨(24 / 23) ^ 2 * (|H| / 2 + T⁻¹) * (1 + ∫ t, ‖ψ t‖), by positivity, ?_⟩
  filter_upwards [hlim.eventually (ge_mem_nhds one_pos)] with i hi c
  rcases le_or_gt (a i) 0 with hai | hai
  · exact (mul_nonpos_of_nonpos_of_nonneg hai measureReal_nonneg).trans (by positivity)
  have hTa : 0 < T * a i := by positivity
  have hcutoff : Integrable fun t ↦
      (Ioc (-(T * a i)) (T * a i)).indicator (charFun (ρ i)) t - ψ t :=
    (TauCeti.continuous_charFun_of_opensMeasurableSpace.integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc).sub hψ
  have hint : ∫ t in -(T * a i)..T * a i, ‖charFun (ρ i) t‖ ≤ 1 + ∫ t, ‖ψ t‖ := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    simp_rw [← norm_indicator_eq_indicator_norm]
    refine le_trans ?_ (add_le_add_left hi _)
    simpa only [sub_add_cancel] using hcutoff.integral_norm_add_le hψ
  have hE := (ρ i).measureReal_Icc_le_integral_norm_charFun
    (le_add_of_nonneg_right (by positivity) : c ≤ c + |H| / a i) (inv_pos.2 hTa)
  rw [inv_inv, add_sub_cancel_left] at hE
  calc a i * (ρ i).real (Icc c (c + H / a i))
      ≤ a i * ((24 / 23) ^ 2 * (|H| / a i / 2 + (T * a i)⁻¹) * (1 + ∫ t, ‖ψ t‖)) := by
        gcongr
        refine (measureReal_mono (Icc_subset_Icc_right ?_)).trans (hE.trans (by gcongr))
        gcongr
        exact le_abs_self H
    _ = (24 / 23) ^ 2 * (|H| / 2 + T⁻¹) * (1 + ∫ t, ‖ψ t‖) := by field_simp

end MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- **Esseen's concentration inequality** (Fejér kernel form): for every real probability measure
`ν` and every radius `δ : ℝ`,
`ν.concentration δ ≤ (π * δ / 4) * ∫ t in (-π / δ)..(π / δ), ‖charFun (ν : Measure ℝ) t‖`. -/
theorem concentration_le_integral_norm_charFun (ν : ProbabilityMeasure ℝ) (δ : ℝ) :
    ν.concentration δ ≤
      (Real.pi * δ / 4) * ∫ t in (-Real.pi / δ)..(Real.pi / δ), ‖charFun (ν : Measure ℝ) t‖ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ν.concentration_of_nonpos hδ]
    rcases hδ.eq_or_lt with rfl | hlt
    · simp
    · rw [intervalIntegral.integral_symm, mul_neg]
      have hle : Real.pi / δ ≤ -Real.pi / δ := by
        rw [neg_div]
        linarith [div_neg_of_pos_of_neg Real.pi_pos hlt]
      have hint : 0 ≤ ∫ t in (Real.pi / δ)..(-Real.pi / δ), ‖charFun (ν : Measure ℝ) t‖ :=
        intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _
      exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hint)
  have hT₀ : 0 < Real.pi / δ := div_pos Real.pi_pos hδ
  refine ProbabilityMeasure.concentration_le_of_forall fun u ↦ ?_
  refine (measureReal_le_integral_norm_charFun_of_le_sinc (μ := (ν : Measure ℝ)) (v := u)
    hT₀.ne' (b := 2 / Real.pi) (by positivity) fun x hx ↦ ?_).trans_eq ?_
  · refine Real.two_div_pi_le_sinc ?_
    have hxu : |x - u| ≤ δ := (abs_lt.2 ⟨by linarith [hx.left], by linarith [hx.right]⟩).le
    rw [abs_div, abs_mul, abs_of_pos hT₀, abs_two, div_le_div_iff_of_pos_right two_pos]
    simpa [div_mul_cancel₀ _ hδ.ne'] using mul_le_mul_of_nonneg_left hxu hT₀.le
  · rw [neg_div]
    congr 1
    field_simp [Real.pi_pos.ne', hδ.ne']
    ring

end MeasureTheory.ProbabilityMeasure
