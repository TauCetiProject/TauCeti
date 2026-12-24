/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Fejer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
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

Covering an interval by balls of radius `ε` bounds the mass of `[x, y]` for every `x ≤ y`, with
`(y - x) / 2 + ε` in place of `ε`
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

/-- **Esseen's concentration inequality.** For a finite measure `μ` on `ℝ`, every closed ball of
radius `ε > 0` has mass at most `(24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`. -/
theorem measureReal_closedBall_le_integral_norm_charFun (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    μ.real (closedBall v ε) ≤ (24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
  set T := ε⁻¹ with hT
  have hT₀ : 0 < T := inv_pos.2 hε
  -- The kernel is the cosine transform of the triangular weight on `[0, T]`, centred at `v`.
  set K : ℝ → ℝ := fun x ↦ T / 2 * sinc (T * (x - v) / 2) ^ 2
  have hK_int : Integrable K μ :=
    Integrable.of_bound (by fun_prop) (T / 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        ((sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _)))
  have hsymm : ∫ t in -T..T, ‖charFun μ t‖ = 2 * ∫ t in 0..T, ‖charFun μ t‖ := by
    rw [intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun t ↦ by
      rw [charFun_neg, Complex.norm_conj]), smul_eq_mul]
  set c : ℝ := 2 * (24 / 23) ^ 2 / T with hc
  have hc₀ : 0 ≤ c := by positivity
  calc μ.real (closedBall v ε) = c * ∫ x in closedBall v ε, T / 2 * (23 / 24) ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, hc]
        field_simp
    _ ≤ c * ∫ x in closedBall v ε, K x ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀
        refine setIntegral_mono_on integrableOn_const hK_int.integrableOn
          measurableSet_closedBall fun x hx ↦ ?_
        -- On the ball, `|T * (x - v) / 2| ≤ 1 / 2`, where the kernel's `sinc` is near one.
        have hx' : |x - v| ≤ T⁻¹ := by
          simpa [hT, Real.dist_eq] using Metric.mem_closedBall.mp hx
        have hTx : |T * (x - v) / 2| ≤ 1 / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hT₀, abs_two, div_le_div_iff_of_pos_right two_pos]
          simpa [hT₀.ne'] using mul_le_mul_of_nonneg_left hx' hT₀.le
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (TauCeti.le_sinc_of_abs_le_half hTx) 2) (by positivity)
    _ ≤ c * ∫ x, K x ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀
        exact setIntegral_le_integral hK_int (ae_of_all _ fun x ↦ by positivity)
    _ ≤ c * ∫ t in 0..T, ‖charFun μ t‖ := by
        rw [integral_mul_sinc_sq_eq_integral_re_charFun v T]
        gcongr
        exact integral_one_sub_div_mul_re_le hT₀ v
    _ = (24 / 23) ^ 2 * ε * ∫ t in -T..T, ‖charFun μ t‖ := by
        rw [hsymm, hc, hT]
        field_simp

variable (μ) in
/-- **Esseen's concentration inequality for intervals.** For a finite measure `μ` on `ℝ`, `x ≤ y`
and `ε > 0`, the interval `[x, y]` has mass at most
`(24 / 23) ^ 2 * ((y - x) / 2 + ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖`. -/
theorem Measure.measureReal_Icc_le_integral_norm_charFun {x y ε : ℝ} (hxy : x ≤ y) (hε : 0 < ε) :
    μ.real (Icc x y) ≤
      (24 / 23) ^ 2 * ((y - x) / 2 + ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
  -- Cover `[x, y]` by `⌊(y - x) / (2 ε)⌋ + 1` consecutive balls of radius `ε`.
  set N := ⌊(y - x) / (2 * ε)⌋₊
  have hcover : Icc x y ⊆ ⋃ k ∈ Finset.range (N + 1), closedBall (x + (2 * k + 1) * ε) ε := by
    intro z hz
    have hzx : 0 ≤ (z - x) / (2 * ε) := div_nonneg (sub_nonneg.2 hz.1) (by positivity)
    have h₁ := (le_div_iff₀ (by positivity)).1 (Nat.floor_le hzx)
    have h₂ := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one ((z - x) / (2 * ε)))
    refine mem_iUnion₂.2 ⟨⌊(z - x) / (2 * ε)⌋₊, Finset.mem_range_succ_iff.2 ?_, ?_⟩
    · exact Nat.floor_le_floor (by gcongr; exact hz.2)
    · rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
  have hN : (N + 1) * ε ≤ (y - x) / 2 + ε := by
    have := (le_div_iff₀ (by positivity)).1
      (Nat.floor_le (div_nonneg (sub_nonneg.2 hxy) (by positivity : 0 ≤ 2 * ε)))
    linarith
  have hint : 0 ≤ ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ :=
    intervalIntegral.integral_nonneg (neg_le_self (inv_pos.2 hε).le) fun _ _ ↦ norm_nonneg _
  calc μ.real (Icc x y)
      ≤ ∑ k ∈ Finset.range (N + 1), μ.real (closedBall (x + (2 * k + 1) * ε) ε) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (N + 1 : ℕ) • ((24 / 23) ^ 2 * ε * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖) := by
        simpa using Finset.sum_le_card_nsmul (Finset.range (N + 1)) _ _ fun k _ ↦
          measureReal_closedBall_le_integral_norm_charFun (μ := μ) (x + (2 * k + 1) * ε) hε
    _ = (24 / 23) ^ 2 * ((N + 1) * ε) * ∫ t in -ε⁻¹..ε⁻¹, ‖charFun μ t‖ := by
        rw [nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by gcongr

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
      ‖(Ioc (-(T * a i)) (T * a i)).indicator (charFun (ρ i)) t - ψ t‖ :=
    ((TauCeti.continuous_charFun_of_opensMeasurableSpace.integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc).sub hψ).norm
  have hint : ∫ t in -(T * a i)..T * a i, ‖charFun (ρ i) t‖ ≤ 1 + ∫ t, ‖ψ t‖ := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    simp_rw [← norm_indicator_eq_indicator_norm]
    refine le_trans ?_ (add_le_add_left hi _)
    rw [← MeasureTheory.integral_add hcutoff hψ.norm]
    exact integral_mono_of_nonneg (.of_forall fun t ↦ norm_nonneg _) (hcutoff.add hψ.norm)
      (.of_forall fun t ↦ norm_le_norm_sub_add _ _)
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
