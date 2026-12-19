/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.ODE.PeriodicAveraging.Limit
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.InfinitelyDivisible.Existence

/-!
# Atoms of infinitely divisible laws

Let `μ` be a law on `ℝ` with Lévy–Khintchine triplet `(b, σ², ν)`. Doeblin's criterion
(`TauCeti.HasLevyTriplet.forall_measure_singleton_eq_zero_iff`) states that `μ` has no atoms if and
only if `σ² > 0` or `ν (ℝ) = ∞`.

If `σ² = 0` and `ν` is finite, then `μ` is a translate of the compound Poisson law with intensity
`ν`, and has an atom of mass at least `e^{-ν(ℝ)}`, the probability that there is no jump, at the
translation `b - ∫ x 1_{|x| ≤ 1} dν(x)`.

In the other cases the absence of atoms follows from Wiener's lemma: the sum of the squared masses
of the atoms of `μ` is the limit of the averages over `[0, T]` of
`|charFun μ t|² = exp (-σ² t² - 2 ∫ (1 - cos (t x)) dν(x))`. If `σ² > 0`, this function is
integrable. If `ν` is infinite, we keep only the jumps in a set `A = {|x| ≥ r}` of finite mass
`c = ν(A) > 0`. By Jensen's inequality the function is at most the `ν`-average over `x ∈ A` of
`exp (-2 c (1 - cos (t x)))`. For each `x ≠ 0` the time averages of this periodic function tend to
its average over a period, which does not depend on `x`, and this period average tends to `0` as
`c → ∞`.

## Main results

* `TauCeti.HasLevyTriplet.ofReal_exp_neg_le_measure_singleton`: for `σ² = 0` and finite `ν`, an atom
  of mass at least `e^{-ν(ℝ)}`.
* `TauCeti.HasLevyTriplet.measure_singleton_eq_zero_of_gaussVar_pos` and
  `TauCeti.HasLevyTriplet.measure_singleton_eq_zero_of_levyMeasure_univ_eq_top`: there are no atoms
  if `σ² > 0` or if `ν` is infinite.
* `TauCeti.HasLevyTriplet.forall_measure_singleton_eq_zero_iff`: **Doeblin's criterion**.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Proposition 7.16,
  p. 159.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti

/-! ### Time averages of `exp (-c (1 - cos (t x)))` -/

/-- For a probability measure `ρ` with no atom at `0`, the averages over `t ∈ [0, T]` of
`∫ exp (-c (1 - cos (t x))) dρ(x)` tend to the period average of `exp (-c (1 - cos u))`. -/
private theorem tendsto_average_integral_exp_neg_mul_one_sub_cos (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hρ : ρ {0} = 0) (c : ℝ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, Real.exp (-(c * (1 - Real.cos (t * x)))) ∂ρ)
      atTop (𝓝 ((2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, Real.exp (-(c * (1 - Real.cos u))))) := by
  have hbound (t x : ℝ) : ‖Real.exp (-(c * (1 - Real.cos (t * x))))‖ ≤
      Real.exp (|c| * 2) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    refine (neg_le_abs _).trans ((abs_mul _ _).trans_le ?_)
    gcongr
    exact abs_le.2
      ⟨by linarith [Real.cos_le_one (t * x)], by linarith [Real.neg_one_le_cos (t * x)]⟩
  -- By Fubini the average is the integral against `ρ` of the averages at fixed `x`.
  have hswap (T : ℝ) :
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ x, Real.exp (-(c * (1 - Real.cos (t * x)))) ∂ρ =
        ∫ x, T⁻¹ • (∫ t in (0 : ℝ)..T, Real.exp (-(c * (1 - Real.cos (t * x))))) ∂ρ := by
    have : IsFiniteMeasure (volume.restrict (uIoc 0 T)) := by rw [uIoc]; infer_instance
    have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(c * (1 - Real.cos (p.1 * p.2)))) := by
      fun_prop
    rw [integral_smul, smul_eq_mul, intervalIntegral_integral_swap]
    exact Integrable.of_bound hcont.aestronglyMeasurable _ (ae_of_all _ fun p ↦ hbound p.1 p.2)
  simp_rw [hswap]
  have hconst (m : ℝ) : ∫ _, m ∂ρ = m := by simp
  rw [← hconst ((2 * π)⁻¹ * _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp (|c| * 2)) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun T ↦
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t ↦ Real.exp (-(c * (1 - Real.cos (t * x))))) (by fun_prop) 0
        T).aestronglyMeasurable.const_smul T⁻¹
  · filter_upwards [eventually_gt_atTop 0] with T hT
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le, inv_mul_le_iff₀' hT]
    simpa [abs_of_pos hT] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) fun t _ ↦ hbound t x
  · filter_upwards [compl_mem_ae_iff.2 hρ] with x hx
    -- At fixed `x ≠ 0` the integrand has period `2 π / x`; rescale the period to `2 π`.
    have hper : Function.Periodic (fun t ↦ Real.exp (-(c * (1 - Real.cos (t * x)))))
        (2 * π / x) := fun t ↦ by
      simp only [add_mul, div_mul_cancel₀ _ hx, Real.cos_add_two_pi]
    have hx₀ : x ≠ 0 := mem_compl_singleton_iff.1 hx
    have hlim : (2 * π / x)⁻¹ •
          ∫ t in (0 : ℝ)..2 * π / x, Real.exp (-(c * (1 - Real.cos (t * x)))) =
        (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π, Real.exp (-(c * (1 - Real.cos u))) := by
      rw [intervalIntegral.integral_comp_mul_right (fun u ↦ Real.exp (-(c * (1 - Real.cos u)))) hx₀,
        zero_mul, div_mul_cancel₀ _ hx₀, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [← hlim]
    have h := (hper.tendstoUniformly_intervalAverage
      (div_ne_zero Real.two_pi_pos.ne' hx₀)).tendsto_at 0
    simpa only [zero_add, interval_average_eq, sub_zero, PeriodicAveraging.mean_eq_smul_integral]
      using h

namespace HasLevyTriplet

variable {μ : Measure ℝ} {T : LevyTriplet}

/-! ### The compound Poisson case -/

/-- **The atom of a shifted compound Poisson law.** If `μ` has triplet `(b, 0, ν)` with finite `ν`,
then `μ` gives the point `b - ∫ x 1_{|x| ≤ 1} dν(x)` mass at least `e^{-ν(ℝ)}`, the probability that
there is no jump. -/
theorem ofReal_exp_neg_le_measure_singleton (h : HasLevyTriplet μ T) (hσ : T.gaussVar = 0)
    [IsFiniteMeasure T.levyMeasure] :
    ENNReal.ofReal (Real.exp (-T.levyMeasure.real univ)) ≤
      μ {T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure} := by
  rw [h.measure_eq (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure T), hσ,
    gaussianReal_zero_var, Measure.dirac_conv, Measure.map_apply (by fun_prop) (by simp)]
  have hpre : (fun y ↦ T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure + y) ⁻¹'
      {T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure} = {0} := by
    ext y
    simp
  rw [hpre]
  obtain hν | hν := eq_or_ne T.levyMeasure 0
  · simp [hν]
  · have := cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.2 hν)
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact exp_neg_le_compoundPoissonMeasure_real_singleton_zero _ _

/-! ### The cases without atoms -/

/-- If the Gaussian part of a triplet is nonzero, its law has no atoms. -/
theorem measure_singleton_eq_zero_of_gaussVar_pos (h : HasLevyTriplet μ T) (hσ : 0 < T.gaussVar)
    (x : ℝ) : μ {x} = 0 := by
  have := h.isProbabilityMeasure
  refine (tendsto_average_norm_charFun_sq_zero_iff μ).1 ?_ x
  have hint := integrable_exp_neg_mul_sq (NNReal.coe_pos.2 hσ)
  refine squeeze_zero' (g := fun R ↦ R⁻¹ * ∫ t : ℝ, Real.exp (-T.gaussVar * t ^ 2)) ?_ ?_
    (zero_mul (∫ t : ℝ, Real.exp (-T.gaussVar * t ^ 2)) ▸ tendsto_inv_atTop_zero.mul_const _)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (inv_nonneg.2 hR.le)
      (intervalIntegral.integral_nonneg hR.le fun _ _ ↦ sq_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR.le)
    calc ∫ t in (0 : ℝ)..R, ‖charFun μ t‖ ^ 2
        ≤ ∫ t in (0 : ℝ)..R, Real.exp (-T.gaussVar * t ^ 2) := by
          refine intervalIntegral.integral_mono_on hR.le
            (Continuous.intervalIntegrable (by fun_prop) _ _) hint.intervalIntegrable fun t _ ↦ ?_
          rw [h.norm_charFun_sq, Real.exp_le_exp]
          have := integral_nonneg (μ := T.levyMeasure) fun x ↦
            sub_nonneg.2 (Real.cos_le_one (t * x))
          linarith
      _ ≤ ∫ t : ℝ, Real.exp (-T.gaussVar * t ^ 2) := by
          rw [intervalIntegral.integral_of_le hR.le]
          exact setIntegral_le_integral hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)

/-- Jensen's inequality for the squared modulus of the characteristic function, keeping only the
jumps in a set `A` of finite positive mass `ν(A)`. -/
private theorem norm_charFun_sq_le_integral_cond (h : HasLevyTriplet μ T) {A : Set ℝ}
    (hA₀ : T.levyMeasure A ≠ 0) (hA : T.levyMeasure A ≠ ∞) (t : ℝ) :
    ‖charFun μ t‖ ^ 2 ≤
      ∫ x, Real.exp (-(2 * T.levyMeasure.real A * (1 - Real.cos (t * x))))
        ∂(cond T.levyMeasure A) := by
  set ν := T.levyMeasure
  have hcos := T.integrable_one_sub_cos_mul t
  have hnonneg (x : ℝ) : 0 ≤ 1 - Real.cos (t * x) := sub_nonneg.2 (Real.cos_le_one _)
  have hA₁ : ν.real A ≠ 0 := (measureReal_ne_zero_iff hA).2 hA₀
  have := cond_isProbabilityMeasure_of_finite hA₀ hA
  have hexp : ‖charFun μ t‖ ^ 2 ≤ Real.exp (-(2 * ∫ x in A, (1 - Real.cos (t * x)) ∂ν)) := by
    rw [h.norm_charFun_sq, Real.exp_le_exp]
    have := setIntegral_le_integral (s := A) hcos (ae_of_all _ hnonneg)
    have hσ : 0 ≤ T.gaussVar * t ^ 2 := by positivity
    linarith
  have hcond : ∫ x, -(2 * ν.real A * (1 - Real.cos (t * x))) ∂(cond ν A) =
      -(2 * ∫ x in A, (1 - Real.cos (t * x)) ∂ν) := by
    rw [integral_neg, integral_const_mul, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    field_simp
  rw [← hcond] at hexp
  have hint : Integrable (fun x ↦ 1 - Real.cos (t * x)) (cond ν A) :=
    TauCeti.integrable_one_sub_cos_mul t
  refine hexp.trans (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) (hint.const_mul _).neg ?_)
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
  rw [Function.comp_apply]
  exact norm_exp_neg_mul_one_sub_cos_le_one (by positivity) _

end HasLevyTriplet

/-- If the Lévy measure is infinite, the masses of the sets `{|x| ≥ (n + 1)⁻¹}` tend to `∞`. -/
private theorem LevyTriplet.tendsto_measureReal_setOf_le_abs {T : LevyTriplet}
    (hν : T.levyMeasure univ = ∞) :
    Tendsto (fun n : ℕ ↦ T.levyMeasure.real {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}) atTop atTop := by
  have hmono : Monotone fun n : ℕ ↦ {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ |x|} := fun m n hmn x hx ↦
    le_trans (by gcongr) (mem_ofPred_eq ▸ hx)
  have hUnion : ⋃ n : ℕ, {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤ |x|} = {0}ᶜ := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ h₀ ↦ ?_, fun hx ↦ ?_⟩
    · rw [h₀, abs_zero] at hn
      exact hn.not_gt (by positivity)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      exact ⟨n, by simpa using hn.le⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := T.levyMeasure) hmono
  rw [hUnion, measure_compl (measurableSet_singleton 0) (by simp [T.measure_zero]), hν,
    T.measure_zero, tsub_zero] at hlim
  refine tendsto_atTop.2 fun r ↦ ?_
  filter_upwards [hlim.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal (T.measure_abs_ge_lt_top (by positivity)).ne).1 hn.le

namespace HasLevyTriplet

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- If the Lévy measure of a triplet is infinite, its law has no atoms. -/
theorem measure_singleton_eq_zero_of_levyMeasure_univ_eq_top (h : HasLevyTriplet μ T)
    (hν : T.levyMeasure univ = ∞) (x : ℝ) : μ {x} = 0 := by
  have := h.isProbabilityMeasure
  revert x
  rw [← Measure.tsum_measureReal_singleton_sq_eq_zero_iff]
  refine le_antisymm ?_ (tsum_nonneg fun _ ↦ sq_nonneg _)
  set A : ℕ → Set ℝ := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ |x|}
  have hmass := LevyTriplet.tendsto_measureReal_setOf_le_abs hν
  have hlim : Tendsto (fun n ↦ (2 * π)⁻¹ * ∫ u in (0 : ℝ)..2 * π,
      Real.exp (-(2 * T.levyMeasure.real (A n) * (1 - Real.cos u)))) atTop (𝓝 0) := by
    simpa using (tendsto_integral_exp_neg_mul_one_sub_cos.comp
      (hmass.const_mul_atTop two_pos)).const_mul (2 * π)⁻¹
  refine ge_of_tendsto hlim ?_
  filter_upwards [hmass.eventually_gt_atTop 0] with n hn
  have hA : T.levyMeasure (A n) ≠ ∞ := (T.measure_abs_ge_lt_top (by positivity)).ne
  have hA₀ : T.levyMeasure (A n) ≠ 0 := (measureReal_ne_zero_iff hA).1 hn.ne'
  have := cond_isProbabilityMeasure_of_finite hA₀ hA
  have hzero : cond T.levyMeasure (A n) {0} = 0 :=
    cond_absolutelyContinuous T.measure_zero
  refine le_of_tendsto_of_tendsto (tendsto_average_norm_charFun_sq μ)
    (tendsto_average_integral_exp_neg_mul_one_sub_cos _ hzero
      (2 * T.levyMeasure.real (A n))) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR.le)
  refine intervalIntegral.integral_mono_on hR.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable ?_ _ _) fun t _ ↦ h.norm_charFun_sq_le_integral_cond hA₀ hA t
  refine continuous_of_dominated (bound := fun _ ↦ 1) (fun t ↦ by fun_prop)
    (fun t ↦ ae_of_all _ fun x ↦ norm_exp_neg_mul_one_sub_cos_le_one (by positivity) _)
    (integrable_const 1) (ae_of_all _ fun x ↦ by fun_prop)

/-- **Doeblin's criterion.** A law with Lévy–Khintchine triplet `(b, σ², ν)` has no atoms if and
only if `σ² > 0` or `ν` is infinite. -/
theorem forall_measure_singleton_eq_zero_iff (h : HasLevyTriplet μ T) :
    (∀ x, μ {x} = 0) ↔ 0 < T.gaussVar ∨ T.levyMeasure univ = ∞ := by
  refine ⟨fun hμ ↦ ?_, fun hT x ↦ hT.elim (h.measure_singleton_eq_zero_of_gaussVar_pos · x)
    (h.measure_singleton_eq_zero_of_levyMeasure_univ_eq_top · x)⟩
  by_contra! hT
  have : IsFiniteMeasure T.levyMeasure := ⟨hT.2.lt_top⟩
  have hle := h.ofReal_exp_neg_le_measure_singleton (nonpos_iff_eq_zero.1 hT.1)
  rw [hμ, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  exact hle.not_gt (Real.exp_pos _)

end HasLevyTriplet

end TauCeti
