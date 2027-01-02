/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus

/-!
# Even moments from the smoothness of a characteristic function

Mathlib's `MeasureTheory.contDiff_charFun` says that a finite measure `μ` on `ℝ` with a moment of
order `n` has a characteristic function of class `C^n`. This file proves the converse for even
orders: if `charFun μ` is `C^(2k)` near `0`, then `μ` has a moment of order `2k`.

The second moment is controlled by the real part of the characteristic function: for `h ≠ 0`,
`2 (μ(ℝ) - Re (charFun μ h)) / h² = ∫ x² sinc (h x / 2)² dμ`, and the integrand tends to `x²` as
`h → 0`. Fatou's lemma bounds `∫ x² dμ` by the `liminf` of the left side as `h → 0` with `h ≠ 0`
(`TauCeti.lintegral_ofReal_sq_le_liminf_charFun`). Hence `μ` has a second moment exactly when
`μ(ℝ) - Re (charFun μ t) = O(t²)` as `t → 0` (`TauCeti.memLp_two_iff_isBigO_sub_re_charFun`),
and `μ` is carried by the origin when this difference is `o(t²)`
(`Asymptotics.IsLittleO.ae_eq_zero_of_sub_re_charFun`). If `charFun μ` is `C²` at `0`, then the
bound `O(t²)` holds: the real part of `charFun μ` is maximal at `0`, so its first derivative
vanishes there, and Taylor's theorem gives the bound.

For a probability measure `μ` other than the point mass at `0`, it follows that `1 - charFun μ t`
cannot be of an order `|t| ^ α` with `α > 2`; it cannot be of an order with `α ≤ 0` either, by
continuity at `0` (`TauCeti.mem_Ioc_of_tendsto_one_sub_charFun_div`).

In the other direction, an absolute moment of order `p ∈ [0, 1]` of a measure `μ` on a real inner
product space `E` gives the bound `‖charFun μ t - μ(E)‖ ≤ 2 ‖t‖ ^ p ∫ ‖x‖ ^ p dμ`
(`MeasureTheory.norm_charFun_sub_measureReal_univ_le_rpow`). If `0 < α < 2p`, it follows that
`n ‖charFun μ (t / n ^ (1 / α)) - μ(E)‖ ^ 2 → 0`
(`MeasureTheory.tendsto_natCast_mul_sq_norm_charFun_sub_measureReal_univ`). For the real part the
orders `p ∈ [0, 2]` are allowed: `μ(E) - Re (charFun μ t) ≤ 2 ‖t‖ ^ p ∫ ‖x‖ ^ p dμ`
(`MeasureTheory.measureReal_univ_sub_re_charFun_le_rpow`).

For a finite measure the modulus can replace the real part: `μ` has a second moment exactly when
`μ(ℝ) - ‖charFun μ t‖ = O(t²)` (`TauCeti.memLp_two_iff_isBigO_sub_norm_charFun`), the converse
direction coming from the symmetrized law. If `∫ x² dμ` is finite, dominated convergence turns
Fatou's bound into a limit: `2 ∫ (1 - cos (t x)) dμ / t² → ∫ x² dμ`, for any measure `μ`, finite
or not (`MeasureTheory.Integrable.tendsto_two_mul_integral_one_sub_cos_mul_div_sq`).

For higher orders, if `μ` has a moment of order `2k`, the finite measure `x ^ (2k) • μ` has the
characteristic function `(-1) ^ k iteratedDeriv (2k) (charFun μ)`, the `2k`-th derivative of
`charFun μ` up to sign (`MeasureTheory.iteratedDeriv_charFun`), which is `C²` at `0` when
`charFun μ` is `C^(2k+2)` there. Its second moment is the moment of order `2k + 2` of `μ`, and
induction on `k` gives `ContDiffAt.memLp_id_of_charFun`.

## Main statements

* `MeasureTheory.norm_charFun_sub_measureReal_univ_le_rpow`: the modulus of continuity
  at `0` given by an absolute moment of order `p ≤ 1`.
* `MeasureTheory.tendsto_natCast_mul_sq_norm_charFun_sub_measureReal_univ`: its consequence
  `n ‖charFun μ (t / n ^ (1 / α)) - μ(E)‖ ^ 2 → 0` for `0 < α < 2p`.
* `MeasureTheory.measureReal_univ_sub_re_charFun_le_rpow`: the bound on `μ(E) - Re (charFun μ t)`
  given by an absolute moment of order `p ≤ 2`.
* `MeasureTheory.one_sub_le_norm_charFun_pow`: the resulting lower bound on `‖charFun μ t‖ ^ n` for
  a probability measure.
* `MeasureTheory.Integrable.integral_one_sub_cos_mul_le`: `∫ (1 - cos (t x)) dμ ≤ t² / 2 * ∫ x² dμ`.
* `TauCeti.lintegral_ofReal_sq_le_liminf_charFun`: Fatou's bound for the second moment.
* `MeasureTheory.Integrable.tendsto_two_mul_integral_one_sub_cos_mul_div_sq`: the second moment as
  the limit of `2 ∫ (1 - cos (t x)) dμ / t²`.
* `TauCeti.memLp_two_iff_isBigO_sub_re_charFun`: `μ` has a second moment if and only if
  `μ(ℝ) - Re (charFun μ t) = O(t²)` as `t → 0`.
* `Asymptotics.IsLittleO.ae_eq_zero_of_sub_re_charFun`: if this difference is `o(t²)`, then `μ` is
  carried by the origin.
* `TauCeti.ae_eq_zero_of_isBigO_sub_re_charFun` and
  `TauCeti.charFun_eq_measureReal_univ_of_isBigO_sub_re_charFun`: the same conclusion when the
  difference is `O(|t| ^ α)` with `α > 2`.
* `TauCeti.mem_Ioc_of_tendsto_one_sub_charFun_div`: if `μ` is a probability measure and
  `(1 - charFun μ t) / |t| ^ α` has a nonzero limit at `0`, then `0 < α ≤ 2`.
* `TauCeti.memLp_two_iff_isBigO_sub_norm_charFun`: a finite measure `μ` has a second
  moment if and only if `μ(ℝ) - ‖charFun μ t‖ = O(t²)` as `t → 0`.
* `ContDiffAt.memLp_id_of_charFun`: if `charFun μ` is `C^(2k)` at `0`, then `μ` has a
  moment of order `2k`.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz), Thm 1.5.1(iii), p. 12, which assumes `2k` derivatives at `0`.
-/

public section

open MeasureTheory Filter Complex Set Asymptotics
open scoped ENNReal Topology Nat

namespace TauCeti

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- **Absolute moments of order at most `1` and the characteristic function.** If a measure `μ` on a
real inner product space `E` has an absolute moment of order `p`, where `0 ≤ p ≤ 1`, then
`‖charFun μ t - μ(E)‖ ≤ 2 ‖t‖ ^ p ∫ ‖x‖ ^ p dμ` for every `t`, where `μ(E)` is read as `0` if it is
infinite; the characteristic function is then `0` as well. -/
theorem _root_.MeasureTheory.norm_charFun_sub_measureReal_univ_le_rpow {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hint : Integrable (fun x ↦ ‖x‖ ^ p) μ)
    (t : E) : ‖charFun μ t - μ.real univ‖ ≤ 2 * ‖t‖ ^ p * ∫ x, ‖x‖ ^ p ∂μ := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [charFun_of_not_isFiniteMeasure hμ, Pi.zero_apply, measureReal_def,
      not_isFiniteMeasure_iff.1 hμ]
    simpa using mul_nonneg (by positivity : 0 ≤ 2 * ‖t‖ ^ p)
      (integral_nonneg fun x ↦ by positivity : 0 ≤ ∫ x, ‖x‖ ^ p ∂μ)
  have h : charFun μ t - μ.real univ = ∫ x, (cexp (inner ℝ x t * I) - 1) ∂μ := by
    rw [integral_sub (integrable_exp_inner_mul_I t) (integrable_const _), ← charFun_apply]
    simp
  rw [h, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (.of_forall fun x ↦ ?_)
  calc ‖cexp (inner ℝ x t * I) - 1‖ ≤ 2 * |inner ℝ x t| ^ p :=
        (inner ℝ x t).norm_exp_ofReal_mul_I_sub_one_le_rpow hp0 hp1
    _ ≤ 2 * (‖t‖ * ‖x‖) ^ p := by
        gcongr
        exact (abs_real_inner_le_norm x t).trans_eq (mul_comm _ _)
    _ = 2 * ‖t‖ ^ p * ‖x‖ ^ p := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]

/-- **Absolute moments of order at most `2` and the real part of the characteristic function.** If a
measure `μ` on a real inner product space `E` has an absolute moment of order `p`, where
`0 ≤ p ≤ 2`, then `μ(E) - Re (charFun μ t) ≤ 2 ‖t‖ ^ p ∫ ‖x‖ ^ p dμ` for every `t`, where `μ(E)` is
read as `0` if it is infinite. This follows from `1 - cos y ≤ 2 |y| ^ p`. -/
theorem _root_.MeasureTheory.measureReal_univ_sub_re_charFun_le_rpow {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hint : Integrable (fun x ↦ ‖x‖ ^ p) μ)
    (t : E) : μ.real univ - (charFun μ t).re ≤ 2 * ‖t‖ ^ p * ∫ x, ‖x‖ ^ p ∂μ := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [charFun_of_not_isFiniteMeasure hμ, Pi.zero_apply, measureReal_def,
      not_isFiniteMeasure_iff.1 hμ]
    simpa using mul_nonneg (by positivity : 0 ≤ 2 * ‖t‖ ^ p)
      (integral_nonneg fun x ↦ by positivity : 0 ≤ ∫ x, ‖x‖ ^ p ∂μ)
  have hcos (y : ℝ) : 1 - Real.cos y ≤ 2 * |y| ^ p := by
    rcases le_total |y| 1 with hy | hy
    · have h2 : y ^ 2 ≤ |y| ^ p := by
        simpa [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg y) hy hp0 hp2
      linarith [Real.one_sub_sq_div_two_le_cos (x := y), sq_nonneg y]
    · linarith [Real.neg_one_le_cos y, Real.one_le_rpow hy hp0]
  rw [measureReal_univ_sub_re_charFun_eq_integral_one_sub_cos_inner, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ sub_nonneg.2 (Real.cos_le_one _))
    (hint.const_mul _) (.of_forall fun x ↦ (hcos _).trans ?_)
  calc 2 * |inner ℝ x t| ^ p ≤ 2 * (‖t‖ * ‖x‖) ^ p := by
        gcongr
        exact (abs_real_inner_le_norm x t).trans_eq (mul_comm _ _)
    _ = 2 * ‖t‖ ^ p * ‖x‖ ^ p := by
        rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]

/-- **Powers of the characteristic function and absolute moments of order at most `2`.** If a
probability measure `μ` on a real inner product space `E` has an absolute moment of order `p`, where
`0 ≤ p ≤ 2`, then `1 - 2 n ‖t‖ ^ p ∫ ‖x‖ ^ p dμ ≤ ‖charFun μ t‖ ^ n` for every `n` and `t`. This is
`MeasureTheory.measureReal_univ_sub_re_charFun_le_rpow` with Bernoulli's inequality. -/
theorem _root_.MeasureTheory.one_sub_le_norm_charFun_pow {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    (hint : Integrable (fun x ↦ ‖x‖ ^ p) μ) (n : ℕ) (t : E) :
    1 - 2 * n * ‖t‖ ^ p * ∫ x, ‖x‖ ^ p ∂μ ≤ ‖charFun μ t‖ ^ n := by
  have h := measureReal_univ_sub_re_charFun_le_rpow hp0 hp2 hint t
  rw [probReal_univ] at h
  have hber := one_add_mul_le_pow (a := ‖charFun μ t‖ - 1)
    (by linarith [norm_nonneg (charFun μ t)]) n
  rw [add_sub_cancel] at hber
  nlinarith [mul_le_mul_of_nonneg_left (h.trans' (sub_le_sub_left (re_le_norm _) 1))
    (Nat.cast_nonneg (α := ℝ) n)]

/-- If a measure `μ` on a real inner product space `E` has an absolute moment of an order `p ≤ 1`,
and `0 < α < 2 p`, then `n ‖charFun μ (t / n ^ (1 / α)) - μ(E)‖ ^ 2 → 0` for every `t`, where `μ(E)`
is read as `0` if it is infinite: the moment bounds the left side by a multiple of
`n ^ (1 - 2 p / α)`. -/
theorem _root_.MeasureTheory.tendsto_natCast_mul_sq_norm_charFun_sub_measureReal_univ {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {α p : ℝ} (hα : 0 < α) (hαp : α < 2 * p) (hp1 : p ≤ 1)
    (hint : Integrable (fun x ↦ ‖x‖ ^ p) μ) (t : E) :
    Tendsto (fun n : ℕ ↦ n * ‖charFun μ (((n : ℝ) ^ α⁻¹)⁻¹ • t) - μ.real univ‖ ^ 2) atTop
      (𝓝 0) := by
  have hp0 : 0 ≤ p := by linarith
  set M := ∫ x, ‖x‖ ^ p ∂μ
  have hexp : 0 < 2 * p / α - 1 := by rwa [sub_pos, one_lt_div hα]
  have hlim : Tendsto (fun n : ℕ ↦ (2 * ‖t‖ ^ p * M) ^ 2 * (n : ℝ) ^ (-(2 * p / α - 1))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
      ((2 * ‖t‖ ^ p * M) ^ 2)
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : ‖((n : ℝ) ^ α⁻¹)⁻¹ • t‖ ^ p = (n : ℝ) ^ (-(p / α)) * ‖t‖ ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg t), ← Real.rpow_neg hn'.le, ← Real.rpow_mul hn'.le, neg_mul, inv_mul_eq_div]
  have hn2 : (n : ℝ) * ((n : ℝ) ^ (-(p / α))) ^ 2 = (n : ℝ) ^ (-(2 * p / α - 1)) := by
    rw [← Real.rpow_mul_natCast hn'.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  calc (n : ℝ) * ‖charFun μ (((n : ℝ) ^ α⁻¹)⁻¹ • t) - μ.real univ‖ ^ 2
      ≤ n * (2 * ‖((n : ℝ) ^ α⁻¹)⁻¹ • t‖ ^ p * M) ^ 2 := by
        gcongr
        exact norm_charFun_sub_measureReal_univ_le_rpow hp0 hp1 hint _
    _ = (2 * ‖t‖ ^ p * M) ^ 2 * (n * ((n : ℝ) ^ (-(p / α))) ^ 2) := by rw [hpow]; ring
    _ = _ := by rw [hn2]

omit [IsFiniteMeasure μ] in
/-- If `x ↦ x²` is integrable against a measure `μ` on `ℝ`, then
`∫ (1 - cos (t x)) dμ ≤ t² / 2 * ∫ x² dμ`, from `1 - cos y ≤ y² / 2`. -/
theorem _root_.MeasureTheory.Integrable.integral_one_sub_cos_mul_le
    (hμ : Integrable (fun x ↦ x ^ 2) μ) (t : ℝ) :
    ∫ x, (1 - Real.cos (t * x)) ∂μ ≤ t ^ 2 / 2 * ∫ x, x ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sub_nonneg.2 (Real.cos_le_one (t * x)))
    (hμ.const_mul _) (ae_of_all _ fun x ↦ ?_)
  have := Real.one_sub_sq_div_two_le_cos (x := t * x)
  dsimp only
  nlinarith

/-- **Fatou's bound for the second moment.** For a finite measure `μ` on `ℝ`, the second moment
of `μ` is at most the `liminf` of `2 (μ(ℝ) - Re (charFun μ t)) / t²` as `t → 0` with `t ≠ 0`. -/
theorem lintegral_ofReal_sq_le_liminf_charFun :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤
      liminf (fun t ↦ ENNReal.ofReal (2 * (μ.real univ - (charFun μ t).re) / t ^ 2)) (𝓝[≠] 0) := by
  -- `2 (1 - cos (t x)) / t² = x² sinc (t x / 2)²`, which tends to `x²` as `t → 0`.
  let F : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ ENNReal.ofReal (x ^ 2 * Real.sinc (t * x / 2) ^ 2)
  have hlim (x : ℝ) : Tendsto (fun t ↦ F t x) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal (x ^ 2))) := by
    have hc : Continuous fun t : ℝ ↦ x ^ 2 * Real.sinc (t * x / 2) ^ 2 := by
      fun_prop (disch := exact Real.continuous_sinc)
    simpa using ENNReal.tendsto_ofReal ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hF : ∀ᶠ t in 𝓝[≠] 0, ∫⁻ x, F t x ∂μ =
      ENNReal.ofReal (2 * (μ.real univ - (charFun μ t).re) / t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp_rw [F, Real.sq_mul_sinc_sq_eq ht]
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_one_sub_cos_mul _).const_mul _)
        (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (sub_nonneg.2 (Real.cos_le_one _))),
      integral_const_mul, ← measureReal_univ_sub_re_charFun]
    ring_nf
  calc ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ = ∫⁻ x, liminf (fun t ↦ F t x) (𝓝[≠] 0) ∂μ :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun t ↦ ∫⁻ x, F t x ∂μ) (𝓝[≠] 0) := lintegral_liminf_le fun t ↦ by
        fun_prop (disch := exact Real.continuous_sinc.measurable)
    _ = _ := liminf_congr hF

omit [IsFiniteMeasure μ] in
/-- If the characteristic function of a measure `μ` on `ℝ` is `C²` at `0`, then
`μ(ℝ) - Re (charFun μ t) = O(t²)` as `t → 0`. -/
private theorem _root_.ContDiffAt.isBigO_sub_re_charFun (h : ContDiffAt ℝ 2 (charFun μ) 0) :
    (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ t ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ (charFun μ t).re
  have hg : ContDiffAt ℝ 2 g 0 := reCLM.contDiff.contDiffAt.comp 0 h
  have hg0 : g 0 = μ.real univ := by simp [g, charFun_zero]
  -- `Re (charFun μ)` is maximal at `0`, so its derivative vanishes there.
  have hmax : IsLocalMax g 0 := Eventually.of_forall fun t ↦ by
    rw [hg0]
    exact (re_le_norm _).trans (norm_charFun_le t)
  have hO := hg.isBigO_sub_sum_iteratedFDeriv (n := 1)
  simp only [Nat.reduceAdd, sub_zero, smul_eq_mul, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    one_mul, Nat.factorial_one, iteratedFDeriv_one_apply, hmax.fderiv_eq_zero, zero_apply,
    mul_zero, add_zero, Real.norm_eq_abs, sq_abs] at hO
  refine hO.neg_left.congr_left fun t ↦ ?_
  rw [hg0, neg_sub]

/-- A finite measure `μ` on `ℝ` has a second moment if and only if
`μ(ℝ) - Re (charFun μ t) = O(t²)` as `t → 0`. -/
theorem memLp_two_iff_isBigO_sub_re_charFun :
    MemLp id 2 μ ↔ (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine ⟨fun h ↦ (contDiff_charFun (n := 2) (by simpa using h)).contDiffAt.isBigO_sub_re_charFun,
    fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := h.bound
  have hle : ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ ≤ ENNReal.ofReal (2 * c) := by
    refine lintegral_ofReal_sq_le_liminf_charFun.trans (liminf_le_of_frequently_le' ?_)
    refine Eventually.frequently ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hc, self_mem_nhdsWithin]
      with t ht (ht0 : t ≠ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at ht
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
    nlinarith [le_abs_self (μ.real univ - (charFun μ t).re)]
  exact aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.2
    (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- If `μ(ℝ) - Re (charFun μ t) = o(t²)` as `t → 0` for a finite measure `μ` on `ℝ`, then `μ` is
carried by the origin. -/
theorem _root_.Asymptotics.IsLittleO.ae_eq_zero_of_sub_re_charFun
    (h : (fun t ↦ μ.real univ - (charFun μ t).re) =o[𝓝 0] fun t ↦ t ^ 2) : ∀ᵐ x ∂μ, x = 0 := by
  have hlim : Tendsto (fun t ↦ ENNReal.ofReal (2 * (μ.real univ - (charFun μ t).re) / t ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [mul_div_assoc] using ENNReal.tendsto_ofReal
      ((h.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).const_mul 2)
  have h0 := nonpos_iff_eq_zero.1 (lintegral_ofReal_sq_le_liminf_charFun.trans_eq hlim.liminf_eq)
  filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 h0] with x hx
  exact pow_eq_zero_iff two_ne_zero |>.1 ((ENNReal.ofReal_eq_zero.1 hx).antisymm (sq_nonneg x))

/-- If `μ(ℝ) - Re (charFun μ t) = O(|t| ^ α)` as `t → 0` with `α > 2`, for a finite measure `μ` on
`ℝ`, then `μ` is carried by the origin. For `α = 2` this says only that `μ` has a second moment. -/
theorem ae_eq_zero_of_isBigO_sub_re_charFun {α : ℝ} (hα : 2 < α)
    (h : (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ |t| ^ α) : ∀ᵐ x ∂μ, x = 0 := by
  have ho : (fun t : ℝ ↦ |t| ^ α) =o[𝓝 0] fun t ↦ t ^ 2 := by
    simpa using isLittleO_norm_rpow_norm_rpow_nhds_zero (E := ℝ) hα (by linarith)
  exact (h.trans_isLittleO ho).ae_eq_zero_of_sub_re_charFun

omit [IsFiniteMeasure μ] in
/-- If `μ(ℝ) - Re (charFun μ t) = O(|t| ^ α)` as `t → 0` with `α > 2`, for a measure `μ` on `ℝ`,
then `charFun μ` is constant. If `μ` is finite, it is a multiple of the point mass at `0`; otherwise
both sides are `0` by convention. -/
theorem charFun_eq_measureReal_univ_of_isBigO_sub_re_charFun {α : ℝ} (hα : 2 < α)
    (h : (fun t ↦ μ.real univ - (charFun μ t).re) =O[𝓝 0] fun t ↦ |t| ^ α) (t : ℝ) :
    charFun μ t = μ.real univ := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · simp [charFun_of_not_isFiniteMeasure hμ, measureReal_def, not_isFiniteMeasure_iff.1 hμ]
  rw [charFun_apply_real, integral_congr_ae (g := fun _ ↦ 1)
    ((ae_eq_zero_of_isBigO_sub_re_charFun hα h).mono fun x hx ↦ by simp [hx])]
  simp

omit [IsFiniteMeasure μ] in
/-- A bound for `charFun μ t - μ(ℝ)` bounds its real part, the function of the moment criteria. -/
theorem _root_.Asymptotics.IsBigO.sub_re_charFun {l : Filter ℝ} {g : ℝ → ℝ}
    (h : (fun t ↦ charFun μ t - μ.real univ) =O[l] g) :
    (fun t ↦ μ.real univ - (charFun μ t).re) =O[l] g := by
  refine (isBigO_of_le _ fun t ↦ ?_).trans h
  rw [← norm_neg, neg_sub]
  simpa using Complex.abs_re_le_norm (charFun μ t - μ.real univ)

/-- If the characteristic function `φ` of a probability measure on `ℝ` satisfies
`(1 - φ t) / |t| ^ α → c` as `t → 0`, with `c ≠ 0`, then `0 < α ≤ 2`. -/
theorem mem_Ioc_of_tendsto_one_sub_charFun_div {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    {c : ℂ} (hc : c ≠ 0) (hμ : Tendsto (fun t ↦ (1 - charFun μ t) / (|t| ^ α : ℝ)) (𝓝[≠] 0) (𝓝 c)) :
    α ∈ Set.Ioc 0 2 := by
  constructor
  · -- If `α ≤ 0`, then `|t| ^ α ≥ 1` near `0`, and the quotient tends to `0`.
    by_contra! hα
    have h0 : Tendsto (fun t ↦ 1 - charFun μ t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (((continuous_charFun (μ := μ)).tendsto 0).const_sub 1).mono_left
        nhdsWithin_le_nhds
    refine hc (tendsto_nhds_unique hμ (squeeze_zero_norm' ?_
      (tendsto_zero_iff_norm_tendsto_zero.1 h0)))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with t ht ht1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht1
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 ht) ht1 hα
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact div_le_self (norm_nonneg _) h1
  · -- If `α > 2`, then `1 - φ t = O(|t| ^ α) = o(t ^ 2)`, so `μ` is the point mass at `0`.
    by_contra! hα
    have hO : (fun t ↦ 1 - charFun μ t) =O[𝓝 0] fun t ↦ |t| ^ α := by
      rw [← nhdsNE_sup_pure, isBigO_sup]
      refine ⟨Complex.isBigO_ofReal_right.1 (isBigO_of_div_tendsto_nhds ?_ c hμ),
        isBigO_pure.2 (by simp)⟩
      filter_upwards [self_mem_nhdsWithin] with t ht h
      exact absurd h (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 ht) α).ne')
    have h1 (t : ℝ) : charFun μ t = 1 := by
      simpa using charFun_eq_measureReal_univ_of_isBigO_sub_re_charFun (μ := μ) hα
        (hO.neg_left.congr_left fun t ↦ by simp).sub_re_charFun t
    exact hc (tendsto_nhds_unique hμ (by simp [h1]))

/-- **Even moments from the smoothness of the characteristic function.** If the characteristic
function of a finite measure `μ` on `ℝ` is `C^(2k)` at `0`, then `μ` has a moment of order
`2k`. -/
theorem _root_.ContDiffAt.memLp_id_of_charFun {k : ℕ}
    (h : ContDiffAt ℝ (2 * k : ℕ) (charFun μ) 0) :
    MemLp id (2 * k : ℕ) μ := by
  induction k with
  | zero => simpa using memLp_zero_iff.2 ⟨aestronglyMeasurable_id (μ := μ), measure_lt_top _ _⟩
  | succ k ih =>
    have hk : MemLp id (2 * k : ℕ) μ := ih (h.of_le (by exact_mod_cast (by omega)))
    have hev (x : ℝ) : 0 ≤ x ^ (2 * k) := (even_two_mul k).pow_nonneg x
    -- The weighted measure `ν = x ^ (2k) • μ` is finite.
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (x ^ (2 * k))
    have hint : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := by
      simpa [Real.norm_eq_abs, (even_two_mul k).pow_abs] using hk.integrable_norm_pow'
    have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
    -- Its characteristic function is `(-1) ^ k` times the `2k`-th derivative of `charFun μ`.
    have hν (t : ℝ) : charFun ν t = (-1) ^ k * iteratedDeriv (2 * k) (charFun μ) t := by
      rw [iteratedDeriv_charFun hk, charFun_apply_real,
        TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) (ae_of_all _ hev),
        pow_mul, I_sq, ← mul_assoc, ← mul_pow]
      simp [Complex.real_smul]
    have hD : ContDiffAt ℝ 2 (iteratedDeriv (2 * k) (charFun μ)) 0 := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp 0
        (h.iteratedFDeriv_right (by exact_mod_cast (by omega)))
    have hν2 : MemLp id 2 ν := memLp_two_iff_isBigO_sub_re_charFun.2 <|
      ContDiffAt.isBigO_sub_re_charFun <| by
        rw [funext hν]
        exact contDiffAt_const.mul hD
    -- The second moment of `ν` is the moment of order `2k + 2` of `μ`.
    have hpow : Integrable (fun x : ℝ ↦ x ^ (2 * (k + 1))) μ := by
      simpa [smul_eq_mul, ← pow_add, mul_add] using
        (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
          (ae_of_all _ hev)).1 hν2.integrable_sq
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.2 (by omega))
      (ENNReal.natCast_ne_top _)]
    simpa only [id, ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      (even_two_mul (k + 1)).pow_abs] using hpow

omit [IsFiniteMeasure μ] in
/-- **The second moment as a limit.** If `x ↦ x²` is integrable against a measure `μ` on `ℝ`,
then `2 ∫ (1 - cos (t x)) dμ / t²` tends to `∫ x² dμ` as `t → 0` with `t ≠ 0`. -/
theorem _root_.MeasureTheory.Integrable.tendsto_two_mul_integral_one_sub_cos_mul_div_sq
    (hμ : Integrable (fun x ↦ x ^ 2) μ) :
    Tendsto (fun t ↦ 2 * (∫ x, (1 - Real.cos (t * x)) ∂μ) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (∫ x, x ^ 2 ∂μ)) := by
  have hlim : Tendsto (fun t ↦ ∫ x, Real.sinc (t * x / 2) ^ 2 * x ^ 2 ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, x ^ 2 ∂μ)) := by
    refine tendsto_integral_mul_of_bounded_cutoff
      (χ := fun t x ↦ Real.sinc (t * x / 2) ^ 2) hμ (fun t ↦ ?_) (fun t x ↦ ?_) (fun x ↦ ?_)
    · exact (by fun_prop (disch := exact Real.continuous_sinc.measurable) :
        Measurable fun x : ℝ ↦ Real.sinc (t * x / 2) ^ 2).aestronglyMeasurable
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    · have hc : Continuous fun t : ℝ ↦ Real.sinc (t * x / 2) ^ 2 := by
        fun_prop (disch := exact Real.continuous_sinc)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
  simp_rw [mul_comm (Real.sinc _ ^ 2), Real.sq_mul_sinc_sq_eq ht, integral_const_mul]
  ring

/-- A finite measure `μ` on `ℝ` has a second moment if and only if
`μ(ℝ) - ‖charFun μ t‖ = O(t²)` as `t → 0`. -/
theorem memLp_two_iff_isBigO_sub_norm_charFun :
    MemLp id 2 μ ↔ (fun t ↦ μ.real univ - ‖charFun μ t‖) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine ⟨fun h ↦ (isBigO_of_le _ fun t ↦ ?_).trans (memLp_two_iff_isBigO_sub_re_charFun.1 h),
    fun h ↦ ?_⟩
  · have h1 := norm_charFun_le (μ := μ) t
    have h2 := re_le_norm (charFun μ t)
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    linarith
  -- Apply the real-part criterion to the law of the difference.
  let ν := (μ.prod μ).map fun p ↦ p.1 - p.2
  have hre (t : ℝ) : (charFun ν t).re = ‖charFun μ t‖ ^ 2 := by
    rw [← integral_cos_mul_eq_re_charFun, norm_charFun_sq_eq_integral_cos_mul]
  have hmass : ν.real univ = μ.real univ ^ 2 := by
    simpa [charFun_zero, Real.norm_of_nonneg (measureReal_nonneg (μ := μ) (s := univ))] using hre 0
  by_contra hμ
  suffices hν : MemLp id 2 ν from
    (aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.1 hν)
      (lintegral_ofReal_sq_map_sub_prod_eq_top hμ)
  refine memLp_two_iff_isBigO_sub_re_charFun.2 ((IsBigO.of_bound (2 * μ.real univ) ?_).trans h)
  filter_upwards with t
  rw [hmass, hre, sq_sub_sq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤
    μ.real univ + ‖charFun μ t‖)]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_charFun_le (μ := μ) t]) (norm_nonneg _)

end TauCeti
