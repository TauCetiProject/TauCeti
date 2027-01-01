/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.RingTheory.Binomial

/-!
# Convergence of binomial and multichoose power series

This file determines the exact unconditional summability domain of the power series with
generalized multichoose coefficients and positive real parameter.  The result applies to both real
and complex arguments.  These results supply the analytic criterion used to determine the exact
integrability domain of the negative-binomial probability-generating function.

It also treats the binomial series `binomialSeries 𝔸 a`, the power series of `(1 + y) ^ a`, with
values in a normed algebra `𝔸` over `ℝ` or `ℂ` rather than a normed division ring. Its radius is
still at least `1`, since its coefficients are scalars, so it converges on the open unit ball when
`𝔸` is complete. On the open unit ball of a Banach algebra the sums of the series for `a` and `b`
multiply to the sum of the series for `a + b`, by the Chu–Vandermonde identity, and in any normed
algebra the series for a natural number `n` sums to `(1 + y) ^ n`. In particular the binomial series
of `1 / 2` is a square root of `1 + y` for `‖y‖ < 1`, in any Banach algebra over `ℝ`
(`TauCeti.mul_self_sqrtNearOne`).

## Main declarations

* `TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one` — the multichoose binomial
  series on the open unit interval.
* `TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one` — the complex-valued
  multichoose binomial series on the open unit disk, and
  `TauCeti.hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one`, the same with sum `(1 - z) ^ (-r)`.
* `TauCeti.hasSum_integral_mul_multichoose_mul_pow` — termwise integration over `[0, 1]` of the
  binomial series of `(1 - v t) ^ (-a)` against an integrable weight, when `‖v t‖ ≤ q < 1`.
* `TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one` — exact summability of
  `∑ n, multichoose r n * q ^ n` for `0 < r`.
* `TauCeti.norm_multichoose_le_of_norm_le` — norm bound
  `‖Ring.multichoose w n‖ ≤ Ring.multichoose r n` for `‖w‖ ≤ r`.
* `TauCeti.norm_eval_ascPochhammer_div_factorial_le` — norm bound
  `‖(ascPochhammer 𝕂 n).eval w / n !‖ ≤ Ring.multichoose r n` for `‖w‖ ≤ r`.
* `TauCeti.norm_eval_ascPochhammer_div_factorial_sub_le` — Lipschitz bound
  `‖(a)ₙ₊₁ / (n + 1)! - (b)ₙ₊₁ / (n + 1)!‖ ≤ Ring.multichoose (r + 1) n ‖a - b‖` for
  `‖a‖, ‖b‖ ≤ r`.
* `TauCeti.exists_abs_one_add_rpow_sub_sum_le` — the remainder of the real binomial series of
  `(1 + u) ^ r` after `K` terms is `O(|u| ^ K)` as `u → 0`.
* `TauCeti.isBigO_one_add_cpow_sub_sum` — the remainder of the complex binomial series of
  `(1 + z) ^ c` after `K` terms is `O(z ^ K)` as `z → 0`.
* `TauCeti.isBigO_one_add_mul_cpow_sub_sum` — the scaled binomial remainder for `(1 + j w)^c`
  is `O(w^K)` after `K` terms along any filter where `w → 0`.
* `Complex.isBigO_cpow_mul_one_add_mul_cpow_sub_sum` — the remainder of
  `t^(a - 1) (1 + j t)^c` after `N` terms is `O(‖t‖^(Re a + N - 1))` as `t → 0` through nonzero
  complex values.
* `Complex.isBigO_cpow_mul_one_sub_cpow_sub_sum` — the positive real specialization with
  `j = -1` and Pochhammer coefficients.
* `Complex.exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le` — the remainder of the series of
  `(1 + u) ^ c` after `N` terms is at most `C * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re)`, with one
  constant `C` for all `u` in a sector `|arg u| ≤ π - δ`, also beyond the disc of convergence.
* `TauCeti.isBigO_one_add_pow_sub_one_add_mul` — the linear approximation to a natural power
  has quadratic remainder near zero.
* `TauCeti.exists_pos_eventually_cobounded_abs_re_one_sub_one_sub_inv_pow_le` — the
  real part of the reciprocal-power expression decays quadratically in any fixed vertical strip.
* `TauCeti.binomialSeries_radius_ge_one_of_normedRing` — the binomial series has radius at least
  `1` in every normed algebra over `ℝ` or `ℂ`.
* `TauCeti.binomialSeries_sum_mul_binomialSeries_sum` — on the open unit ball of a Banach algebra,
  `(1 + y) ^ a * (1 + y) ^ b = (1 + y) ^ (a + b)` for the sums of the binomial series.
* `TauCeti.binomialSeries_sum_natCast` — for a natural number `n` the binomial series sums to
  `(1 + y) ^ n`.
* `Real.hasSum_ringChoose_mul_pow` — `∑ₙ (a choose n) xⁿ = (1 + x) ^ a` for `|x| < 1`.
* `Real.hasSum_ringChoose_two_mul_mul_pow_two_mul` — its even part,
  `∑ₖ (a choose 2k) x²ᵏ = ((1 + x) ^ a + (1 - x) ^ a) / 2` for `|x| < 1`.
* `Complex.hasSum_ringChoose_mul_pow` — `∑ₙ (a choose n) zⁿ = (1 + z) ^ a` on the open unit disk.
* `TauCeti.differentiable_ringChoose` — the generalized binomial coefficient `Ring.choose r k` is
  an entire function of `r`.
* `TauCeti.hasDerivAt_ringChoose` — its derivative,
  `d/dr (r choose k) = ∑_{j < k} (-1) ^ (k - j - 1) / (k - j) * (r choose j)`.
-/

public section

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- Generalized multichoose norm bound: `‖Ring.multichoose w n‖ ≤ Ring.multichoose r n` whenever
`‖w‖ ≤ r`. -/
theorem norm_multichoose_le_of_norm_le {𝕂 : Type*} [RCLike 𝕂]
    {w : 𝕂} {r : ℝ} (hr : ‖w‖ ≤ r) (n : ℕ) :
    ‖Ring.multichoose w n‖ ≤ Ring.multichoose r n := by
  have hp : ‖(ascPochhammer 𝕂 n).eval w‖ ≤ (ascPochhammer ℝ n).eval r := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_mul, norm_mul]
      have hnonneg : 0 ≤ (ascPochhammer ℝ k).eval r := (norm_nonneg _).trans ih
      have hstep : ‖(Polynomial.X + (k : Polynomial 𝕂)).eval w‖ ≤
          (Polynomial.X + (k : Polynomial ℝ)).eval r := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
        exact (norm_add_le w k).trans (by simpa using add_le_add_right hr (k : ℝ))
      exact mul_le_mul ih hstep (norm_nonneg _) hnonneg
  rw [TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, norm_mul, norm_inv,
    RCLike.norm_natCast]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Bound `‖(ascPochhammer 𝕂 n).eval w / n.factorial‖` by `Ring.multichoose r n` whenever
`‖w‖ ≤ r`. -/
theorem norm_eval_ascPochhammer_div_factorial_le {𝕂 : Type*} [RCLike 𝕂]
    {w : 𝕂} {r : ℝ} (hr : ‖w‖ ≤ r) (n : ℕ) :
    ‖(ascPochhammer 𝕂 n).eval w / (n.factorial : 𝕂)‖ ≤ Ring.multichoose r n := by
  rw [div_eq_inv_mul, ← TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer]
  exact norm_multichoose_le_of_norm_le hr n

/-- On the closed ball of radius `r`, `w ↦ (ascPochhammer 𝕂 (n + 1)).eval w / (n + 1)!` is
Lipschitz with constant `Ring.multichoose (r + 1) n`: if `‖a‖ ≤ r` and `‖b‖ ≤ r`, then
`‖(a)ₙ₊₁ / (n + 1)! - (b)ₙ₊₁ / (n + 1)!‖ ≤ Ring.multichoose (r + 1) n * ‖a - b‖`. -/
theorem norm_eval_ascPochhammer_div_factorial_sub_le {𝕂 : Type*} [RCLike 𝕂]
    {a b : 𝕂} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖(ascPochhammer 𝕂 (n + 1)).eval a / ((n + 1).factorial : 𝕂) -
        (ascPochhammer 𝕂 (n + 1)).eval b / ((n + 1).factorial : 𝕂)‖ ≤
      Ring.multichoose (r + 1) n * ‖a - b‖ := by
  have h := norm_ascPochhammer_eval_succ_sub_le n ha hb
  rw [← sub_div, norm_div, RCLike.norm_natCast, div_le_iff₀ (by positivity),
    TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer, Nat.factorial_succ]
  refine h.trans_eq ?_
  push_cast
  field_simp

/-- The generalized multichoose power series sums to `(1 - x)⁻ʳ` when `|x| < 1`. -/
theorem hasSum_multichoose_mul_geometric_of_abs_lt_one {r x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.multichoose r n * x ^ n) (1 / (1 - x) ^ r) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [mem_eball_zero_iff, ← ofReal_norm, Real.norm_eq_abs] using hx
  simpa [Ring.multichoose_eq, mul_comm] using
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero r).hasSum_sub hmem

/-- The generalized multichoose power series sums to `(1 - z)⁻ʳ` throughout the complex open
unit disk. -/
theorem hasSum_multichoose_mul_geometric_complex_of_norm_lt_one {r z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.multichoose r n * z ^ n) (1 / (1 - z) ^ r) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [mem_eball_zero_iff, ← ofReal_norm] using hz
  simpa [Ring.multichoose_eq, mul_comm] using
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero r).hasSum_sub hmem

/-- The generalized multichoose power series sums to `(1 - z) ^ (-r)` throughout the complex open
unit disk; `hasSum_multichoose_mul_geometric_complex_of_norm_lt_one` with the sum written as a
single principal power. -/
theorem hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one {r z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.multichoose r n * z ^ n) ((1 - z) ^ (-r)) := by
  have h := hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := r) hz
  rwa [one_div, ← Complex.cpow_neg] at h

/-- Termwise integration of the binomial series `(1 - v)^{-a} = ∑ₙ (a)ₙ / n! vⁿ` against a weight
`w` integrable on `[0, 1]`, when `v` is continuous on `[0, 1]` and bounded there by `q < 1`. -/
theorem hasSum_integral_mul_multichoose_mul_pow (a : ℂ) {w v : ℝ → ℂ}
    (hw : IntervalIntegrable w volume 0 1) (hv : ContinuousOn v (Icc 0 1)) {q : ℝ} (hq : q < 1)
    (hvq : ∀ t ∈ Ioc (0 : ℝ) 1, ‖v t‖ ≤ q) :
    HasSum (fun n : ℕ => ∫ t : ℝ in 0..1, w t * (Ring.multichoose a n * v t ^ n))
      (∫ t : ℝ in 0..1, w t * (1 - v t) ^ (-a)) := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hvq 1 ⟨one_pos, le_rfl⟩)
  have hsum : Summable fun n : ℕ => ‖Ring.multichoose a n‖ * q ^ n :=
    (hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) (z := (q : ℂ))
      (by rwa [Complex.norm_of_nonneg hq0])).summable.norm.congr fun n => by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hq0]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => ‖w t‖ * (‖Ring.multichoose a n‖ * q ^ n)) (fun n => ?_)
    (fun n => ae_of_all _ fun t ht => ?_) (ae_of_all _ fun t _ => hsum.mul_left ‖w t‖) ?_
    (ae_of_all _ fun t ht => ?_)
  · rw [uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hw.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; fun_prop))).aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul (w t), norm_mul (Ring.multichoose a n), norm_pow]
    gcongr
    exact hvq t ht
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · rw [uIoc_of_le zero_le_one] at ht
    exact (hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one ((hvq t ht).trans_lt hq)).mul_left
      (w t)

/-- For positive real `r`, the generalized multichoose power series is unconditionally summable
at a real or complex argument `q` exactly when `q` lies in the open unit ball. -/
@[simp]
theorem summable_multichoose_mul_geometric_iff_norm_lt_one
    {𝕂 : Type*} [RCLike 𝕂] {r : ℝ} {q : 𝕂} (hr : 0 < r) :
    Summable (fun n : ℕ => ((Ring.multichoose r n : ℝ) : 𝕂) * q ^ n) ↔ ‖q‖ < 1 := by
  have hcoeff_pos (n : ℕ) : 0 < Ring.multichoose r n := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    exact pos_of_mul_pos_right (h ▸ ascPochhammer_pos n r hr) (by positivity)
  -- At the boundary point `1` the coefficients themselves are not summable: their sum would
  -- bound `(1 - x)⁻ʳ` on `[0, 1)`, which tends to infinity as `x → 1⁻`.
  have hnot : ¬ Summable (fun n : ℕ => Ring.multichoose r n) := by
    intro hs
    have hsub : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
        (s := Iio 1) (t := Ioi 0) (x := 1) fun x hx => sub_pos.2 hx
    have htop : Tendsto (fun x : ℝ => 1 / (1 - x) ^ r) (𝓝[<] 1) atTop := by
      refine ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hr)).comp hsub).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Real.rpow_neg (sub_nonneg.2 (le_of_lt hx))]
    obtain ⟨x, hlt, hx⟩ := ((htop.eventually_gt_atTop (∑' n, Ring.multichoose r n)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    refine hlt.not_ge (hasSum_le (fun n => ?_) (hasSum_multichoose_mul_geometric_of_abs_lt_one
      (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)) hs.hasSum)
    exact mul_le_of_le_one_right (hcoeff_pos n).le (pow_le_one₀ hx.1.le hx.2.le)
  rw [← summable_norm_iff]
  simp_rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos (hcoeff_pos _)]
  refine ⟨fun hs => not_le.1 fun hq => hnot (hs.of_nonneg_of_le (fun n => (hcoeff_pos n).le)
    fun n => le_mul_of_one_le_right (hcoeff_pos n).le (one_le_pow₀ hq)), fun hq => ?_⟩
  exact (hasSum_multichoose_mul_geometric_of_abs_lt_one (by simpa using hq)).summable

/-- The remainder of the binomial series of `(1 + u) ^ r` after `K` terms is `O(|u| ^ K)` for
small `u`. -/
theorem exists_abs_one_add_rpow_sub_sum_le (r : ℝ) (K : ℕ) :
    ∃ A ε, 0 < ε ∧ ∀ u : ℝ, |u| < ε →
      |(1 + u) ^ r - ∑ k ∈ Finset.range K, Ring.choose r k * u ^ k| ≤ A * |u| ^ K := by
  obtain ⟨A, hA⟩ := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := r)).isBigO_sub_partialSum_pow
    K |>.bound
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 hA
  refine ⟨A, ε, hε, fun u huε ↦ ?_⟩
  have hbound := hεA (y := u) (by simpa using huε)
  simpa only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
    List.prod_replicate, smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_abs] using hbound

/-- The remainder of the complex binomial series of `(1 + z) ^ c` after `K` terms is `O(z ^ K)` as
`z → 0`. -/
theorem isBigO_one_add_cpow_sub_sum (c : ℂ) (K : ℕ) :
    (fun z : ℂ ↦ (1 + z) ^ c - ∑ k ∈ Finset.range K, Ring.choose c k * z ^ k) =O[𝓝 0]
      fun z ↦ z ^ K := by
  have hpow : (fun z : ℂ ↦ ‖z‖ ^ K) =O[𝓝 0] fun z ↦ z ^ K :=
    (Asymptotics.isBigO_norm_left.2 (Asymptotics.isBigO_refl _ _)).congr_left fun z ↦ norm_pow z K
  refine ((Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := c)).isBigO_sub_partialSum_pow K
    |>.trans hpow).congr_left fun z ↦ ?_
  simp only [zero_add, FormalMultilinearSeries.partialSum, binomialSeries_apply, List.ofFn_const,
    List.prod_replicate, smul_eq_mul, mul_comm]

/-- Along `w → 0`, subtracting the first `K` terms of the binomial series for `(1 + j w)^c`
leaves a remainder of order `O(w^K)` for any complex scale `j`. -/
theorem isBigO_one_add_mul_cpow_sub_sum {α : Type*} {l : Filter α} {w : α → ℂ}
    (hw : Tendsto w l (𝓝 0)) (j c : ℂ) (K : ℕ) :
    (fun i ↦ (1 + j * w i) ^ c -
      ∑ k ∈ Finset.range K, Ring.choose c k * j ^ k * w i ^ k) =O[l] fun i ↦ w i ^ K := by
  have hjw : Tendsto (fun i ↦ j * w i) l (𝓝 0) := by simpa using hw.const_mul j
  have hscale : (fun i ↦ (j * w i) ^ K) =O[l] fun i ↦ w i ^ K :=
    (Asymptotics.isBigO_const_mul_self (j ^ K) _ _).congr_left fun i ↦ (mul_pow _ _ _).symm
  simpa only [Function.comp_def, mul_pow, mul_assoc] using
    ((isBigO_one_add_cpow_sub_sum c K).comp_tendsto hjw).trans hscale

/-- The first-order binomial approximation to `(1 + z) ^ n` has remainder `O(z ^ 2)` as
`z → 0`. -/
theorem isBigO_one_add_pow_sub_one_add_mul (n : ℕ) :
    (fun z : ℂ ↦ (1 + z) ^ n - (1 + (n : ℂ) * z)) =O[𝓝 0] fun z ↦ z ^ 2 := by
  simpa [Complex.cpow_natCast, Finset.sum_range_succ, Ring.choose_zero_right,
    Ring.choose_one_right] using isBigO_one_add_cpow_sub_sum (n : ℂ) 2

/-- For a complex variable with `|z.re| ≤ B`, the real part of `1 - (1 - z⁻¹) ^ n` is bounded
by `A / ‖z‖ ^ 2` outside a bounded set, for some `A > 0`. -/
theorem exists_pos_eventually_cobounded_abs_re_one_sub_one_sub_inv_pow_le (n : ℕ) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ ρ : ℂ in cobounded ℂ,
      |ρ.re| ≤ B → |(1 - (1 - ρ⁻¹) ^ n).re| ≤ A / ‖ρ‖ ^ 2 := by
  have hinv : Tendsto (fun ρ : ℂ ↦ -ρ⁻¹) (cobounded ℂ) (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv₀_cobounded (α := ℂ)).neg
  obtain ⟨C, hC, hrem⟩ := ((isBigO_one_add_pow_sub_one_add_mul n).comp_tendsto hinv).exists_pos
  refine ⟨(n : ℝ) * max B 0 + C, by positivity, ?_⟩
  filter_upwards [hrem.bound] with ρ hremρ hρ
  have hsign : (1 + -ρ⁻¹) ^ n - (1 + (n : ℂ) * -ρ⁻¹) =
      -(1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹) := by ring
  have herror : ‖1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹‖ ≤ C / ‖ρ‖ ^ 2 := by
    simpa only [Function.comp_def, hsign, norm_neg, norm_pow, norm_inv, inv_pow,
      div_eq_mul_inv] using hremρ
  have hlinear : |(n : ℝ) * ρ⁻¹.re| ≤ ((n : ℝ) * max B 0) / ‖ρ‖ ^ 2 := by
    simpa only [abs_mul, Nat.abs_cast, mul_div_assoc'] using
      mul_le_mul_of_nonneg_left
        (Complex.abs_inv_re_le_div_norm_sq (hρ.trans (le_max_left _ _))) (Nat.cast_nonneg n)
  have hsplit : (1 - (1 - ρ⁻¹) ^ n).re =
      (n : ℝ) * ρ⁻¹.re + (1 - (1 - ρ⁻¹) ^ n - (n : ℂ) * ρ⁻¹).re := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [hsplit, add_div]
  exact (abs_add_le _ _).trans (add_le_add hlinear ((Complex.abs_re_le_norm _).trans herror))

section NormedAlgebra

variable {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- The binomial series has radius at least `1` in every normed algebra over `ℝ` or `ℂ`, not only
in a normed division ring (`binomialSeries_radius_ge_one`). It converges on the open unit ball when
the algebra is complete (`TauCeti.hasSum_binomialSeries`). -/
theorem binomialSeries_radius_ge_one_of_normedRing (a : 𝕂) :
    1 ≤ (binomialSeries 𝔸 a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨C, -, hC⟩ := (binomialSeries 𝕂 a).norm_mul_pow_le_of_lt_radius
    (hr.trans_le binomialSeries_radius_ge_one)
  refine (binomialSeries 𝔸 a).le_radius_of_bound (max C ‖binomialSeries 𝔸 a 0‖) fun n ↦ ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · refine le_max_of_le_left ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (hC n))
    calc ‖binomialSeries 𝔸 a n‖ ≤ ‖Ring.choose a n‖ :=
          FormalMultilinearSeries.ofScalars_norm_le _ _ _ hn
      _ = ‖binomialSeries 𝕂 a n‖ := (FormalMultilinearSeries.ofScalars_norm 𝕂 _ n).symm

/-- A point of the open unit ball lies in the ball of convergence of every binomial series. -/
theorem mem_eball_binomialSeries_radius {y : 𝔸} (hy : ‖y‖ < 1) (a : 𝕂) :
    y ∈ Metric.eball (0 : 𝔸) (binomialSeries 𝔸 a).radius := by
  refine lt_of_lt_of_le ?_ (binomialSeries_radius_ge_one_of_normedRing a)
  rwa [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- The sum of the binomial series is the sum of its terms `(a choose n) • yⁿ`. -/
theorem binomialSeries_sum_eq_tsum (a : 𝕂) (y : 𝔸) :
    (binomialSeries 𝔸 a).sum y = ∑' n, Ring.choose a n • y ^ n :=
  FormalMultilinearSeries.ofScalars_sum_eq _ y

/-- On the open unit ball of a Banach algebra, the binomial series converges to its sum. -/
theorem hasSum_binomialSeries [CompleteSpace 𝔸] (a : 𝕂) {y : 𝔸} (hy : ‖y‖ < 1) :
    HasSum (fun n ↦ Ring.choose a n • y ^ n) ((binomialSeries 𝔸 a).sum y) := by
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq] using
    (binomialSeries 𝔸 a).hasSum (mem_eball_binomialSeries_radius hy a)

/-- **The binomial series multiply as powers.** On the open unit ball of a Banach algebra the
sums of the binomial series of `a` and `b`, which are `(1 + y) ^ a` and `(1 + y) ^ b`, multiply to
the sum of the binomial series of `a + b`. This is the Chu–Vandermonde identity
`∑_{i + j = n} (a choose i) (b choose j) = (a + b choose n)` for the Cauchy product. -/
theorem binomialSeries_sum_mul_binomialSeries_sum [CompleteSpace 𝔸] (a b : 𝕂) {y : 𝔸}
    (hy : ‖y‖ < 1) :
    (binomialSeries 𝔸 a).sum y * (binomialSeries 𝔸 b).sum y =
      (binomialSeries 𝔸 (a + b)).sum y := by
  have hnorm (c : 𝕂) : Summable fun n ↦ ‖Ring.choose c n • y ^ n‖ := by
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq] using
      (binomialSeries 𝔸 c).summable_norm_apply (mem_eball_binomialSeries_radius hy c)
  rw [binomialSeries_sum_eq_tsum, binomialSeries_sum_eq_tsum, binomialSeries_sum_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm a) (hnorm b)]
  refine tsum_congr fun n ↦ ?_
  rw [Ring.add_choose_eq n (Commute.all a b), Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij, mul_smul]

/-- For a natural number `n` the binomial series is the binomial expansion of `(1 + y) ^ n`,
a finite sum, at every point of the algebra. -/
theorem binomialSeries_sum_natCast (n : ℕ) (y : 𝔸) :
    (binomialSeries 𝔸 (n : 𝕂)).sum y = (1 + y) ^ n := by
  rw [binomialSeries_sum_eq_tsum, tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ?_,
    add_comm (1 : 𝔸) y, (Commute.one_right y).add_pow]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Ring.choose_natCast, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      Nat.cast_comm]
  · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero,
      zero_smul]

end NormedAlgebra

/-- The generalized binomial coefficient `Ring.choose r k` is a polynomial in `r`, so it is an
entire function of `r` over every nontrivially normed field of characteristic zero. -/
theorem differentiable_ringChoose {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (k : ℕ) :
    Differentiable 𝕜 fun r : 𝕜 => Ring.choose r k := by
  simp_rw [Ring.choose_eq_inv_factorial_mul_eval_descPochhammer]
  exact (Polynomial.differentiable _).const_mul _

section Deriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The derivative of `r ↦ (r choose (k + 1))` at `0` is `(-1) ^ k / (k + 1)`. -/
private theorem hasDerivAt_ringChoose_succ_zero (k : ℕ) :
    HasDerivAt (fun r : 𝕜 ↦ Ring.choose r (k + 1)) ((-1) ^ k / (k + 1)) 0 := by
  have hk : (k : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h := ((hasDerivAt_id (0 : 𝕜)).mul
    ((differentiable_ringChoose (𝕜 := 𝕜) k (0 - 1)).hasDerivAt.comp_sub_const 0 1)).div_const
      ((k : 𝕜) + 1)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  · simp
  · simp [eq_div_iff hk, mul_comm (Ring.choose r (k + 1)), Ring.add_one_mul_choose_add_one]

/-- **The derivative of a generalized binomial coefficient in its upper argument**:
`d/dr (r choose k) = ∑_{j < k} (-1) ^ (k - j - 1) / (k - j) * (r choose j)`. This is the coefficient
of `t ^ k` in `d/dr (1 + t) ^ r = log (1 + t) (1 + t) ^ r`. -/
theorem hasDerivAt_ringChoose (r : 𝕜) (k : ℕ) :
    HasDerivAt (fun r : 𝕜 ↦ Ring.choose r k)
      (∑ j ∈ Finset.range k, (-1) ^ (k - j - 1) / ((k : 𝕜) - j) * Ring.choose r j) r := by
  -- By Chu–Vandermonde `(r + h choose k) = ∑ⱼ (r choose j) (h choose (k - j))`; differentiate at
  -- `h = 0`, where the term `j = k` is constant.
  have hsum : HasDerivAt
      (fun h : 𝕜 ↦ ∑ j ∈ Finset.range (k + 1), Ring.choose r j * Ring.choose h (k - j))
      (∑ j ∈ Finset.range k, (-1) ^ (k - j - 1) / ((k : 𝕜) - j) * Ring.choose r j) (r - r) := by
    rw [sub_self]
    simp_rw [Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right]
    refine (HasDerivAt.fun_sum fun j hj ↦ ?_).add_const _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
    have h := (hasDerivAt_ringChoose_succ_zero (𝕜 := 𝕜) m).const_mul (Ring.choose r j)
    rw [show j + m + 1 - j = m + 1 by omega, Nat.add_sub_cancel, mul_comm]
    convert h using 3
    push_cast
    ring
  refine (hsum.comp_sub_const r r).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  dsimp only
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.choose r i * Ring.choose (s - r) j),
    ← Ring.add_choose_eq k (Commute.all r (s - r)), add_sub_cancel]

end Deriv

end TauCeti

namespace Real

/-- **The real binomial series**: `∑ₙ (a choose n) xⁿ = (1 + x) ^ a` for every real `a` and
`|x| < 1`. -/
theorem hasSum_ringChoose_mul_pow (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * x ^ n) ((1 + x) ^ a) := by
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := x)
    (by rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs])
  simpa only [zero_add, _root_.binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] using h

/-- **The even part of the real binomial series**:
`∑ₖ (a choose 2k) x²ᵏ = ((1 + x) ^ a + (1 - x) ^ a) / 2` for every real `a` and `|x| < 1`. -/
theorem hasSum_ringChoose_two_mul_mul_pow_two_mul (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => Ring.choose a (2 * k) * x ^ (2 * k))
      (((1 + x) ^ a + (1 - x) ^ a) / 2) := by
  have h := ((hasSum_ringChoose_mul_pow a hx).add
    (hasSum_ringChoose_mul_pow a (x := -x) (by rwa [abs_neg]))).div_const 2
  rw [← sub_eq_add_neg] at h
  -- The odd terms of `(1 + x) ^ a` and `(1 - x) ^ a` cancel.
  rw [← (mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff] at h
  · convert h using 2 with k
    rw [Function.comp_apply, (even_two_mul k).neg_pow]
    ring
  · intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact absurd ⟨k, rfl⟩ hn
    · rw [(odd_two_mul_add_one k).neg_pow]
      ring

end Real

namespace Complex

/-- **The complex binomial series**: `∑ₙ (a choose n) zⁿ = (1 + z) ^ a` for the principal power,
for every complex `a` and `‖z‖ < 1`. -/
theorem hasSum_ringChoose_mul_pow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * z ^ n) ((1 + z) ^ a) := by
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := z)
    (by rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one])
  simpa only [zero_add, _root_.binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] using h

/-- For complex `a`, `c` and `j`, subtracting the first `N` terms
`(c choose k) j^k t^(a + k - 1)` from `t^(a - 1) (1 + j t)^c` leaves a remainder of order
`O(‖t‖^(Re a + N - 1))` as `t → 0` through nonzero complex values. -/
theorem isBigO_cpow_mul_one_add_mul_cpow_sub_sum (a c j : ℂ) (N : ℕ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + j * t) ^ c -
        ∑ k ∈ Finset.range N, Ring.choose c k * j ^ k * t ^ (a + k - 1))
      =O[𝓝[≠] 0] fun t ↦ ‖t‖ ^ ((a + N).re - 1) := by
  have ha : (fun t : ℂ ↦ t ^ (a - 1)) =O[𝓝[≠] 0] fun t ↦ ‖t‖ ^ (a.re - 1) := by
    simpa using isBigO_cpow_rpow (l := 𝓝[≠] 0) (f := fun t : ℂ ↦ t) (g := fun _ ↦ a - 1)
      isBoundedUnder_const
  have h := TauCeti.isBigO_one_add_mul_cpow_sub_sum (w := fun t : ℂ ↦ t)
    (l := 𝓝[≠] 0) (tendsto_id'.2 nhdsWithin_le_nhds) j c N
  refine (ha.mul h.norm_right).congr' ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  · simp only [mul_sub, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [add_sub_right_comm, cpow_add _ _ ht, cpow_natCast]
    ring
  · rw [norm_pow, add_re, natCast_re, add_sub_right_comm,
      Real.rpow_add_natCast (norm_ne_zero_iff.2 ht)]

open scoped Nat in
/-- For complex `α` and `β`, the remainder of `t^(α - 1) (1 - t)^β` after the first `N` terms
`(-β)ₛ / s! t^(α + s - 1)` is `O(t^(Re α + N - 1))` as `t → 0⁺`. -/
theorem isBigO_cpow_mul_one_sub_cpow_sub_sum (α β : ℂ) (N : ℕ) :
    (fun t : ℝ => (t : ℂ) ^ (α - 1) * (1 - (t : ℂ)) ^ β -
        ∑ s ∈ Finset.range N, (ascPochhammer ℂ s).eval (-β) / s ! * (t : ℂ) ^ (α + s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α + N).re - 1) := by
  have h0 : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    simpa using tendsto_ofReal_nhdsGT_nhdsNE 0
  refine ((isBigO_cpow_mul_one_add_mul_cpow_sub_sum α β (-1) N).comp_tendsto h0).congr' ?_ ?_
  · filter_upwards with t
    simp only [Function.comp_apply, neg_one_mul, ← sub_eq_add_neg]
    refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
    have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
    rw [← TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, norm_real, Real.norm_of_nonneg ht.le]

/-- **The binomial remainder on a sector.** For `δ > 0`, the remainder of the binomial series of
`(1 + u)^c` after `N` terms is at most a constant times `|u|^N (1 + |u|)^{max 0 (Re c)}`, for all
`u` with `|arg u| ≤ π - δ`, whether or not the series converges at `u`. -/
theorem exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le (c : ℂ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ u : ℂ, |arg u| ≤ Real.pi - δ →
      ‖(1 + u) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * u ^ k‖ ≤
        C * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := by
  obtain ⟨A, hA, hAb⟩ := (TauCeti.isBigO_one_add_cpow_sub_sum c N).exists_nonneg
  obtain ⟨ε, hε, hεA⟩ := Metric.eventually_nhds_iff.1 hAb.bound
  set B := |Real.exp (Real.pi * |c.im|) * Real.sin (δ / 2) ^ min 0 c.re|
  set D := ∑ k ∈ Finset.range N, ‖Ring.choose c k‖ * ε⁻¹ ^ (N - k)
  refine ⟨A + (B * ε⁻¹ ^ N + D), by positivity, fun u hu ↦ ?_⟩
  have hW : 1 ≤ (1 + ‖u‖) ^ max 0 c.re :=
    Real.one_le_rpow (by linarith [norm_nonneg u]) (le_max_left _ _)
  rcases lt_or_ge ‖u‖ ε with hlt | hge
  · calc _ ≤ A * ‖u ^ N‖ := hεA (by simpa using hlt)
      _ = A * (‖u‖ ^ N * 1) := by rw [norm_pow, mul_one]
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · -- for `|u| ≥ ε` every lower power of `|u|` is at most a constant times `|u|^N`
    have hpow {k : ℕ} (hk : k ≤ N) : ‖u‖ ^ k ≤ ε⁻¹ ^ (N - k) * ‖u‖ ^ N := by
      have h : 1 ≤ (ε⁻¹ * ‖u‖) ^ (N - k) := one_le_pow₀ (by
        rw [inv_mul_eq_div]
        exact (one_le_div hε).2 hge)
      calc ‖u‖ ^ k ≤ (ε⁻¹ * ‖u‖) ^ (N - k) * ‖u‖ ^ k := le_mul_of_one_le_left (by positivity) h
        _ = ε⁻¹ ^ (N - k) * ‖u‖ ^ N := by rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    have hmain : ‖(1 + u) ^ c‖ ≤ B * ε⁻¹ ^ N * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := by
      calc ‖(1 + u) ^ c‖ ≤ B * (1 + ‖u‖) ^ max 0 c.re := by
            refine (norm_one_add_cpow_le_of_abs_arg_le hδ hu c).trans ?_
            gcongr
            exact le_abs_self _
        _ ≤ B * (1 + ‖u‖) ^ max 0 c.re * (ε⁻¹ ^ N * ‖u‖ ^ N) :=
            le_mul_of_one_le_right (by positivity) (by simpa using hpow N.zero_le)
        _ = _ := by ring
    have hsum : ‖∑ k ∈ Finset.range N, Ring.choose c k * u ^ k‖ ≤
        D * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := by
      rw [Finset.sum_mul]
      refine norm_sum_le_of_le _ fun k hk ↦ ?_
      rw [norm_mul, norm_pow, mul_assoc]
      gcongr
      calc ‖u‖ ^ k ≤ ε⁻¹ ^ (N - k) * ‖u‖ ^ N := hpow (Finset.mem_range.1 hk).le
        _ ≤ ε⁻¹ ^ (N - k) * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hW
    calc _ ≤ B * ε⁻¹ ^ N * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) +
          D * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := (norm_sub_le _ _).trans (add_le_add hmain hsum)
      _ = (B * ε⁻¹ ^ N + D) * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)

end Complex

end
