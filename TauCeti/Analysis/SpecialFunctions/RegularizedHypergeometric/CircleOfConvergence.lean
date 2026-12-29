/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# The generalized hypergeometric series on its circle of convergence

For parameter multisets `a`, `b` with `|a| = |b| + 1`, the regularized generalized hypergeometric
series `∑ₙ Cₙ zⁿ`, with `Cₙ = ∏_{x ∈ a} (x)ₙ / (n! ∏_{y ∈ b} Γ(y + n))`
(`Complex.regularizedHGFunCoeff`), has radius of convergence at least `1`. On the circle `|z| = 1`
its behaviour is governed by the real part of `γ = Σ b − Σ a` (DLMF 16.2.2 and §16.2(iii);
Andrews–Askey–Roy, Theorem 2.1.2):

* the series converges absolutely if `Re γ > 0`;
* it converges for `z ≠ 1` if `Re γ > −1`, but not absolutely if `Re γ ≤ 0` and no upper parameter
  is a nonpositive integer;
* its partial sums diverge if `Re γ ≤ −1` and no upper parameter is a nonpositive integer.

The convergence statements are proved on the closed disk `|z| ≤ 1`, the negative ones for
`|z| ≥ 1`. Thanks to the regularization `1 / Γ(y + n)` no hypothesis on the lower parameters is
needed.

Everything follows from the size of the coefficients: by Euler's limit formula,
`Cₙ / n^(Σ a − Σ b − 1) → ∏_{x ∈ a} 1 / Γ(x)` for all parameters, and the recurrence multiplier
`∏ (x + n) / ((n + 1) ∏ (y + n))` is `1 + O(1 / n)`, so that
`Cₙ₊₁ − Cₙ = O(n^(Re(Σ a − Σ b) − 2))`. Convergence for `z ≠ 1` is then Dirichlet's test.

The identification of the sum with the principal branch of the function, and Abel's theorem on
the circle, are in `TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.AbelLimit`. The last
section treats `|a| ≥ |b| + 2`, where a series that does not terminate diverges off the origin.

## Main results

* `Complex.tendsto_regularizedHGFunCoeff_div_natCast_cpow`, `Complex.isBigO_regularizedHGFunCoeff`,
  `Complex.isTheta_regularizedHGFunCoeff`, `Complex.isBigO_regularizedHGFunCoeff_add_one_sub`: the
  size of the coefficients and of their differences.
* `Complex.summable_norm_regularizedHGFunCoeff_of_re_pos`,
  `Complex.hasSum_regularizedHGFun_of_re_pos`: absolute convergence for `Re γ > 0`, to
  `regularizedHGFun a b z`.
* `Complex.tendsto_regularizedHGFunCoeff_atTop_nhds_zero`: the coefficients tend to `0` for
  `Re γ > −1`.
* `Complex.exists_tendsto_partialSum_of_neg_one_lt_re`: convergence for `z ≠ 1` and `Re γ > −1`.
* `Complex.not_summable_norm_regularizedHGFunCoeff_of_re_nonpos`: no absolute convergence for
  `Re γ ≤ 0`.
* `Complex.not_tendsto_partialSum_of_re_le_neg_one`: divergence for `Re γ ≤ −1`.
* `Complex.continuousOn_regularizedHGFun_closedBall`: for `Re γ > 0` the sum is continuous on the
  closed unit disk.
* `Complex.radius_regularizedHGFunSeries_eq_zero`: a series that does not terminate has radius of
  convergence `0` when `|a| ≥ |b| + 2`; `Complex.regularizedHGFun_eq_zero_of_card_add_one_lt`:
  Mathlib's sum then has the junk value `0` off the origin.

## References

* NIST Digital Library of Mathematical Functions, 16.2.2 and §16.2(iii),
  <https://dlmf.nist.gov/16.2>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.1.2.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Convergence.lean` (`generalizedHypergeometric_unit_absolute_iff`,
`generalizedHypergeometric_unit_diverges`, `tendsto_generalizedHypergeometricCoeff_mul_cpow`),
following the case `|a| = 2` in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.CircleOfConvergence`.
-/

public section

open Asymptotics Filter Polynomial
open scoped Nat Topology

namespace Complex

/-! ### The size of the coefficients -/

/-- **The coefficient asymptotic of the generalized hypergeometric series** for `|a| = |b| + 1`:
`Cₙ / n^(Σ a − Σ b − 1) → ∏_{x ∈ a} 1 / Γ(x)`, for all complex parameters. When an upper
parameter is a nonpositive integer both sides are eventually `0`. -/
theorem tendsto_regularizedHGFunCoeff_div_natCast_cpow {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) :
    Tendsto (fun n : ℕ => regularizedHGFunCoeff a b n / (n : ℂ) ^ (a.sum - b.sum - 1)) atTop
      (𝓝 (a.map fun x => (Gamma x)⁻¹).prod) := by
  have hA := tendsto_multiset_prod a fun x _ =>
    tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial x
  have hB := tendsto_multiset_prod b fun y _ =>
    tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow y
  have hAB := hA.mul hB
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow, mul_one] at hAB
  refine hAB.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hpow : (n : ℂ) ^ (a.sum - a.card * 1) =
      (n : ℂ) ^ (a.sum - b.sum - 1) * (n : ℂ) ^ (b.sum - b.card * 1) := by
    rw [← cpow_add _ _ hn', h]
    congr 1
    push_cast
    ring
  have hb0 : (n : ℂ) ^ (b.sum - b.card) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
  have hs0 : (n : ℂ) ^ (a.sum - b.sum - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
  simp only [Multiset.prod_map_div, Multiset.prod_map_mul, Multiset.prod_map_inv,
    Multiset.map_const', Multiset.prod_replicate, regularizedHGFunCoeff]
  rw [Multiset.prod_map_cpow_sub _ _ hn', Multiset.prod_map_cpow_sub _ _ hn', hpow, h, pow_succ]
  field_simp

/-- The coefficients of the generalized hypergeometric series with `|a| = |b| + 1` are
`O(n^(Re(Σ a − Σ b) − 1))`, for all complex parameters. -/
theorem isBigO_regularizedHGFunCoeff {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) :
    regularizedHGFunCoeff a b =O[atTop] fun n : ℕ => (n : ℝ) ^ (a.sum - b.sum - 1).re := by
  have h' := isBigO_of_div_tendsto_nhds ?_ _ (tendsto_regularizedHGFunCoeff_div_natCast_cpow h)
  · simpa [Function.comp_def] using h'.norm_right.trans_eventuallyEq
      ((norm_ofReal_cpow_eventually_eq_atTop _).comp_tendsto tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ne_atTop 0] with n hn h0
    exact absurd h0 (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))

/-- When no upper parameter is a nonpositive integer, the coefficients of the generalized
hypergeometric series with `|a| = |b| + 1` are of exact order `n^(Re(Σ a − Σ b) − 1)`. -/
theorem isTheta_regularizedHGFunCoeff {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) :
    regularizedHGFunCoeff a b =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (a.sum - b.sum - 1).re := by
  have hL : (a.map fun x => (Gamma x)⁻¹).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    exact inv_ne_zero (Gamma_ne_zero (ha x hx)) hx0
  refine (isTheta_norm_right.mpr (isTheta_of_div_tendsto_nhds_ne_zero
    (tendsto_regularizedHGFunCoeff_div_natCast_cpow h) hL).symm).trans_eventuallyEq ?_
  have h' := (norm_ofReal_cpow_eventually_eq_atTop (a.sum - b.sum - 1)).comp_tendsto
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, ofReal_natCast] at h'
  exact h'

/-- The recurrence multiplier `∏_{x ∈ a} (x + n) / (∏_{y ∈ b} (y + n) (n + 1))` is
`1 + O(1 / n)` when `|a| = |b| + 1`. -/
theorem isBigO_multiset_prod_map_add_div_sub_one {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) :
    (fun n : ℕ => (a.map (· + (n : ℂ))).prod / ((b.map (· + (n : ℂ))).prod * (n + 1)) - 1)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
  -- the recurrence multiplier is `R(1 / n)` for a rational function `R` with `R(0) = 1`
  have hd : ∀ s : Multiset ℂ, Differentiable ℂ fun t : ℂ => (s.map fun x => x * t + 1).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (by fun_prop : Differentiable ℂ fun t : ℂ => x * t + 1).mul ih
  set R : ℂ → ℂ := fun t => (a.map fun x => x * t + 1).prod /
    ((b.map fun x => x * t + 1).prod * (1 + t))
  have hR : DifferentiableAt ℂ R 0 :=
    ((hd a) 0).div (((hd b) 0).mul (by fun_prop)) (by simp)
  have hR0 : R 0 = 1 := by simp [R]
  have hO := hR.isBigO_sub.comp_tendsto (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))
  refine (hO.congr' ?_ (Eventually.of_forall fun n => rfl)).trans ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Function.comp_apply, hR0, R, one_div]
    rw [Multiset.prod_map_add_eq_pow_mul a hn', Multiset.prod_map_add_eq_pow_mul b hn', h,
      pow_succ]
    field_simp
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply, sub_zero, one_div, norm_inv, norm_natCast, Real.rpow_neg_one,
      Real.norm_of_nonneg (by positivity), one_mul]

/-- The differences of consecutive coefficients of the generalized hypergeometric series with
`|a| = |b| + 1` are `O(n^(Re(Σ a − Σ b) − 2))`, for all complex parameters. -/
theorem isBigO_regularizedHGFunCoeff_add_one_sub {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) :
    (fun n : ℕ => regularizedHGFunCoeff a b (n + 1) - regularizedHGFunCoeff a b n) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((a.sum - b.sum - 1).re - 1) := by
  have hb : ∀ᶠ n : ℕ in atTop, ∀ k ∈ b, k ≠ -n := by
    have := (Filter.eventually_all_finset b.toFinset).2 fun k _ =>
      tendsto_natCast_atTop_cobounded.eventually_ne_cobounded (-k)
    filter_upwards [this] with n hn k hk h0
    exact hn k (Multiset.mem_toFinset.2 hk) (by rw [h0, neg_neg])
  refine ((isBigO_multiset_prod_map_add_div_sub_one h).mul (isBigO_regularizedHGFunCoeff h)).congr'
    ?_ ?_
  · filter_upwards [hb] with n hn
    rw [regularizedHGFunCoeff_add_one hn]
    ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn), neg_add_eq_sub]

/-! ### The series on the unit circle -/

/-- **Absolute convergence on the closed disk** (DLMF 16.2.2). For `|a| = |b| + 1` and
`|z| ≤ 1` the regularized generalized hypergeometric series converges absolutely when
`Re(Σ b − Σ a) > 0`. -/
theorem summable_norm_regularizedHGFunCoeff_of_re_pos {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (hγ : 0 < (b.sum - a.sum).re) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  have hc : Summable fun n => ‖regularizedHGFunCoeff a b n‖ := by
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr ?_)
      (isBigO_regularizedHGFunCoeff h).norm_left
    simp only [sub_re, one_re] at hγ ⊢
    linarith
  refine hc.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- **The series at the boundary of absolute convergence** (DLMF 16.2.2). For `|a| = |b| + 1`,
`|z| ≤ 1` and `Re(Σ b − Σ a) > 0` the regularized generalized hypergeometric series converges to
`regularizedHGFun a b z`, in particular at `z = 1`. -/
theorem hasSum_regularizedHGFun_of_re_pos {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (hγ : 0 < (b.sum - a.sum).re) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => regularizedHGFunCoeff a b n * z ^ n) (regularizedHGFun a b z) := by
  convert (summable_norm_regularizedHGFunCoeff_of_re_pos h hγ hz).of_norm.hasSum using 1
  rw [regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

/-- For `|a| = |b| + 1` and `Re(Σ b − Σ a) > −1` the coefficients of the regularized generalized
hypergeometric series tend to `0`. -/
theorem tendsto_regularizedHGFunCoeff_atTop_nhds_zero {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (hγ : -1 < (b.sum - a.sum).re) :
    Tendsto (regularizedHGFunCoeff a b) atTop (𝓝 0) := by
  have hσ : (a.sum - b.sum - 1).re < 0 := by
    simp only [sub_re, one_re] at hγ ⊢
    linarith
  refine (isBigO_regularizedHGFunCoeff h).trans_tendsto ?_
  simpa [Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop

/-- **Convergence on the closed disk away from `1`** (DLMF §16.2(iii)). For `|a| = |b| + 1`,
`|z| ≤ 1` and `z ≠ 1`, the partial sums of the regularized generalized hypergeometric series
converge when `Re(Σ b − Σ a) > −1`. -/
theorem exists_tendsto_partialSum_of_neg_one_lt_re {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (hγ : -1 < (b.sum - a.sum).re) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    ∃ s, Tendsto (fun N => ∑ n ∈ Finset.range N, regularizedHGFunCoeff a b n * z ^ n) atTop
      (𝓝 s) := by
  have hσ : (a.sum - b.sum - 1).re < 0 := by
    simp only [sub_re, one_re] at hγ ⊢
    linarith
  have hf0 := tendsto_regularizedHGFunCoeff_atTop_nhds_zero h hγ
  have hvar : Summable fun n => ‖regularizedHGFunCoeff a b (n + 1) - regularizedHGFunCoeff a b n‖ :=
    summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith))
      (isBigO_regularizedHGFunCoeff_add_one_sub h).norm_left
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (hf0.cauchySeq_series_smul_of_summable_norm_sub hvar (TauCeti.norm_geom_sum_le hz hz₁))
  exact ⟨L, by simpa only [smul_eq_mul] using hL⟩

/-- **No absolute convergence on and outside the circle** (§16.2(iii)). For `|a| = |b| + 1`,
`|z| ≥ 1` and no upper parameter a nonpositive integer, the regularized generalized hypergeometric
series does not converge absolutely when `Re(Σ b − Σ a) ≤ 0`. -/
theorem not_summable_norm_regularizedHGFunCoeff_of_re_nonpos {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k)
    (hγ : (b.sum - a.sum).re ≤ 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ¬ Summable fun n => ‖regularizedHGFunCoeff a b n * z ^ n‖ := by
  intro hs
  have hs' : Summable fun n => ‖regularizedHGFunCoeff a b n‖ := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)
  have hσ := Real.summable_nat_rpow.mp
    (summable_of_isBigO_nat hs' (isTheta_regularizedHGFunCoeff h ha).2.norm_right)
  simp only [sub_re, one_re] at hγ hσ
  linarith

/-- **Divergence on and outside the circle** (§16.2(iii)). For `|a| = |b| + 1`, `|z| ≥ 1` and no
upper parameter a nonpositive integer, the partial sums of the regularized generalized
hypergeometric series have no limit when `Re(Σ b − Σ a) ≤ −1`. -/
theorem not_tendsto_partialSum_of_re_le_neg_one {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k)
    (hγ : (b.sum - a.sum).re ≤ -1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ¬ ∃ s, Tendsto (fun N => ∑ n ∈ Finset.range N, regularizedHGFunCoeff a b n * z ^ n) atTop
      (𝓝 s) := by
  rintro ⟨L, hL⟩
  -- the terms of a convergent series tend to `0`, so the coefficients do as well
  have hterm := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  simp only [sub_self, Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left] at hterm
  have hcoef : Tendsto (fun n => ‖regularizedHGFunCoeff a b n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa only [norm_zero] using hterm.norm)
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)
  -- but the coefficients are bounded below by a multiple of `n ^ σ` with `σ ≥ 0`
  have hpow := (isTheta_regularizedHGFunCoeff h ha).2.norm_right.trans_tendsto hcoef
  have hσ : 0 ≤ (a.sum - b.sum - 1).re := by
    simp only [sub_re, one_re] at hγ ⊢
    linarith
  obtain ⟨n, hn, hn1⟩ :=
    ((hpow.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  exact (Real.one_le_rpow (by exact_mod_cast hn1) hσ).not_gt hn

/-! ### Continuity on the closed disk -/

/-- For `|a| = |b| + 1` and `Re (Σ b − Σ a) > 0`, the sum `regularizedHGFun a b` of the
generalized hypergeometric series is continuous on the closed unit disk. -/
theorem continuousOn_regularizedHGFun_closedBall {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) (hγ : 0 < (b.sum - a.sum).re) :
    ContinuousOn (regularizedHGFun a b) (Metric.closedBall 0 1) := by
  have hs := summable_norm_regularizedHGFunCoeff_of_re_pos h hγ (z := 1) norm_one.le
  simp only [one_pow, mul_one] at hs
  refine (continuousOn_tsum (fun n => by fun_prop) hs fun n z hz => ?_).congr fun z hz =>
    (hasSum_regularizedHGFun_of_re_pos h hγ (mem_closedBall_zero_iff.1 hz)).tsum_eq.symm
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz))

/-! ### At least two more upper than lower parameters -/

/-- When there are at least two more upper than lower parameters, the recurrence multiplier
`∏ (x + n) / ((n + 1) ∏ (y + n))` of the coefficients is unbounded. -/
private theorem tendsto_norm_multiset_prod_map_add_div {a b : Multiset ℂ}
    (h : Multiset.card b + 1 < Multiset.card a) :
    Tendsto (fun n : ℕ => ‖(a.map (· + (n : ℂ))).prod / ((b.map (· + (n : ℂ))).prod * (n + 1))‖)
      atTop atTop := by
  induction a using Multiset.induction_on with
  | empty => simp at h
  | cons x a ih =>
    have hx : Tendsto (fun n : ℕ => ‖x + (n : ℂ)‖) atTop atTop :=
      tendsto_norm_cobounded_atTop.comp
        ((tendsto_const_add_cobounded x).comp tendsto_natCast_atTop_cobounded)
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_div_assoc, norm_mul]
    rw [Multiset.card_cons, Nat.succ_lt_succ_iff, ← Nat.succ_le_iff] at h
    rcases h.eq_or_lt with h' | h'
    · -- with one parameter fewer the multiplier is `1 + O(1 / n)`
      have h1 := (isBigO_multiset_prod_map_add_div_sub_one h'.symm).trans_tendsto
        ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop)
      have h2 := (h1.add_const 1).norm
      simp only [sub_add_cancel, zero_add, norm_one] at h2
      exact hx.atTop_mul_pos one_pos h2
    · exact hx.atTop_mul_atTop₀ (ih h')

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, so that the series does not terminate, the generalized hypergeometric series
has radius of convergence `0`. -/
theorem radius_regularizedHGFunSeries_eq_zero {a b : Multiset ℂ}
    (h : Multiset.card b + 1 < Multiset.card a) (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) :
    (regularizedHGFunSeries a b).radius = 0 := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto ℂ _
    ((tendsto_norm_multiset_prod_map_add_div h).congr' ?_)
  filter_upwards [eventually_atTop_regularizedHGFunCoeff_ne_zero b ha] with n hn
  rw [← norm_div, Nat.succ_eq_add_one, regularizedHGFunCoeff_add_one_div_self hn]

/-- When there are at least two more upper than lower parameters and no upper parameter is a
nonpositive integer, the generalized hypergeometric series diverges at every `z ≠ 0`, where
`regularizedHGFun a b z` is therefore the junk value `0`. -/
theorem regularizedHGFun_eq_zero_of_card_add_one_lt {a b : Multiset ℂ}
    (h : Multiset.card b + 1 < Multiset.card a) (ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k) {z : ℂ}
    (hz : z ≠ 0) : regularizedHGFun a b z = 0 := by
  rw [regularizedHGFun_eq_tsum]
  refine tsum_eq_zero_of_not_summable fun hs => hz ?_
  have hr : (‖z‖₊ : ENNReal) ≤ (regularizedHGFunSeries a b).radius :=
    FormalMultilinearSeries.le_radius_of_summable _ <| hs.norm.congr fun n => by
      rw [regularizedHGFunSeries, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        coe_nnNorm]
  simpa [radius_regularizedHGFunSeries_eq_zero h ha] using hr

end Complex
