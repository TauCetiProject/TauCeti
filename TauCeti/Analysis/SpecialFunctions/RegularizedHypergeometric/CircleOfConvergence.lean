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
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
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
`Cₙ / n^(Σ a − Σ b − 1) → ∏_{x ∈ a} 1 / Γ(x)` for all parameters, and the ratio
`Cₙ₊₁ / Cₙ = ∏ (x + n) / ((n + 1) ∏ (y + n))` is `1 + O(1 / n)`, so that
`Cₙ₊₁ − Cₙ = O(n^(Re(Σ a − Σ b) − 2))`. Convergence for `z ≠ 1` is then Dirichlet's test.

The identification of the sum with the principal branch of the function, and Abel's theorem on
the circle, are not treated here.

## Main results

* `Complex.tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow`: `n! n^(y − 1) / Γ(y + n) → 1`
  for every complex `y`.
* `Complex.tendsto_regularizedHGFunCoeff_div_natCast_cpow`, `Complex.isBigO_regularizedHGFunCoeff`,
  `Complex.isTheta_regularizedHGFunCoeff`, `Complex.isBigO_regularizedHGFunCoeff_add_one_sub`: the
  size of the coefficients and of their differences.
* `Complex.summable_norm_regularizedHGFunCoeff_of_re_pos`: absolute convergence for `Re γ > 0`.
* `Complex.exists_tendsto_partialSum_of_neg_one_lt_re`: convergence for `z ≠ 1` and `Re γ > −1`.
* `Complex.not_summable_norm_regularizedHGFunCoeff_of_re_nonpos`: no absolute convergence for
  `Re γ ≤ 0`.
* `Complex.not_tendsto_partialSum_of_re_le_neg_one`: divergence for `Re γ ≤ −1`.

## References

* NIST Digital Library of Mathematical Functions, 16.2.2 and §16.2(iii),
  <https://dlmf.nist.gov/16.2>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.1.2.

The proofs are adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Convergence.lean` (`generalizedHypergeometric_unit_absolute_iff`,
`generalizedHypergeometric_unit_diverges`, `tendsto_generalizedHypergeometricCoeff_mul_cpow`),
following the case `|a| = 2` on main (`TauCeti.Analysis.SpecialFunctions.Hypergeometric`).
-/

public section

open Asymptotics Filter Polynomial
open scoped Nat Topology

namespace Complex

/-! ### Products over multisets -/

/-- For `w ≠ 0`, `∏_{x ∈ a} w^(x − c) = w^(Σ a − |a| c)`. -/
theorem multiset_prod_map_cpow_sub (a : Multiset ℂ) (c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (a.map fun x => w ^ (x - c)).prod = w ^ (a.sum - a.card * c) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← cpow_add _ _ hw, Multiset.sum_cons,
      Multiset.card_cons]
    congr 1
    push_cast
    ring

/-- For `w ≠ 0`, `∏_{x ∈ a} (x + w) = w^|a| ∏_{x ∈ a} (x w⁻¹ + 1)`. -/
theorem multiset_prod_map_add_eq_pow_mul (a : Multiset ℂ) {w : ℂ} (hw : w ≠ 0) :
    (a.map (· + w)).prod = w ^ a.card * (a.map fun x => x * w⁻¹ + 1).prod := by
  rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  field_simp

/-! ### The size of the coefficients -/

/-- **Euler's limit formula for `1 / Γ(y + n)`.** For every complex `y`,
`n! n^(y − 1) / Γ(y + n) → 1` as `n → ∞`. -/
theorem tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow (y : ℂ) :
    Tendsto (fun n : ℕ => (Gamma (y + n))⁻¹ * (n ! * (n : ℂ) ^ (y - 1))) atTop (𝓝 1) := by
  -- off the poles, `Γ(y + n) = (y)ₙ Γ(y)` and Euler's limit formula in Pochhammer form
  have hpos : ∀ s : ℂ, (∀ m : ℕ, s ≠ -m) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro s hs
    have h := (tendsto_natCast_cpow_mul_factorial_div_ascPochhammer_eval s).div_const (Gamma s)
    rw [div_self (Gamma_ne_zero hs)] at h
    refine h.congr fun n => ?_
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hs, mul_inv]
    ring
  -- crossing a pole: `1 / Γ(s + n) = (s + n) / Γ(s + 1 + n)` and `n^(s − 1) = n^s / n`
  have hstep : ∀ s : ℂ, Tendsto (fun n : ℕ => (Gamma (s + 1 + n))⁻¹ *
      (n ! * (n : ℂ) ^ (s + 1 - 1))) atTop (𝓝 1) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro s h
    have hlin : Tendsto (fun n : ℕ => s / n + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat s).add_const 1
    have h' := h.mul hlin
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n),
      show s + n + 1 = s + 1 + n by ring, add_sub_cancel_right, cpow_sub _ _ hn', cpow_one]
    field_simp
  -- descend from a parameter with positive real part
  have hind : ∀ (j : ℕ) (s : ℂ), (∀ m : ℕ, s + j ≠ -m) →
      Tendsto (fun n : ℕ => (Gamma (s + n))⁻¹ * (n ! * (n : ℂ) ^ (s - 1))) atTop (𝓝 1) := by
    intro j
    induction j with
    | zero => intro s hs; exact hpos s (by simpa using hs)
    | succ j ih =>
      intro s hs
      exact hstep s (ih (s + 1) fun m => by rw [add_assoc, add_comm 1]; exact_mod_cast hs m)
  refine hind (⌈|y.re|⌉₊ + 1) y (ne_neg_natCast_of_re_pos ?_)
  simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
  linarith [Nat.le_ceil |y.re|, neg_abs_le y.re]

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
  rw [multiset_prod_map_cpow_sub _ _ hn', multiset_prod_map_cpow_sub _ _ hn', hpow, h, pow_succ]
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

/-- The ratio `∏_{x ∈ a} (x + n) / (∏_{y ∈ b} (y + n) (n + 1))` of consecutive coefficients is
`1 + O(1 / n)` when `|a| = |b| + 1`. -/
theorem isBigO_multiset_prod_map_add_div_sub_one {a b : Multiset ℂ}
    (h : Multiset.card a = Multiset.card b + 1) :
    (fun n : ℕ => (a.map (· + (n : ℂ))).prod / ((b.map (· + (n : ℂ))).prod * (n + 1)) - 1)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-1 : ℝ) := by
  -- the ratio is `R(1 / n)` for a rational function `R` with `R(0) = 1`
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
    rw [multiset_prod_map_add_eq_pow_mul a hn', multiset_prod_map_add_eq_pow_mul b hn', h,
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
  have hf0 : Tendsto (regularizedHGFunCoeff a b) atTop (𝓝 0) := by
    refine (isBigO_regularizedHGFunCoeff h).trans_tendsto ?_
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hσ)).comp tendsto_natCast_atTop_atTop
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

end Complex
