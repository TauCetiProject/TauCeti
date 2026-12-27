/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Lévy's exact uniform modulus of continuity of Brownian motion

For a standard real Brownian motion `B` and a horizon `T > 0`, almost surely
`sup {|B t - B s| : s, t ≤ T, |s - t| ≤ h} / √(2 h log (1 / h)) → 1` as `h ↓ 0`. Thus
`√(2 h log (1 / h))` is the exact uniform modulus of continuity of Brownian paths on compact
intervals: a constant larger than `1` bounds every increment over lag at most `h` once `h` is
small, and a constant smaller than `1` is exceeded by some such increment.

* `ProbabilityTheory.IsBrownianReal.ae_eventually_abs_sub_le_mul_sqrt_mul_log`: the upper bound.
  Almost surely, for every `c > 1`, eventually as `h ↓ 0` every increment over a lag at most `h`
  inside `[0, T]` is at most `c √(2 h log (1 / h))`. Along geometric mesh sizes `q ^ n` a grid of
  spacing `η q ^ n` is fine enough that every increment is controlled by the oscillations after
  the grid points, whose tails come from the reflection principle; the first Borel–Cantelli
  lemma applies to the union bound.
* `ProbabilityTheory.IsPreBrownianReal.ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub`: the
  lower bound, which needs no path continuity. Almost surely, for every `c < 1`, eventually as
  `h ↓ 0` some increment over a lag at most `h` inside `[0, T]` is at least `c √(2 h log (1 / h))`.
  The `⌊T / h⌋` consecutive increments over lag `h` are independent Gaussians, so all of them stay
  below the level with probability at most `(1 - p) ^ ⌊T / h⌋`, where the Gaussian tail `p` is
  much larger than `h`.
* `ProbabilityTheory.IsBrownianReal.ae_tendsto_sSup_abs_sub_div_sqrt_mul_log`: Lévy's exact
  uniform modulus in limit form.

The bounds are stated for the given process `B`, whose paths are only almost surely continuous
(and need not be continuous at all for the lower bound); no measurability of its coordinates is
required.

## References

* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 1.14,
  Remark 1.18 and Exercise 1.7.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 2.9.25.
-/

public section

open Filter MeasureTheory Real Set TauCeti
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### The scale `√(2 h log (1 / h))` -/

/-- A power of `0 < q` as an exponential: `q ^ n = exp (-(n log (1 / q)))`. -/
private theorem pow_eq_exp_neg_mul_log_one_div {q : ℝ} (hq : 0 < q) (n : ℕ) :
    q ^ n = exp (-(n * log (1 / q))) := by
  rw [one_div, log_inv, mul_neg, neg_neg, ← log_pow, exp_log (pow_pos hq n)]

/-- The scale `√(2 h log (1 / h))` is positive for `0 < h < 1`. -/
private theorem sqrt_two_mul_log_one_div_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    0 < √(2 * h * log (1 / h)) :=
  sqrt_pos.2 (mul_pos (mul_pos two_pos h0) (log_pos (one_lt_one_div h0 h1)))

/-- Comparison of the scale at two nearby lags: if `p y ≤ x ≤ y ≤ 1` with `p ≥ 0` and `x > 0`,
then `√p √(2 y log (1 / y)) ≤ √(2 x log (1 / x))`. -/
private theorem sqrt_mul_sqrt_two_mul_log_one_div_le {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 < x)
    (hpy : p * y ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    √p * √(2 * y * log (1 / y)) ≤ √(2 * x * log (1 / x)) := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hLy : 0 ≤ log (1 / y) := log_nonneg (one_le_one_div hy0 hy)
  have hLxy : log (1 / y) ≤ log (1 / x) :=
    log_le_log (one_div_pos.2 hy0) (one_div_le_one_div_of_le hx hxy)
  rw [← sqrt_mul hp]
  refine sqrt_le_sqrt ?_
  calc p * (2 * y * log (1 / y)) = 2 * (p * y) * log (1 / y) := by ring
    _ ≤ 2 * x * log (1 / y) := by gcongr
    _ ≤ 2 * x * log (1 / x) := by gcongr

/-- From geometric lags to all small lags, upper bound: a bound `C √(2 q ^ n log (1 / q ^ n))`
on the increments over lags at most `q ^ n` for all large `n` gives the bound
`C / √q √(2 h log (1 / h))` over lags at most `h` for all small `h > 0`. -/
private theorem eventually_forall_abs_sub_le_of_pow {x : ℝ≥0 → ℝ} {T q : ℝ≥0} {C : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ (q : ℝ) ^ n →
      |x t - x s| ≤ C * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ h →
      |x t - x s| ≤ C / √q * √(2 * h * log (1 / h)) := by
  have hq0' : (0 : ℝ) < q := hq0
  have hq1' : (q : ℝ) < 1 := hq1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hq0' N)] with h ⟨h0, hh⟩ s t hs ht hst
  obtain ⟨n, hn1, hn⟩ := exists_nat_pow_near_of_lt_one h0
    (hh.le.trans (pow_le_one₀ hq0'.le hq1'.le)) hq0' hq1'
  have hNn : N ≤ n := by
    by_contra hlt
    have := pow_le_pow_of_le_one hq0'.le hq1'.le (by omega : n + 1 ≤ N)
    linarith
  have key := sqrt_mul_sqrt_two_mul_log_one_div_le hq0'.le h0
    (by rw [← pow_succ']; exact hn1.le) hn (pow_le_one₀ hq0'.le hq1'.le)
  calc |x t - x s| ≤ C * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) :=
        hN n hNn s t hs ht (hst.trans hn)
    _ ≤ C / √q * √(2 * h * log (1 / h)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.2 hq0'), mul_assoc]
      gcongr
      linarith

/-- From geometric lags to all small lags, lower bound: an increment of size at least
`C √(2 q ^ n log (1 / q ^ n))` over a lag at most `q ^ n` for all large `n` gives one of size at
least `C √q √(2 h log (1 / h))` over a lag at most `h` for all small `h > 0`. -/
private theorem eventually_exists_le_abs_sub_of_pow {x : ℝ≥0 → ℝ} {T q : ℝ≥0} {C : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ (q : ℝ) ^ n ∧
      C * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) ≤ |x t - x s|) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      C * √q * √(2 * h * log (1 / h)) ≤ |x t - x s| := by
  have hq0' : (0 : ℝ) < q := hq0
  have hq1' : (q : ℝ) < 1 := hq1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hx
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hq0' N)] with h ⟨h0, hh⟩
  have h1 : h ≤ 1 := hh.le.trans (pow_le_one₀ hq0'.le hq1'.le)
  obtain ⟨n, hn1, hn⟩ := exists_nat_pow_near_of_lt_one h0 h1 hq0' hq1'
  have hNn : N ≤ n + 1 := by
    by_contra hlt
    have := pow_le_pow_of_le_one hq0'.le hq1'.le (not_le.1 hlt).le
    linarith
  obtain ⟨s, t, hs, ht, hst, hle⟩ := hN (n + 1) hNn
  have key := sqrt_mul_sqrt_two_mul_log_one_div_le hq0'.le (pow_pos hq0' (n + 1))
    (by rw [pow_succ']; gcongr) hn1.le h1
  refine ⟨s, t, hs, ht, hst.trans hn1.le, le_trans ?_ hle⟩
  rw [mul_assoc]
  gcongr

/-- A property `p ω ε` that only weakens as `ε` grows and holds almost surely for each
`0 < ε < 1` holds almost surely for all `ε > 0` at once. -/
private theorem ae_forall_pos_of_forall_mem_Ioo {p : Ω → ℝ → Prop}
    (hmono : ∀ ω ε ε', ε ≤ ε' → p ω ε → p ω ε') (h : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂P, p ω ε) :
    ∀ᵐ ω ∂P, ∀ ε > 0, p ω ε := by
  have hk (k : ℕ) : ∀ᵐ ω ∂P, p ω (1 / ((k : ℝ) + 2)) := by
    refine h _ ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  filter_upwards [ae_all_iff.2 hk] with ω hω ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  refine hmono ω _ _ ?_ (hω k)
  calc 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ ε := hkε.le

/-! ### The upper bound -/

namespace IsBrownianReal

/-- An increment over a lag at most `h` inside `[0, T]` is controlled by the oscillations after
the points `i m`, `i ≤ ⌊T / m⌋`, of a grid of spacing `m`: over a window of length `h + m` and over
a window of length `m`. -/
private theorem abs_sub_le_of_forall_grid {x : ℝ≥0 → ℝ} {T m h : ℝ≥0} (hm : 0 < m) {A A' : ℝ}
    (hgrid : ∀ i ≤ ⌊T / m⌋₊, (∀ u ≤ h + m, |x (i * m + u) - x (i * m)| < A) ∧
      ∀ u ≤ m, |x (i * m + u) - x (i * m)| < A')
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (hst : dist s t ≤ h) :
    |x t - x s| ≤ A + A' := by
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this ht hs (by rwa [dist_comm]) (le_of_not_ge hle)
  set i := ⌊s / m⌋₊
  have hi : (i : ℝ≥0) * m ≤ s := (le_div_iff₀ hm).1 (Nat.floor_le (by positivity))
  have hsi : s < (i + 1) * m := (div_lt_iff₀ hm).1 (Nat.lt_floor_add_one _)
  have hiT : i ≤ ⌊T / m⌋₊ := Nat.floor_le_floor (by gcongr)
  have hts : t ≤ s + h := by
    have : (t : ℝ) - s ≤ h := by
      rw [NNReal.dist_eq, abs_sub_comm] at hst
      exact (le_abs_self _).trans hst
    exact_mod_cast (by linarith : (t : ℝ) ≤ s + h)
  obtain ⟨hA, hA'⟩ := hgrid i hiT
  have h1 := hA' (s - i * m) (tsub_le_iff_left.2 (by rw [add_mul, one_mul] at hsi; exact hsi.le))
  have hti : t ≤ i * m + (h + m) := by
    rw [add_mul, one_mul] at hsi
    calc t ≤ s + h := hts
      _ ≤ i * m + m + h := by gcongr
      _ = i * m + (h + m) := by ring
  have h2 := hA (t - i * m) (tsub_le_iff_left.2 hti)
  rw [add_tsub_cancel_of_le hi] at h1
  rw [add_tsub_cancel_of_le (hi.trans hle)] at h2
  calc |x t - x s| = |(x t - x (i * m)) - (x s - x (i * m))| := by rw [sub_sub_sub_cancel_right]
    _ ≤ |x t - x (i * m)| + |x s - x (i * m)| := abs_sub _ _
    _ ≤ A + A' := by linarith

/-- **The union bound at one lag.** For a lag `0 < δ < 1` and a grid of spacing `η δ`, the
oscillations after the grid points `i η δ`, `i ≤ ⌊T / (η δ)⌋`, reach `a √(2 δ log (1 / δ))` within
time `δ + η δ` or `b √(2 δ log (1 / δ))` within time `η δ` with probability at most
`4 (T / (η δ) + 1) exp (-β log (1 / δ))`, provided `β (1 + η) ≤ a²` and `β η ≤ b²`. -/
private theorem measure_iUnion_grid_le (hB : IsBrownianReal B P) (T : ℝ≥0) {δ η : ℝ≥0}
    {a b β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (haβ : β * (1 + η) ≤ a ^ 2) (hbβ : β * η ≤ b ^ 2) :
    P (⋃ i ∈ Finset.range (⌊T / (η * δ)⌋₊ + 1),
      ({ω | ∃ u ≤ δ + η * δ, a * √(2 * δ * log (1 / δ)) ≤
          |B ((i : ℝ≥0) * (η * δ) + u) ω - B ((i : ℝ≥0) * (η * δ)) ω|} ∪
        {ω | ∃ u ≤ η * δ, b * √(2 * δ * log (1 / δ)) ≤
          |B ((i : ℝ≥0) * (η * δ) + u) ω - B ((i : ℝ≥0) * (η * δ)) ω|})) ≤
      ENNReal.ofReal (4 * (T / (η * δ) + 1) * exp (-(β * log (1 / δ)))) := by
  have hδ0' : (0 : ℝ) < δ := hδ0
  have hL : 0 < log (1 / (δ : ℝ)) := log_pos (one_lt_one_div hδ0' hδ1)
  have hg := sqrt_two_mul_log_one_div_pos hδ0' hδ1
  -- Each oscillation tail is at most `2 exp (-β log (1 / δ))`, by the reflection principle.
  have htail {c : ℝ} {r : ℝ≥0} (hc : 0 < c) (hr : 0 < r) (hcr : β * r ≤ c ^ 2 * δ) (t₀ : ℝ≥0) :
      P {ω | ∃ u ≤ r, c * √(2 * δ * log (1 / δ)) ≤ |B (t₀ + u) ω - B t₀ ω|} ≤
        2 * ENNReal.ofReal (exp (-(β * log (1 / δ)))) := by
    refine (hB.measure_exists_le_abs_sub_ge_le_two_mul_ofReal_exp t₀ r (mul_pos hc hg)).trans ?_
    gcongr
    rw [mul_pow, sq_sqrt (by positivity), neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hcr hL.le]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (measure_union_le _ _).trans (add_le_add
    (htail ha (add_pos hδ0 (mul_pos hη hδ0)) ?_ _) (htail hb (mul_pos hη hδ0) ?_ _))).trans ?_
  · push_cast
    nlinarith
  · push_cast
    nlinarith
  have hK : ((⌊T / (η * δ)⌋₊ : ℕ) : ℝ) ≤ T / (η * δ) := by
    have h : ((⌊T / (η * δ)⌋₊ : ℕ) : ℝ) ≤ ((T / (η * δ) : ℝ≥0) : ℝ) := by
      exact_mod_cast Nat.floor_le (by positivity)
    simpa using h
  -- Each grid point contributes `4 exp (-β log (1 / δ))`; sum over the grid in `ℝ`.
  have h4 : 2 * ENNReal.ofReal (exp (-(β * log (1 / δ)))) +
      2 * ENNReal.ofReal (exp (-(β * log (1 / δ)))) =
        ENNReal.ofReal (4 * exp (-(β * log (1 / δ)))) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
    ring
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h4, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  nlinarith [exp_pos (-(β * log (1 / δ)))]

/-- **Upper bound at geometric lags.** Let `0 < q < 1`, `η > 0`, `a, b > 0` and `β > 1` with
`β (1 + η) ≤ a²` and `β η ≤ b²`. Almost surely, for all large `n`, every increment of a Brownian
motion over a lag at most `q ^ n` inside `[0, T]` is at most
`(a + b) √(2 q ^ n log (1 / q ^ n))`. -/
private theorem ae_eventually_abs_sub_le_pow (hB : IsBrownianReal B P) (T : ℝ≥0)
    {q η : ℝ≥0} {a b β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (hβ : 1 < β) (haβ : β * (1 + η) ≤ a ^ 2) (hbβ : β * η ≤ b ^ 2) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ (q : ℝ) ^ n →
      |B t ω - B s ω| ≤ (a + b) * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hq0' : (0 : ℝ) < q := hq0
  set ℓ := log (1 / (q : ℝ)) with hℓ_def
  have hℓ : 0 < ℓ := log_pos (one_lt_one_div hq0' hq1)
  have hqn (n : ℕ) : (q : ℝ) ^ n = exp (-(n * ℓ)) := pow_eq_exp_neg_mul_log_one_div hq0' n
  -- The bad events at the lag `q ^ n`, for the grid of spacing `η q ^ n`.
  set E : ℕ → Set Ω := fun n ↦ ⋃ i ∈ Finset.range (⌊T / (η * q ^ n)⌋₊ + 1),
    ({ω | ∃ u ≤ q ^ n + η * q ^ n, a * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) ≤
        |B ((i : ℝ≥0) * (η * q ^ n) + u) ω - B ((i : ℝ≥0) * (η * q ^ n)) ω|} ∪
      {ω | ∃ u ≤ η * q ^ n, b * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) ≤
        |B ((i : ℝ≥0) * (η * q ^ n) + u) ω - B ((i : ℝ≥0) * (η * q ^ n)) ω|}) with hE_def
  have hE : ∀ᶠ n : ℕ in atTop,
      P.real (E n) ≤ 4 * (T / η * exp (-((β - 1) * ℓ)) ^ n + exp (-(β * ℓ)) ^ n) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h := hB.measure_iUnion_grid_le T (δ := q ^ n) (pow_pos hq0 n) (pow_lt_one₀ hq0.le hq1 hn)
      hη ha hb haβ hbβ
    push_cast at h
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans (le_of_eq ?_)
    rw [← one_div_pow, log_pow, ← hℓ_def, ← exp_natCast_mul, ← exp_natCast_mul, hqn,
      show (n : ℝ) * -((β - 1) * ℓ) = -(β * (n * ℓ)) - -(n * ℓ) by ring, exp_sub]
    field_simp
  have hsum : Summable fun n : ℕ ↦ 4 * (T / η * exp (-((β - 1) * ℓ)) ^ n + exp (-(β * ℓ)) ^ n) :=
    (((summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.2 (by nlinarith))).mul_left _).add
      (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by nlinarith)))).mul_left 4
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum hE]
    with ω hω
  filter_upwards [hω] with n hn s t hs ht hst
  simp only [hE_def, mem_iUnion, Finset.mem_range, mem_union, mem_ofPred_eq, not_exists, not_or,
    not_and, not_le] at hn
  rw [add_mul]
  exact abs_sub_le_of_forall_grid (x := fun t ↦ B t ω) (mul_pos hη (pow_pos hq0 n)) (h := q ^ n)
    (fun i hi ↦ hn i (Nat.lt_succ_of_le hi)) hs ht (by push_cast; exact hst)

/-- **Upper bound for one constant.** For `1 < c ≤ 3`, almost surely, eventually as `h ↓ 0`,
every increment of a Brownian motion over a lag at most `h` inside `[0, T]` is at most
`c √(2 h log (1 / h))`. -/
private theorem ae_eventually_abs_sub_le_mul_of_le_three (hB : IsBrownianReal B P) (T : ℝ≥0)
    {c : ℝ} (hc1 : 1 < c) (hc3 : c ≤ 3) :
    ∀ᵐ ω ∂P, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ h →
      |B t ω - B s ω| ≤ c * √(2 * h * log (1 / h)) := by
  -- Take `ε = (c - 1) / 4`, `η = ε² / 2`, `β = 1 + ε` and `√q = (1 + 2 ε) / c`.
  set ε := (c - 1) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hc0 : 0 < c := by linarith
  have hr0 : 0 < (1 + 2 * ε) / c := by positivity
  have hr1 : (1 + 2 * ε) / c < 1 := by rw [div_lt_one hc0]; linarith
  set q : ℝ≥0 := Real.toNNReal (((1 + 2 * ε) / c) ^ 2)
  have hq : (q : ℝ) = ((1 + 2 * ε) / c) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hq0 : 0 < q := by rw [← NNReal.coe_pos, hq]; positivity
  have hq1 : q < 1 := by
    rw [← NNReal.coe_lt_coe, hq, NNReal.coe_one]
    nlinarith
  set η : ℝ≥0 := Real.toNNReal (ε ^ 2 / 2)
  have hη : (η : ℝ) = ε ^ 2 / 2 := Real.coe_toNNReal _ (by positivity)
  have hη0 : 0 < η := by rw [← NNReal.coe_pos, hη]; positivity
  filter_upwards [hB.ae_eventually_abs_sub_le_pow T (a := 1 + ε) (b := ε) (β := 1 + ε) hq0 hq1
    hη0 (by linarith) hε0 (by linarith) (by rw [hη]; nlinarith) (by rw [hη]; nlinarith)] with ω hω
  filter_upwards [eventually_forall_abs_sub_le_of_pow (x := fun t ↦ B t ω) (by linarith) hq0 hq1
    hω] with h hh s t hs ht hst
  refine (hh s t hs ht hst).trans (le_of_eq ?_)
  rw [hq, sqrt_sq hr0.le]
  field_simp
  ring

/-- **Upper half of Lévy's modulus.** Almost surely, for every `c > 1`, eventually as `h ↓ 0`, every
increment of a Brownian motion over a lag at most `h` inside `[0, T]` is at most
`c √(2 h log (1 / h))`. -/
theorem ae_eventually_abs_sub_le_mul_sqrt_mul_log (hB : IsBrownianReal B P) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ c > 1, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ h →
      |B t ω - B s ω| ≤ c * √(2 * h * log (1 / h)) := by
  filter_upwards [ae_forall_pos_of_forall_mem_Ioo
    (p := fun ω ε ↦ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ h →
      |B t ω - B s ω| ≤ (1 + ε) * √(2 * h * log (1 / h)))
    (fun _ _ _ hεε' hp ↦ hp.mono fun _ hh s t hs ht hst ↦ (hh s t hs ht hst).trans (by gcongr))
    (fun _ hε ↦ hB.ae_eventually_abs_sub_le_mul_of_le_three T (by linarith [hε.1])
      (by linarith [hε.2]))] with ω hω c hc
  rw [← add_sub_cancel 1 c]
  exact hω (c - 1) (sub_pos.2 hc)

end IsBrownianReal

/-! ### The lower bound -/

namespace IsPreBrownianReal

/-- A standardized increment at least `r` on the grid of spacing `δ`, with `N δ ≤ T`, is an
increment of size at least `r √δ` over the lag `δ` inside `[0, T]`. -/
private theorem exists_le_abs_sub_of_le_normalizedBrownianIncrements {ω : Ω} {T δ : ℝ≥0}
    (hδ : 0 < δ) {N : ℕ} (hNT : (N : ℝ≥0) * δ ≤ T) {r : ℝ} {i : Fin N}
    (hi : r ≤ normalizedBrownianIncrements B (fun j : Fin (N + 1) ↦ (j : ℝ≥0) * δ) ω i) :
    ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧ r * √δ ≤ |B t ω - B s ω| := by
  set gr : Fin (N + 1) → ℝ≥0 := fun j ↦ (j : ℝ≥0) * δ with hgr_def
  have hgap : ((gr i.succ : ℝ≥0) : ℝ) - gr i.castSucc = δ := by
    simp only [hgr_def, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  rw [normalizedBrownianIncrements_apply, hgap, le_div_iff₀ (sqrt_pos.2 (NNReal.coe_pos.2 hδ))]
    at hi
  refine ⟨gr i.castSucc, gr i.succ, le_trans ?_ hNT, le_trans ?_ hNT, ?_, hi.trans (le_abs_self _)⟩
  · simp only [hgr_def, Fin.val_castSucc]
    gcongr
    exact_mod_cast i.isLt.le
  · simp only [hgr_def, Fin.val_succ]
    gcongr
    exact_mod_cast i.isLt
  · rw [NNReal.dist_eq, abs_sub_comm, hgap, abs_of_pos (NNReal.coe_pos.2 hδ)]

/-- **The probability at one geometric lag.** Let `0 < q < 1`, `T > 0`, `a > 0` and `0 < q' < 1`.
For all large `n`, the `⌊T / q ^ n⌋` standardized increments on the grid of spacing `q ^ n` all
stay below `a √(2 n log (1 / q))` with probability at most
`2 √(2π) / T * exp (-(1 - a² / q') log (1 / q)) ^ n`. -/
private theorem eventually_measureReal_forall_lt_le (hB : IsPreBrownianReal B P) {T q : ℝ≥0}
    (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1) {a q' : ℝ} (ha : 0 < a) (hq'0 : 0 < q')
    (hq'1 : q' < 1) :
    ∀ᶠ n : ℕ in atTop, P.real {ω | ∀ i, normalizedBrownianIncrements B
        (fun j : Fin (⌊T / q ^ n⌋₊ + 1) ↦ (j : ℝ≥0) * q ^ n) ω i <
          a * √(2 * (n * log (1 / (q : ℝ))))} ≤
      2 * √(2 * π) / T * exp (-((1 - a ^ 2 / q') * log (1 / (q : ℝ)))) ^ n := by
  have hq0' : (0 : ℝ) < q := hq0
  set ℓ := log (1 / (q : ℝ))
  have hℓ : 0 < ℓ := log_pos (one_lt_one_div hq0' hq1)
  set M := max 1 (4 * q' / (1 - q'))
  have hqn (n : ℕ) : (q : ℝ) ^ n = exp (-(n * ℓ)) := pow_eq_exp_neg_mul_log_one_div hq0' n
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (M ^ 2 / (2 * ℓ * a ^ 2)),
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0'.le hq1).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < T / 2))] with n hnM hnT
  set N := ⌊T / q ^ n⌋₊
  -- The level is large, so the Gaussian tail beyond it is at least `p`.
  have hr2 : (a * √(2 * (n * ℓ))) ^ 2 = a ^ 2 * (2 * (n * ℓ)) := by
    rw [mul_pow, sq_sqrt (by positivity)]
  have hrM : M ≤ a * √(2 * (n * ℓ)) := by
    refine (pow_le_pow_iff_left₀ (lt_max_of_lt_left one_pos).le (by positivity) two_ne_zero).1 ?_
    rw [hr2]
    linarith [(div_le_iff₀ (by positivity)).1 hnM]
  set p := exp (-(a ^ 2 / q' * (n * ℓ))) / √(2 * π) with hp_def
  have hcdf : cdf (gaussianReal 0 1) (a * √(2 * (n * ℓ))) ≤ exp (-p) := by
    have h := TauCeti.Probability.exp_div_sqrt_le_one_sub_cdf hq'0 hq'1
      ((le_max_left _ _).trans hrM) ((le_max_right _ _).trans hrM)
    rw [hr2, show -(a ^ 2 * (2 * (n * ℓ))) / (2 * q') = -(a ^ 2 / q' * (n * ℓ)) by
      field_simp] at h
    linarith [add_one_le_exp (-p)]
  have hNT : T / (2 * (q : ℝ) ^ n) ≤ N := by
    rw [mul_comm, ← div_div]
    exact_mod_cast (Nat.div_two_lt_floor (a := (T : ℝ) / q ^ n)
      ((one_le_div (pow_pos hq0' n)).2 (by linarith [NNReal.coe_pos.2 hT]))).le
  -- The `N` standardized increments are independent standard Gaussians.
  have hgrid : StrictMono fun j : Fin (N + 1) ↦ (j : ℝ≥0) * q ^ n := fun i j hij ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (pow_pos hq0 n)
  have hlaw :=
    (hB.hasLaw_normalizedBrownianIncrements hgrid).measure_forall_le_of_pi_gaussianReal_zero_one
      (a * √(2 * (n * ℓ)))
  rw [Fintype.card_fin, ← ofReal_cdf, ← ENNReal.ofReal_pow (cdf_nonneg _ _)] at hlaw
  have hNp : 0 < N * p :=
    mul_pos ((by positivity : (0 : ℝ) < T / (2 * (q : ℝ) ^ n)).trans_le hNT) (by positivity)
  calc _ ≤ cdf (gaussianReal 0 1) (a * √(2 * (n * ℓ))) ^ N :=
        ENNReal.toReal_le_of_le_ofReal (pow_nonneg (cdf_nonneg _ _) _)
          ((measure_mono (by intro ω hω i; exact (hω i).le)).trans_eq hlaw)
    _ ≤ exp (-p) ^ N := pow_le_pow_left₀ (cdf_nonneg _ _) hcdf _
    _ = (exp (N * p))⁻¹ := by rw [← exp_natCast_mul, ← exp_neg, mul_neg]
    _ ≤ (N * p)⁻¹ := inv_anti₀ hNp (by linarith [add_one_le_exp (N * p)])
    _ ≤ (T / (2 * (q : ℝ) ^ n) * p)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    _ = _ := by
      rw [← exp_natCast_mul, hqn,
        show (n : ℝ) * -((1 - a ^ 2 / q') * ℓ) = -(n * ℓ) - -(a ^ 2 / q' * (n * ℓ)) by ring,
        exp_sub, hp_def]
      field_simp

/-- **Lower bound at geometric lags.** Let `0 < q < 1`, `a > 0` and `a² < q' < 1`. Almost surely,
for all large `n`, some increment of a pre-Brownian motion over a lag at most `q ^ n` inside
`[0, T]` is at least `a √(2 q ^ n log (1 / q ^ n))`. -/
private theorem ae_eventually_exists_le_abs_sub_pow (hB : IsPreBrownianReal B P) {T q : ℝ≥0}
    (hT : 0 < T) {a q' : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hq'1 : q' < 1)
    (haq' : a ^ 2 < q') :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ (q : ℝ) ^ n ∧
      a * √(2 * (q : ℝ) ^ n * log (1 / (q : ℝ) ^ n)) ≤ |B t ω - B s ω| := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hq0' : (0 : ℝ) < q := hq0
  have hq'0 : 0 < q' := (pow_pos ha 2).trans haq'
  set ℓ := log (1 / (q : ℝ)) with hℓ_def
  have hℓ : 0 < ℓ := log_pos (one_lt_one_div hq0' hq1)
  have hγ : a ^ 2 / q' < 1 := (div_lt_one hq'0).2 haq'
  have hsum : Summable fun n : ℕ ↦ 2 * √(2 * π) / T * exp (-((1 - a ^ 2 / q') * ℓ)) ^ n :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by nlinarith))).mul_left _
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le hsum
    (eventually_measureReal_forall_lt_le hB hT hq0 hq1 ha hq'0 hq'1)]
    with ω hω
  filter_upwards [hω] with n hn
  simp only [not_forall, not_lt] at hn
  obtain ⟨i, hi⟩ := hn
  obtain ⟨s, t, hs, ht, hst, hle⟩ := exists_le_abs_sub_of_le_normalizedBrownianIncrements
    (pow_pos hq0 n) ((le_div_iff₀ (pow_pos hq0 n)).1 (Nat.floor_le (by positivity))) hi
  push_cast at hst hle
  refine ⟨s, t, hs, ht, hst, le_trans (le_of_eq ?_) hle⟩
  rw [← one_div_pow, log_pow, ← hℓ_def, mul_assoc a, ← sqrt_mul (by positivity)]
  congr 2
  ring

/-- **Lower bound for one constant.** For `0 < c < 1`, almost surely, eventually as `h ↓ 0`, some
increment of a pre-Brownian motion over a lag at most `h` inside `[0, T]` is at least
`c √(2 h log (1 / h))`. -/
private theorem ae_eventually_exists_mul_le_abs_sub_of_pos (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    (hT : 0 < T) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      c * √(2 * h * log (1 / h)) ≤ |B t ω - B s ω| := by
  -- Take `q = c`, `a = √c` and `q' = (1 + c) / 2`.
  set q : ℝ≥0 := Real.toNNReal c
  have hq : (q : ℝ) = c := Real.coe_toNNReal _ hc0.le
  have hq0 : 0 < q := by rw [← NNReal.coe_pos, hq]; exact hc0
  have hq1 : q < 1 := by rw [← NNReal.coe_lt_coe, hq, NNReal.coe_one]; exact hc1
  filter_upwards [hB.ae_eventually_exists_le_abs_sub_pow hT (a := √c) (q' := (1 + c) / 2) hq0 hq1
    (sqrt_pos.2 hc0) (by linarith) (by rw [sq_sqrt hc0.le]; linarith)] with ω hω
  filter_upwards [eventually_exists_le_abs_sub_of_pow (sqrt_nonneg c) hq0 hq1 hω] with h hh
  rwa [hq, mul_self_sqrt hc0.le] at hh

/-- **Lower half of Lévy's modulus.** Almost surely, for every `c < 1`, eventually as `h ↓ 0`, some
increment of a pre-Brownian motion over a lag at most `h` inside `[0, T]`, `T > 0`, is at least
`c √(2 h log (1 / h))`. -/
theorem ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∀ c < 1, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      c * √(2 * h * log (1 / h)) ≤ |B t ω - B s ω| := by
  filter_upwards [ae_forall_pos_of_forall_mem_Ioo
    (p := fun ω ε ↦ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      (1 - ε) * √(2 * h * log (1 / h)) ≤ |B t ω - B s ω|)
    (fun _ _ _ hεε' hp ↦ hp.mono fun _ ⟨s, t, hs, ht, hst, hle⟩ ↦
      ⟨s, t, hs, ht, hst, le_trans (by gcongr) hle⟩)
    (fun _ hε ↦ hB.ae_eventually_exists_mul_le_abs_sub_of_pos hT (by linarith [hε.2])
      (by linarith [hε.1]))] with ω hω c hc
  rw [← sub_sub_cancel 1 c]
  exact hω (1 - c) (sub_pos.2 hc)

end IsPreBrownianReal

/-! ### Lévy's exact uniform modulus -/

namespace IsBrownianReal

/-- A path whose increments over lags at most `h` inside `[0, T]` eventually stay below
`c √(2 h log (1 / h))` for every `c > 1`, and eventually exceed it somewhere for every `c < 1`,
has `sup {|x t - x s| : s, t ≤ T, |s - t| ≤ h} / √(2 h log (1 / h)) → 1` as `h ↓ 0`. -/
private theorem tendsto_sSup_abs_sub_div_of_eventually {x : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hup : ∀ c > 1, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s t : ℝ≥0, s ≤ T → t ≤ T → dist s t ≤ h →
      |x t - x s| ≤ c * √(2 * h * log (1 / h)))
    (hlow : ∀ c < 1, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      c * √(2 * h * log (1 / h)) ≤ |x t - x s|) :
    Tendsto (fun h : ℝ ↦ sSup {a : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      a = |x t - x s|} / √(2 * h * log (1 / h))) (𝓝[>] 0) (𝓝 1) := by
  have hsup_le {c : ℝ} (hc : 1 < c) : ∀ᶠ h in 𝓝[>] (0 : ℝ), sSup {a : ℝ | ∃ s t : ℝ≥0,
      s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧ a = |x t - x s|} ≤ c * √(2 * h * log (1 / h)) := by
    filter_upwards [hup c hc, self_mem_nhdsWithin] with h hh (h0 : 0 < h)
    refine csSup_le
      ⟨0, 0, 0, by positivity, by positivity, by rw [dist_self]; exact h0.le, by simp⟩ ?_
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    exact hh s t hs ht hst
  have hle_sup {c : ℝ} (hc : c < 1) : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * √(2 * h * log (1 / h)) ≤
      sSup {a : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧ a = |x t - x s|} := by
    filter_upwards [hlow c hc, hup 2 one_lt_two] with h ⟨s, t, hs, ht, hst, hle⟩ hh
    refine hle.trans (le_csSup ⟨2 * √(2 * h * log (1 / h)), ?_⟩ ⟨s, t, hs, ht, hst, rfl⟩)
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    exact hh s t hs ht hst
  have hg : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < √(2 * h * log (1 / h)) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with h ⟨h0, h1⟩
    exact sqrt_two_mul_log_one_div_pos h0 h1
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, hbc, hc1⟩ := exists_between hb
    filter_upwards [hle_sup hc1, hg] with h hh hgh
    rw [lt_div_iff₀ hgh]
    nlinarith
  · obtain ⟨c, hc1, hcb⟩ := exists_between hb
    filter_upwards [hsup_le hc1, hg] with h hh hgh
    rw [div_lt_iff₀ hgh]
    nlinarith

/-- **Lévy's exact uniform modulus of continuity.** For a standard real Brownian motion and a
horizon `T > 0`, almost surely
`sup {|B t - B s| : s, t ≤ T, |s - t| ≤ h} / √(2 h log (1 / h)) → 1` as `h ↓ 0`. -/
theorem ae_tendsto_sSup_abs_sub_div_sqrt_mul_log (hB : IsBrownianReal B P) {T : ℝ≥0}
    (hT : 0 < T) :
    ∀ᵐ ω ∂P, Tendsto (fun h : ℝ ↦ sSup {a : ℝ | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ h ∧
      a = |B t ω - B s ω|} / √(2 * h * log (1 / h))) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [hB.ae_eventually_abs_sub_le_mul_sqrt_mul_log T,
    hB.toIsPreBrownianReal.ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub hT] with ω hup hlow
  exact tendsto_sSup_abs_sub_div_of_eventually hup hlow

end IsBrownianReal

end ProbabilityTheory
