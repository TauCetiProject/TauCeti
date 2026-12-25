/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# The decade recursion for subcritical Boolean percolation

A renormalisation inequality for crossing or percolation probabilities in the Poisson Boolean model
relates a rescaled probability `f α` at scale `α ≥ 10` to its square at scale `α / 10` plus a tail
contribution `g α`:

`f α ≤ f (α / 10) ^ 2 + g α`.

When `f` is nonnegative on `[1, ∞)`, satisfies `f ≤ 1 / 2` on the initial decade `[1, 10)`, and
`g ≤ 1 / 4` on `[10, ∞)`, induction over decades keeps `f ≤ 1 / 2` everywhere on `[1, ∞)`. The
quadratic term then drops below a linear halving step `f (α / 10) / 2`, so `g α → 0` forces
`f α → 0`, and for every base scale `β > 0` and weight `ρ : ℝ`, summability of
`ρ ^ n * g (10 ^ n * β)` implies summability of `ρ ^ n * f (10 ^ n * β)`.

We develop the argument in three stages:

1. Linear contraction recursions `c (n + 1) ≤ q * c n + e (n + 1)` with `q < 1`, yielding
   quantitative geometric decay, convergence to zero, partial-sum bounds, and summability.
2. Discrete quadratic recursions `a (n + 1) ≤ a n ^ 2 + b (n + 1)` on `ℕ → ℝ`, including
   arbitrarily weighted summability `∑ ρ ^ n * a n`.
3. Continuous scale recursions for an arbitrary scale factor `s > 1`, specialized at `s = 10` to
   the decade recursion.

## Main results

* `TauCeti.Probability.Percolation.Boolean.contract_iterate_le`,
  `TauCeti.Probability.Percolation.Boolean.tendsto_zero_of_contract`,
  `TauCeti.Probability.Percolation.Boolean.sum_range_le_of_contract`,
  `TauCeti.Probability.Percolation.Boolean.summable_of_contract`,
  `TauCeti.Probability.Percolation.Boolean.summable_of_halving`: geometric decay, convergence to
  zero, partial-sum bounds, and summability for sequences satisfying an eventual linear
  contraction inequality.
* `TauCeti.Probability.Percolation.Boolean.seq_le_half`,
  `TauCeti.Probability.Percolation.Boolean.seq_half_step`,
  `TauCeti.Probability.Percolation.Boolean.seq_tendsto_zero_of_sq`,
  `TauCeti.Probability.Percolation.Boolean.seq_summable_of_sq`: the discrete quadratic recursion.
* `TauCeti.Probability.Percolation.Boolean.scale_le_half`,
  `TauCeti.Probability.Percolation.Boolean.scale_half_step`,
  `TauCeti.Probability.Percolation.Boolean.scale_decay_le`,
  `TauCeti.Probability.Percolation.Boolean.tendsto_zero_of_scale_recursion`,
  `TauCeti.Probability.Percolation.Boolean.summable_of_scale_recursion`: the scale recursion for
  any scale factor `s > 1`.
* `TauCeti.Probability.Percolation.Boolean.decade_le_half`,
  `TauCeti.Probability.Percolation.Boolean.half_step`,
  `TauCeti.Probability.Percolation.Boolean.decade_recursion`: specialization to `s = 10`.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220, Lemma 3.7.
* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017), Lemma 13.
-/

public section

open Filter Set Topology

namespace TauCeti.Probability.Percolation.Boolean

/-! ### Linear contraction recursions -/

/-- Quantitative iteration of a linear contraction `a (M + k + 1) ≤ q * a (M + k) + b (M + k + 1)`
with `0 ≤ q < 1` and forcing terms bounded above by `δ ≥ 0`. -/
theorem contract_iterate_le {a b : ℕ → ℝ} {q δ : ℝ} {M : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hab : ∀ k, a (M + k + 1) ≤ q * a (M + k) + b (M + k + 1))
    (hb : ∀ k, b (M + k + 1) ≤ δ) (k : ℕ) :
    a (M + k) ≤ q ^ k * a M + δ / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction k with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    linarith [div_nonneg hδ h1q.le]
  | succ k ih =>
    have hstep : a (M + (k + 1)) ≤ q * a (M + k) + δ := by
      have h1 := hab k
      have h2 := hb k
      rw [show M + (k + 1) = M + k + 1 by omega]
      linarith
    have hmul : q * a (M + k) ≤ q * (q ^ k * a M + δ / (1 - q)) :=
      mul_le_mul_of_nonneg_left ih hq0
    have halg : q * (q ^ k * a M + δ / (1 - q)) + δ = q ^ (k + 1) * a M + δ / (1 - q) := by
      rw [pow_succ']
      field_simp [h1q.ne']
      ring
    linarith

/-- Nonnegative case of `tendsto_zero_of_contract` for a contraction factor `0 ≤ q < 1`. -/
private theorem tendsto_zero_of_contract_nonneg {a b : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (ha0 : ∀ n, N ≤ n → 0 ≤ a n)
    (hab : ∀ n, N ≤ n → a (n + 1) ≤ q * a n + b (n + 1))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set δ : ℝ := (1 - q) * (ε / 2) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hb) δ hδ
  set M : ℕ := max N M₀
  have hMN : N ≤ M := le_max_left N M₀
  have hMM₀ : M₀ ≤ M := le_max_right N M₀
  have hiter : ∀ k : ℕ, a (M + k) ≤ q ^ k * a M + ε / 2 := by
    intro k
    have h := contract_iterate_le hq0 hq1 hδ.le (fun j ↦ hab (M + j) (by omega)) (fun j ↦ by
      have hb' := hM₀ (M + j + 1) (by omega)
      rw [Real.dist_eq, sub_zero] at hb'
      exact (abs_lt.mp hb').right.le) k
    have hdiv : δ / (1 - q) = ε / 2 := by rw [hδ_def]; field_simp [h1q.ne']
    linarith
  have hεM : 0 < ε / (2 * (a M + 1)) := by
    have : 0 ≤ a M := ha0 M hMN
    positivity
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hεM hq1
  refine ⟨M + k₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 _ (by omega)),
    show M + k₀ + k = M + (k₀ + k) by omega]
  have hpow : q ^ (k₀ + k) ≤ q ^ k₀ := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_right k₀ k)
  have hqa : q ^ (k₀ + k) * a M < ε / 2 := by
    have hpos : 0 < a M + 1 := by linarith [ha0 M hMN]
    have h1 : q ^ (k₀ + k) * a M ≤ q ^ k₀ * (a M + 1) := by
      nlinarith [pow_nonneg hq0 k₀, ha0 M hMN]
    have h2 : q ^ k₀ * (a M + 1) < ε / 2 := by
      have := mul_lt_mul_of_pos_right hk₀ hpos
      rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hpos.ne'] at this
    linarith
  linarith [hiter (k₀ + k)]

/-- A sequence that is eventually nonnegative and satisfies an eventual linear contraction
`a (n + 1) ≤ q * a n + b (n + 1)` with `q < 1` and `b → 0` tends to `0`. -/
theorem tendsto_zero_of_contract {a b : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq : q < 1) (ha0 : ∀ n, N ≤ n → 0 ≤ a n)
    (hab : ∀ n, N ≤ n → a (n + 1) ≤ q * a n + b (n + 1))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_zero_of_contract_nonneg (le_max_right q 0) (max_lt hq zero_lt_one) ha0
    (fun n hn ↦ (hab n hn).trans (by
      gcongr
      · exact ha0 n hn
      · exact le_max_left q 0))
    hb

/-- Partial-sum bound for a nonnegative sequence satisfying a linear contraction
`c (n + 1) ≤ q * c n + e (n + 1)` from index `N` onwards. -/
private theorem sum_range_le_of_contract_nonneg {c e : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : ∀ n, N ≤ n → 0 ≤ c n) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ q * c n + e (n + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, c (k + N) ≤ (c N + ∑' k, |e (k + N + 1)|) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hs : Summable fun k ↦ |e (k + N + 1)| := by
    simpa only [add_assoc] using (summable_nat_add_iff (N + 1)).mpr he.abs
  have htsum0 : 0 ≤ ∑' k, |e (k + N + 1)| := tsum_nonneg fun _ ↦ abs_nonneg _
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (add_nonneg (hc N le_rfl) htsum0) h1q.le
  · have hsplit : ∑ k ∈ Finset.range (K + 1), c (k + N) =
        ∑ k ∈ Finset.range K, c (k + 1 + N) + c N := by
      rw [Finset.sum_range_succ', zero_add]
    have hstep : ∑ k ∈ Finset.range K, c (k + 1 + N) ≤
        q * ∑ k ∈ Finset.range K, c (k + N) + ∑ k ∈ Finset.range K, |e (k + N + 1)| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := h (k + N) (Nat.le_add_left N k)
      have h2 : e (k + N + 1) ≤ |e (k + N + 1)| := le_abs_self _
      rw [show k + 1 + N = k + N + 1 by omega]
      linarith
    have hsub : ∑ k ∈ Finset.range K, c (k + N) ≤ ∑ k ∈ Finset.range (K + 1), c (k + N) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ K))
        fun k _ _ ↦ hc (k + N) (Nat.le_add_left N k)
    have hqsub : q * ∑ k ∈ Finset.range K, c (k + N) ≤
        q * ∑ k ∈ Finset.range (K + 1), c (k + N) :=
      mul_le_mul_of_nonneg_left hsub hq0
    have hE : ∑ k ∈ Finset.range K, |e (k + N + 1)| ≤ ∑' k, |e (k + N + 1)| :=
      hs.sum_le_tsum (Finset.range K) fun _ _ ↦ abs_nonneg _
    rw [le_div_iff₀ h1q]
    nlinarith

/-- Quantitative partial-sum bound for a linear contraction `c (n + 1) ≤ q * c n + e (n + 1)`
with `0 ≤ q < 1`, `0 ≤ c N`, and summable `e`. -/
theorem sum_range_le_of_contract {c e : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hcN : 0 ≤ c N) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ q * c n + e (n + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, c (k + N) ≤ (c N + ∑' k, |e (k + N + 1)|) / (1 - q) := by
  let c' : ℕ → ℝ := fun n ↦ max (c n) 0
  have hc' : ∀ n, N ≤ n → 0 ≤ c' n := fun n _ ↦ le_max_right (c n) 0
  have hstep' : ∀ n, N ≤ n → c' (n + 1) ≤ q * c' n + |e (n + 1)| := by
    intro n hn
    apply max_le
    · calc c (n + 1) ≤ q * c n + e (n + 1) := h n hn
        _ ≤ q * c' n + |e (n + 1)| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left (c n) 0) hq0) (le_abs_self _)
    · exact add_nonneg (mul_nonneg hq0 (le_max_right (c n) 0)) (abs_nonneg _)
  have hbound := sum_range_le_of_contract_nonneg hq0 hq1 hc' he.abs hstep' K
  have hc'N : c' N = c N := max_eq_left hcN
  simp only [abs_abs, hc'N] at hbound
  exact (Finset.sum_le_sum fun k _ ↦ le_max_left (c (k + N)) 0).trans hbound

/-- An eventually nonnegative sequence satisfying `c (n + 1) ≤ q * c n + e (n + 1)` from index `N`
onwards, with `q < 1` and summable `e`, is summable. -/
theorem summable_of_contract {c e : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hq : q < 1) (hc : ∀ n, N ≤ n → 0 ≤ c n) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ q * c n + e (n + 1)) :
    Summable c := by
  rw [← summable_nat_add_iff N]
  have hstep : ∀ n, N ≤ n → c (n + 1) ≤ max q 0 * c n + e (n + 1) := fun n hn ↦
    (h n hn).trans (by
      gcongr
      · exact hc n hn
      · exact le_max_left q 0)
  exact summable_of_sum_range_le (fun k ↦ hc (k + N) (Nat.le_add_left N k))
    (sum_range_le_of_contract (le_max_right q 0) (max_lt hq zero_lt_one) (hc N le_rfl) he hstep)

/-- An eventually nonnegative sequence with `c (n + 1) ≤ c n / 2 + e (n + 1)` from index `N`
onwards, for a summable `e`, is summable. -/
theorem summable_of_halving {c e : ℕ → ℝ} {N : ℕ}
    (hc : ∀ n, N ≤ n → 0 ≤ c n) (he : Summable e)
    (h : ∀ n, N ≤ n → c (n + 1) ≤ c n / 2 + e (n + 1)) :
    Summable c :=
  summable_of_contract (q := 1 / 2) (by norm_num) hc he fun n hn ↦ by
    have := h n hn
    linarith

/-! ### Discrete quadratic recursions -/

/-- Under the discrete quadratic recursion `a (n + 1) ≤ a n ^ 2 + b (n + 1)` with `a ≥ 0`,
`a 0 ≤ 1 / 2`, and `b (n + 1) ≤ 1 / 4`, we have `a n ≤ 1 / 2` for all `n`. -/
theorem seq_le_half {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (n : ℕ) :
    a n ≤ 1 / 2 := by
  induction n with
  | zero => exact ha1
  | succ n ih =>
    have h0 := ha0 n
    have hr := hrec n
    have hb' := hb n
    nlinarith

/-- Under the discrete quadratic recursion, every step satisfies the linear halving bound
`a (n + 1) ≤ a n / 2 + b (n + 1)`. -/
theorem seq_half_step {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (n : ℕ) :
    a (n + 1) ≤ a n / 2 + b (n + 1) := by
  have h0 := ha0 n
  have h1 := seq_le_half ha0 ha1 hb hrec n
  have hr := hrec n
  nlinarith

/-- Under the discrete quadratic recursion, `b → 0` implies `a → 0`. -/
theorem seq_tendsto_zero_of_sq {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1))
    (hb0 : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_zero_of_contract (q := 1 / 2) (N := 0) (by norm_num) (fun n _ ↦ ha0 n)
    (fun n _ ↦ by linarith [seq_half_step ha0 ha1 hb hrec n]) hb0

/-- Auxiliary cutoff for weighted summability: if `∑ |ρ| ^ n * |b n|` converges, then eventually
`|ρ| * a n ≤ 1 / 2`. -/
private theorem exists_abs_mul_le_half_of_sq {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (ha1 : a 0 ≤ 1 / 2) (hb : ∀ n, b (n + 1) ≤ 1 / 4)
    (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (ρ : ℝ)
    (hsum : Summable fun n : ℕ ↦ |ρ| ^ n * |b n|) :
    ∃ N : ℕ, ∀ n, N ≤ n → |ρ| * a n ≤ 1 / 2 := by
  by_cases hρ1 : |ρ| ≤ 1
  · exact ⟨0, fun n _ ↦ by nlinarith [ha0 n, seq_le_half ha0 ha1 hb hrec n]⟩
  · push Not at hρ1
    have hbt : Tendsto (fun n ↦ |b n|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ abs_nonneg (b n)) (fun n ↦ ?_) hsum.tendsto_atTop_zero
      exact le_mul_of_one_le_left (abs_nonneg (b n)) (one_le_pow₀ hρ1.le)
    have hat : Tendsto a atTop (𝓝 0) :=
      tendsto_zero_of_contract (q := 1 / 2) (N := 0) (by norm_num) (fun n _ ↦ ha0 n)
        (fun n _ ↦ by linarith [seq_half_step ha0 ha1 hb hrec n, le_abs_self (b (n + 1))]) hbt
    have hρ0 : 0 < |ρ| := by linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hat) (1 / (2 * |ρ|)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] at h
    calc |ρ| * a n ≤ |ρ| * (1 / (2 * |ρ|)) := by nlinarith
      _ = 1 / 2 := by field_simp [hρ0.ne']

/-- Under the discrete quadratic recursion, for every real weight `ρ`, summability of
`ρ ^ n * b n` implies summability of `ρ ^ n * a n`. -/
theorem seq_summable_of_sq {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : a 0 ≤ 1 / 2)
    (hb : ∀ n, b (n + 1) ≤ 1 / 4) (hrec : ∀ n, a (n + 1) ≤ a n ^ 2 + b (n + 1)) (ρ : ℝ)
    (hsum : Summable fun n : ℕ ↦ ρ ^ n * b n) :
    Summable fun n : ℕ ↦ ρ ^ n * a n := by
  have hsum_abs : Summable fun n : ℕ ↦ |ρ| ^ n * |b n| := by
    simpa only [abs_mul, abs_pow] using hsum.abs
  obtain ⟨N, hN⟩ := exists_abs_mul_le_half_of_sq ha0 ha1 hb hrec ρ hsum_abs
  have hhalv : Summable fun n : ℕ ↦ |ρ| ^ n * a n := by
    refine summable_of_halving (N := N) (fun n _ ↦ mul_nonneg (pow_nonneg (abs_nonneg ρ) n) (ha0 n))
      hsum_abs fun n hn ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left ((hrec n).trans (add_le_add le_rfl (le_abs_self _)))
      (pow_nonneg (abs_nonneg ρ) (n + 1))
    have h2 : |ρ| ^ (n + 1) * a n ^ 2 = (|ρ| ^ n * a n) * (|ρ| * a n) := by ring
    have h3 : (|ρ| ^ n * a n) * (|ρ| * a n) ≤ (|ρ| ^ n * a n) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (hN n hn) (mul_nonneg (pow_nonneg (abs_nonneg ρ) n) (ha0 n))
    rw [mul_add, h2] at h1
    linarith
  refine Summable.of_abs ?_
  simpa only [abs_mul, abs_pow, abs_of_nonneg (ha0 _)] using hhalv

/-! ### Continuous scale recursions -/

/-- Under the scale recursion with factor `s > 1`, `f` stays bounded by `1 / 2` on `[1, ∞)`. -/
theorem scale_le_half {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α) :
    ∀ α, 1 ≤ α → f α ≤ 1 / 2 := by
  have hs0 : 0 < s := by linarith
  have key : ∀ n : ℕ, ∀ α, 1 ≤ α → α < s ^ (n + 1) → f α ≤ 1 / 2 := by
    intro n
    induction n with
    | zero =>
      intro α h1 h2
      exact hf1 α ⟨h1, by simpa only [zero_add, pow_one] using h2⟩
    | succ n ih =>
      intro α h1 h2
      by_cases hlt : α < s
      · exact hf1 α ⟨h1, hlt⟩
      · push Not at hlt
        have hA : 1 ≤ α / s := (le_div_iff₀ hs0).mpr (by linarith)
        have hB : α / s < s ^ (n + 1) := (div_lt_iff₀ hs0).mpr (by
          calc α < s ^ (n + 1 + 1) := h2
            _ = s ^ (n + 1) * s := by ring)
        have h0 := hf0 (α / s) hA
        have hh := ih (α / s) hA hB
        have hr := hrec α hlt
        have hg' := hg α hlt
        nlinarith
  intro α h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt α hs
  refine key n α h1 (hn.trans_le ?_)
  exact pow_le_pow_right₀ hs.le (Nat.le_succ n)

/-- Under the scale recursion with factor `s > 1`, every `α ≥ s` satisfies the linear halving
inequality `f α ≤ f (α / s) / 2 + g α`. -/
theorem scale_half_step {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α) :
    ∀ α, s ≤ α → f α ≤ f (α / s) / 2 + g α := by
  intro α hα
  have hs0 : 0 < s := by linarith
  have hA : 1 ≤ α / s := (le_div_iff₀ hs0).mpr (by linarith)
  have h0 := hf0 (α / s) hA
  have h1 := scale_le_half hs hf0 hf1 hg hrec (α / s) hA
  have hr := hrec α hα
  nlinarith

/-- Quantitative decay bound for the scale recursion: if `g ≤ δ` on `[T, ∞)` with `1 ≤ T` and
`0 ≤ δ`, then `f α ≤ (1 / 2) ^ (n + 1) + 2 * δ` whenever `T * s ^ n ≤ α`. -/
theorem scale_decay_le {s T δ : ℝ} (hs : 1 < s) (hT : 1 ≤ T) (hδ : 0 ≤ δ) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    (hgδ : ∀ α, T ≤ α → g α ≤ δ) (n : ℕ) {α : ℝ} (hα : T * s ^ n ≤ α) :
    f α ≤ (1 / 2) ^ (n + 1) + 2 * δ := by
  have hs0 : 0 < s := by linarith
  induction n generalizing α with
  | zero =>
    have h1 : 1 ≤ α := hT.trans (by simpa only [pow_zero, mul_one] using hα)
    have hle := scale_le_half hs hf0 hf1 hg hrec α h1
    simp only [zero_add, pow_one]
    linarith
  | succ n ih =>
    have hTs : (1 : ℝ) ≤ T * s ^ n := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ hs.le)
    have hαs : s ≤ α := by
      have : T * s ^ (n + 1) = T * s ^ n * s := by ring
      nlinarith
    have h1 := scale_half_step hs hf0 hf1 hg hrec α hαs
    have h2 := ih (α := α / s) ((le_div_iff₀ hs0).mpr (by
      calc T * s ^ n * s = T * s ^ (n + 1) := by ring
        _ ≤ α := hα))
    have hTα : T ≤ α := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs.le)).trans hα
    have h3 := hgδ α hTα
    rw [pow_succ]
    linarith

/-- Under the scale recursion with factor `s > 1`, `g α → 0` as `α → ∞` implies `f α → 0`. -/
theorem tendsto_zero_of_scale_recursion {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    (hg0 : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hg0) (ε / 4) (by positivity)
  set T : ℝ := max T₀ 1
  have hT1 : 1 ≤ T := le_max_right T₀ 1
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 1
  have hgδ : ∀ α, T ≤ α → g α ≤ ε / 4 := fun α hα ↦ by
    have h := hT₀ α (hTT₀.trans hα)
    rw [Real.dist_eq, sub_zero] at h
    exact (abs_lt.mp h).right.le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨T * s ^ n, fun α hα ↦ ?_⟩
  have h1 : 1 ≤ α :=
    hT1.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hs.le)).trans hα)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 α h1)]
  have hdec := scale_decay_le hs hT1 (by positivity) hf0 hf1 hg hrec hgδ n hα
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  linarith

/-- Under the scale recursion with factor `s > 1`, for every base scale `β > 0` and real weight
`ρ`, summability of `ρ ^ n * g (s ^ n * β)` implies summability of `ρ ^ n * f (s ^ n * β)`. -/
theorem summable_of_scale_recursion {s : ℝ} (hs : 1 < s) {f g : ℝ → ℝ}
    (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α) (hf1 : ∀ α ∈ Ico (1 : ℝ) s, f α ≤ 1 / 2)
    (hg : ∀ α, s ≤ α → g α ≤ 1 / 4) (hrec : ∀ α, s ≤ α → f α ≤ f (α / s) ^ 2 + g α)
    {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (hsum : Summable fun n : ℕ ↦ ρ ^ n * g (s ^ n * β)) :
    Summable fun n : ℕ ↦ ρ ^ n * f (s ^ n * β) := by
  by_cases hρ0 : ρ = 0
  · subst hρ0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa only [Finset.mem_singleton] using hn
    simp [zero_pow hn0]
  · have hs0 : 0 < s := by linarith
    obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt β⁻¹ hs
    set β' : ℝ := s ^ N₀ * β with hβ'_def
    have hβ'1 : 1 ≤ β' := by
      have := (inv_lt_iff_one_lt_mul₀ hβ).mp hN₀
      linarith
    have h1n : ∀ n : ℕ, 1 ≤ s ^ n * β' := fun n ↦
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.le) hβ'1
    have hsn : ∀ n : ℕ, s ≤ s ^ (n + 1) * β' := fun n ↦ by
      have : s ^ (n + 1) * β' = s * (s ^ n * β') := by ring
      nlinarith [h1n n]
    have hshift_g : Summable fun n : ℕ ↦ ρ ^ n * g (s ^ n * β') := by
      have h1 : Summable fun n : ℕ ↦ ρ ^ N₀ * (ρ ^ n * g (s ^ n * β')) := by
        simpa only [pow_add, mul_assoc, hβ'_def, mul_left_comm] using
          (summable_nat_add_iff N₀).mpr hsum
      have h2 := h1.mul_left (ρ ^ N₀)⁻¹
      simpa only [inv_mul_cancel_left₀ (pow_ne_zero N₀ hρ0)] using h2
    have hshift_f : Summable fun n : ℕ ↦ ρ ^ n * f (s ^ n * β') := by
      refine seq_summable_of_sq (fun n ↦ hf0 _ (h1n n))
        (by simpa only [pow_zero, one_mul] using scale_le_half hs hf0 hf1 hg hrec β' hβ'1)
        (fun n ↦ hg _ (hsn n)) (fun n ↦ ?_) ρ hshift_g
      have hdiv : s ^ (n + 1) * β' / s = s ^ n * β' := by
        rw [pow_succ, mul_right_comm, mul_div_cancel_right₀ _ hs0.ne']
      simpa only [hdiv] using hrec _ (hsn n)
    rw [← summable_nat_add_iff N₀]
    simpa only [pow_add, mul_assoc, hβ'_def, mul_left_comm] using hshift_f.mul_left (ρ ^ N₀)

/-! ### The decade recursion -/

/-- Under the hypotheses of the decade recursion, `f α ≤ 1 / 2` for every `α ≥ 1`. -/
theorem decade_le_half {f g : ℝ → ℝ} (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α)
    (hf1 : ∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) (hg : ∀ α, 10 ≤ α → g α ≤ 1 / 4)
    (hrec : ∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) :
    ∀ α, 1 ≤ α → f α ≤ 1 / 2 :=
  scale_le_half (by norm_num) hf0 hf1 hg hrec

/-- Under the hypotheses of the decade recursion, `f α ≤ f (α / 10) / 2 + g α` for every
`α ≥ 10`. -/
theorem half_step {f g : ℝ → ℝ} (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α)
    (hf1 : ∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) (hg : ∀ α, 10 ≤ α → g α ≤ 1 / 4)
    (hrec : ∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) :
    ∀ α, 10 ≤ α → f α ≤ f (α / 10) / 2 + g α :=
  scale_half_step (by norm_num) hf0 hf1 hg hrec

/-- **The decade recursion.** Let `f ≥ 0` on `[1, ∞)` with `f ≤ 1 / 2` on `[1, 10)`, and let
`g α ≤ 1 / 4` and `f α ≤ f (α / 10) ^ 2 + g α` for `α ≥ 10`. Then `g α → 0` implies `f α → 0`,
and for every `β > 0` and real weight `ρ`, summability of `ρ ^ n * g (10 ^ n * β)` implies
summability of `ρ ^ n * f (10 ^ n * β)`. -/
theorem decade_recursion {f g : ℝ → ℝ} (hf0 : ∀ α, 1 ≤ α → 0 ≤ f α)
    (hf1 : ∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) (hg : ∀ α, 10 ≤ α → g α ≤ 1 / 4)
    (hrec : ∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) :
    (Tendsto g atTop (𝓝 0) → Tendsto f atTop (𝓝 0)) ∧
      ∀ {β : ℝ}, 0 < β → ∀ ρ : ℝ,
        Summable (fun n : ℕ ↦ ρ ^ n * g (10 ^ n * β)) →
          Summable (fun n : ℕ ↦ ρ ^ n * f (10 ^ n * β)) :=
  ⟨tendsto_zero_of_scale_recursion (by norm_num) hf0 hf1 hg hrec,
    fun hβ ρ ↦ summable_of_scale_recursion (by norm_num) hf0 hf1 hg hrec hβ ρ⟩

/-! ### Sharpness and negative controls -/

/-- Auxiliary identity for the blow-up negative control: dividing by `10` lowers `Nat.clog 10 ⌈α⌉₊`
by `1` for every `α > 10`. -/
private theorem clog_ten_ceil_eq_succ {α : ℝ} (hα : 10 < α) :
    Nat.clog 10 ⌈α⌉₊ = Nat.clog 10 ⌈α / 10⌉₊ + 1 := by
  have hge1 : 1 ≤ Nat.clog 10 ⌈α⌉₊ := by
    have h0 : 0 < Nat.clog 10 ⌈α⌉₊ := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num), pow_zero]
      exact Nat.lt_ceil.mpr (by norm_num; linarith)
    omega
  refine le_antisymm ?_ ?_
  · rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le]
    have h1 : α / 10 ≤ (10 : ℝ) ^ Nat.clog 10 ⌈α / 10⌉₊ :=
      (Nat.le_ceil (α / 10)).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 10) _)
    have h2 : α ≤ (10 : ℝ) ^ (Nat.clog 10 ⌈α / 10⌉₊ + 1) := by
      rw [pow_succ]; linarith
    exact_mod_cast h2
  · by_contra hlt
    push Not at hlt
    have hle : Nat.clog 10 ⌈α⌉₊ - 1 < Nat.clog 10 ⌈α / 10⌉₊ := by omega
    have hpow : (10 : ℝ) ^ (Nat.clog 10 ⌈α⌉₊ - 1) < α / 10 := by
      have h1 := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hle
      simpa using Nat.lt_ceil.mp h1
    have htop : α ≤ (10 : ℝ) ^ Nat.clog 10 ⌈α⌉₊ :=
      (Nat.le_ceil α).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 10) ⌈α⌉₊)
    have hpow' : (10 : ℝ) ^ Nat.clog 10 ⌈α⌉₊ = (10 : ℝ) ^ (Nat.clog 10 ⌈α⌉₊ - 1) * 10 := by
      rw [← pow_succ, Nat.sub_add_cancel hge1]
    linarith

/-- Negative control for `f ≤ 1 / 2`: taking `f = 2` on `[1, 10]` and `g = 0` yields the exact
recursion solution `f (10 ^ n) = 2 ^ (2 ^ (n - 1))` for `n ≥ 1`, with `f (10 ^ 4) = 256` and
`¬ Tendsto f atTop (𝓝 0)`. -/
example : ∃ f : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Icc (1 : ℝ) 10, f α = 2) ∧
    (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + 0) ∧
    (∀ n : ℕ, 1 ≤ n → f (10 ^ n) = 2 ^ (2 ^ (n - 1))) ∧ f (10 ^ 4) = 256 ∧
    ¬ Tendsto f atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun α ↦ (2 : ℝ) ^ (2 ^ (Nat.clog 10 ⌈α⌉₊ - 1))
  have hf_val : ∀ n : ℕ, 1 ≤ n → f (10 ^ n) = 2 ^ (2 ^ (n - 1)) := fun n _ ↦ by
    have hceil : ⌈(10 : ℝ) ^ n⌉₊ = 10 ^ n := by exact_mod_cast Nat.ceil_natCast (10 ^ n)
    simp only [f, hceil, Nat.clog_pow 10 n (by norm_num)]
  refine ⟨f, fun _ _ ↦ by positivity, fun α hα ↦ ?_, fun α hα ↦ ?_, hf_val, ?_, ?_⟩
  · have hclog : Nat.clog 10 ⌈α⌉₊ ≤ 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), pow_one, Nat.ceil_le]
      exact_mod_cast hα.right
    simp [f, show Nat.clog 10 ⌈α⌉₊ - 1 = 0 by omega]
  · rcases eq_or_lt_of_le hα with rfl | hlt
    · have h1 : Nat.clog 10 ⌈(10 : ℝ)⌉₊ = 1 := by
        have hceil : ⌈(10 : ℝ)⌉₊ = 10 := by exact_mod_cast Nat.ceil_natCast 10
        rw [hceil]; simpa only [pow_one] using Nat.clog_pow 10 1 (by norm_num)
      simp only [f, h1, div_self (by norm_num : (10 : ℝ) ≠ 0)]; norm_num
    · have h0 : 0 < Nat.clog 10 ⌈α / 10⌉₊ := by
        rw [Nat.lt_clog_iff_pow_lt (by norm_num), pow_zero]
        exact Nat.lt_ceil.mpr (by norm_num; linarith)
      have hcl := clog_ten_ceil_eq_succ hlt
      have hexp : Nat.clog 10 ⌈α⌉₊ - 1 = (Nat.clog 10 ⌈α / 10⌉₊ - 1) + 1 := by omega
      simp only [f, hexp, pow_succ, mul_two, pow_add, add_zero]
      linarith
  · rw [hf_val 4 (by norm_num)]; norm_num
  · intro ht
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max T 10) (by norm_num : (1 : ℝ) < 10)
    have hn1 : 1 ≤ n := by
      by_contra h0; push Not at h0
      have : n = 0 := by omega
      subst this; linarith [le_max_right T (10 : ℝ)]
    have hdist := hT (10 ^ n) ((le_max_left T 10).trans hn.le)
    rw [Real.dist_eq, sub_zero, hf_val n hn1, abs_of_nonneg (by positivity)] at hdist
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (n - 1)) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) Nat.one_le_two_pow
    linarith

/-- Negative control for `g → 0`: with `f = 1 / 2` and `g = 1 / 4`, all hypotheses of
`decade_recursion` hold, yet `f` does not tend to `0` and `∑ f (10 ^ n)` diverges. -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → g α ≤ 1 / 4) ∧ (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧
    ¬ Tendsto f atTop (𝓝 0) ∧ ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ 1 / 4, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · intro ht
    have h := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h
  · intro hs
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * (1 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := by simp
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
    norm_num at h

/-- Sharpness of `g ≤ 1 / 4`: dropping the upper bound on `g` breaks `decade_le_half`,
`decade_recursion`, and summability even when `g` vanishes beyond `100` (so `g → 0` and
`∑ g (10 ^ n)` converges). -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧ Tendsto g atTop (𝓝 0) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * g (10 ^ n * 1)) ∧
    ¬ (∀ α, 1 ≤ α → f α ≤ 1 / 2) ∧ ¬ Tendsto f atTop (𝓝 0) ∧
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) := by
  let f : ℝ → ℝ := fun α ↦ if α ≤ 10 then 0 else 1
  let g : ℝ → ℝ := fun α ↦ if α ≤ 100 then 1 else 0
  refine ⟨f, g, fun α _ ↦ by dsimp [f]; split_ifs <;> norm_num,
    fun α hα ↦ by dsimp [f]; simp [hα.right.le], fun α _ ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [f, g]
    by_cases h1 : α ≤ 10
    · simp only [h1, ↓reduceIte, show α ≤ 100 by linarith]; positivity
    · by_cases h2 : α ≤ 100
      · simp only [h1, h2, ↓reduceIte]
        nlinarith [sq_nonneg (if α / 10 ≤ 10 then (0 : ℝ) else 1)]
      · simp only [h1, h2, show ¬ α / 10 ≤ 10 by linarith, ↓reduceIte]; norm_num
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨101, fun α hα ↦ ?_⟩)
    simp [g, show ¬ α ≤ 100 by linarith]
  · refine summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ ?_
    have hn3 : 3 ≤ n := by simpa only [Finset.mem_range, not_lt] using hn
    have h100 : (100 : ℝ) < (10 : ℝ) ^ n :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn3)
    simp [g, show ¬ (10 : ℝ) ^ n ≤ 100 by linarith]
  · intro hle
    have := hle 20 (by norm_num)
    simp [f] at this; norm_num at this
  · intro ht
    have hev : f =ᶠ[atTop] fun _ ↦ (1 : ℝ) :=
      eventually_atTop.mpr ⟨11, fun α hα ↦ by simp [f, show ¬ α ≤ 10 by linarith]⟩
    have h := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
    norm_num at h
  · intro hs
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 1)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have h10 : (10 : ℝ) < (10 : ℝ) ^ n :=
        lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
      simp [f, show ¬ (10 : ℝ) ^ n ≤ 10 by linarith]
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
    norm_num at h

/-- Sharpness of `0 < β` in `decade_recursion`: at `β = 0`, the orbit stays outside `[1, ∞)`, so
summability of `g (10 ^ n * 0)` does not imply summability of `f (10 ^ n * 0)`. -/
example : ∃ f g : ℝ → ℝ, (∀ α, 1 ≤ α → 0 ≤ f α) ∧ (∀ α ∈ Ico (1 : ℝ) 10, f α ≤ 1 / 2) ∧
    (∀ α, 10 ≤ α → g α ≤ 1 / 4) ∧ (∀ α, 10 ≤ α → f α ≤ f (α / 10) ^ 2 + g α) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * g (10 ^ n * 0)) ∧
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 0)) := by
  let f : ℝ → ℝ := fun α ↦ if 1 ≤ α then 0 else 1
  refine ⟨f, fun _ ↦ 0, fun α hα ↦ by simp [f, hα], fun α hα ↦ by simp [f, hα.left],
    fun _ _ ↦ by norm_num, fun α hα ↦ by
      simp only [f, show (1 : ℝ) ≤ α by linarith, ↓reduceIte, add_zero]
      split_ifs <;> norm_num,
    by simp, ?_⟩
  intro hs
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) ^ n * f (10 ^ n * 0)) atTop (𝓝 1) := by
    have h0 : f 0 = 1 := by simp [f]
    simp [h0]
  have h := tendsto_nhds_unique hs.tendsto_atTop_zero h1
  norm_num at h

/-- Sharpness of `q < 1` in `tendsto_zero_of_contract` and `summable_of_contract`: at `q = 1`,
the constant sequence `c n = 1` with `e n = 0` fails both convergence to zero and summability. -/
example : ∃ c e : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ Summable e ∧ Tendsto e atTop (𝓝 0) ∧
    (∀ n, c (n + 1) ≤ 1 * c n + e (n + 1)) ∧ ¬ Tendsto c atTop (𝓝 0) ∧ ¬ Summable c := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ zero_le_one, summable_zero, tendsto_const_nhds,
    fun _ ↦ by norm_num, ?_, ?_⟩
  · intro ht
    have h := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h
  · intro hs
    have h := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
    norm_num at h

end TauCeti.Probability.Percolation.Boolean
