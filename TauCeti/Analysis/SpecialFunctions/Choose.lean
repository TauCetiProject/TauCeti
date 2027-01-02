/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Data.Finsupp.Weight
import TauCeti.Analysis.Normed.Group.Int

/-!
# Limits and exponential bounds for binomial coefficients

For fixed `k`, the leading term of `a.choose k` is `a ^ k / k!`. This file records the
corresponding limit when `a` and the normalizing denominator vary together: in a topological field
of characteristic zero, if `a i / b i` converges to `x` and `(b i)⁻¹` converges to zero, then

```text
  (a i).choose k / (b i) ^ k → x ^ k / k!.
```

The statement includes boundary limits such as `x = 0`; no divergence hypothesis on `a` is
needed. It is useful for finite-population limits, where one of a population and its complement
may stay bounded.

For a fixed positive lower index, `n.choose k` itself tends to infinity with `n`, so limits along
`n` can be reindexed by these binomial coefficients.

When the lower index is a sufficiently small fraction of the upper index, any fixed
exponential rate bounds the binomial coefficient times a fixed base to the lower index. Every
tail of the binomial sum, being at most the full sum `2 ^ n`, is at most `exp n`. Each `n.choose k`
is at most `(e n / k) ^ k`, and for `k ≤ p` the logarithm of `p.choose k` is at most
`k log (e p / k)`. Combined with
Stirling's lower bound for `k!`, the binomial coefficients of `(Y + a) ^ (k l) / k! ^ l` are at most
`(e a / k) ^ (k l)` when `k ≤ a`.

Comparing
`1 - k/n` with `exp (-k/n)` bounds `n.choose k * (1 - k/n) ^ m` by `(n exp (-m/n)) ^ k / k!`,
uniformly in `k`, as needed for dominated-convergence arguments over inclusion–exclusion sums.

## Main results

The next two limits extract the leading coefficient of a polynomial with vector
coefficients in the binomial basis.

* `TauCeti.tendsto_choose_div_choose_of_lt` — a ratio with a smaller lower index
  in the numerator tends to zero.
* `TauCeti.tendsto_sum_choose_div_choose_smul` — the normalized sum tends to its
  leading coefficient.

* `TauCeti.tendsto_choose_atTop` — for a fixed positive lower index, `n.choose k` tends to
  infinity.
* `TauCeti.tendsto_choose_div_pow_of_tendsto_div` — the normalized fixed-order binomial
  coefficient along an asymptotically proportional sequence.
* `TauCeti.tendsto_choose_mul_pow_of_tendsto_mul` — if `n → ∞` and `n p → c`, then
  `n.choose k * p ^ k → c ^ k / k!`.
* `Finsupp.tendsto_card_degree_lt_div_pow` — the number of monomials of degree less than `n` in `d`
  variables is asymptotic to `n ^ d / d!`.
* `TauCeti.tendsto_sqrt_choose_div_choose` — the square root of the ratio of fixed-order
  binomial coefficients tends to `1` when their upper indices are asymptotic to the index.
* `TauCeti.tendsto_choose_mul_div_choose_of_tendsto_div` — the resulting limit of the ratio
  of products of normalized binomial coefficients, as in the hypergeometric-to-binomial limit.
* `TauCeti.exists_pos_choose_mul_pow_le_exp` — an exponential bound for weighted binomial
  coefficients at small index ratios.
* `TauCeti.sum_range_choose_add_le_exp` — every tail `∑_{j ≥ c} n.choose j` of the binomial sum
  is at most `exp n`.
* `Nat.abs_choose_mul_one_sub_div_pow_le` — `|n.choose k * (1 - k/n) ^ m|` is at most
  `(n exp (-m/n)) ^ k / k!`.
* `Nat.choose_le_exp_one_mul_div_pow` — the bound `n.choose k ≤ (e n / k) ^ k`.
* `TauCeti.log_choose_le_mul_log` — the bound `log (p.choose k) ≤ k log (e p / k)` for `k ≤ p`.
* `TauCeti.inv_factorial_pow_mul_pow_mul_choose_le` — the bound
  `(k l choose m) a ^ (k l - m) / k! ^ l ≤ (e a / k) ^ (k l)` for `k ≤ a`.
* `TauCeti.cast_le_div_pow_of_forall_le_sum_choose` — for `0 < ε ≤ 1`, if
  `N ≤ ∑ k ≤ d, n.choose k` as soon as `n > 2 log N / ε`, then `N ≤ (6 / ε) ^ (2 d)`.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

/-- For a fixed positive lower index `k`, the binomial coefficients `n.choose k` tend to infinity
with `n`. -/
theorem tendsto_choose_atTop {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ ↦ n.choose k) atTop atTop := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine tendsto_atTop_atTop_of_monotone (Nat.choose_mono _) fun b ↦ ⟨b + j + 1, ?_⟩
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show b + (j + 1) + 1 = b + j + 1 + 1 by omega, Nat.choose_succ_succ']
    exact ih.trans (Nat.le_add_right _ _)

/-- A fixed-order binomial coefficient has its expected leading-term limit along any sequence
whose ratio to a common denominator converges.

The separate hypothesis that the inverse denominator tends to zero makes the statement applicable
to denominators other than the natural index. -/
theorem tendsto_choose_div_pow_of_tendsto_div {α 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] {l : Filter α} {a : α → ℕ} {b : α → 𝕜} {x : 𝕜}
    (hab : Tendsto (fun i ↦ (a i : 𝕜) / b i) l (𝓝 x))
    (hb : Tendsto (fun i ↦ (b i)⁻¹) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i ↦ ((a i).choose k : 𝕜) / b i ^ k) l (𝓝 (x ^ k / k.factorial)) := by
  have hprod : Tendsto (fun i ↦ ∏ j ∈ Finset.range k, ((a i : 𝕜) / b i - j * (b i)⁻¹)) l
      (𝓝 (x ^ k)) := by
    simpa using tendsto_finsetProd (Finset.range k) fun j _ ↦ hab.sub (hb.const_mul (j : 𝕜))
  refine (hprod.div_const _).congr fun i ↦ ?_
  simp_rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range, div_eq_mul_inv,
    ← sub_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

/-- If `n → ∞` and `n p → c` along a filter, then `n.choose k * p ^ k → c ^ k / k!`.

This is the reciprocal form of `TauCeti.tendsto_choose_div_pow_of_tendsto_div`, with `b = p⁻¹`. The
factor `p` may vanish, and `c = 0` is allowed. The hypothesis on the norm of `𝕜`, which holds for
`ℝ` and `ℂ`, makes `n` unbounded in `𝕜`. -/
theorem tendsto_choose_mul_pow_of_tendsto_mul {α 𝕜 : Type*} [NormedField 𝕜] [NormSMulClass ℤ 𝕜]
    {l : Filter α} {n : α → ℕ} {p : α → 𝕜} {c : 𝕜} (hn : Tendsto n l atTop)
    (h : Tendsto (fun i ↦ (n i : 𝕜) * p i) l (𝓝 c)) (k : ℕ) :
    Tendsto (fun i ↦ ((n i).choose k : 𝕜) * p i ^ k) l (𝓝 (c ^ k / k.factorial)) := by
  have hp : Tendsto p l (𝓝 0) := tendsto_zero_of_isBoundedUnder_smul_of_tendsto_cobounded
    (f := fun i ↦ (n i : 𝕜)) h.norm.isBoundedUnder_le (tendsto_natCast_atTop_cobounded.comp hn)
  have := charZero_of_normSMulClass_int 𝕜
  simpa using tendsto_choose_div_pow_of_tendsto_div (a := n) (b := fun i ↦ (p i)⁻¹)
    (by simpa using h) (by simpa using hp) k

/-- The number of exponent vectors of degree less than `n` in `d = card σ` variables is asymptotic
to `n ^ d / d!`: its ratio to `n ^ d` tends to `1 / d!`. -/
theorem _root_.Finsupp.tendsto_card_degree_lt_div_pow (σ : Type*) [Fintype σ] :
    Tendsto (fun n : ℕ ↦ (Nat.card {e : σ →₀ ℕ // e.degree < n} : ℝ) / (n : ℝ) ^ Fintype.card σ)
      atTop (𝓝 (1 / (Fintype.card σ).factorial)) := by
  have h : Tendsto (fun n : ℕ ↦ ((n - 1 + Fintype.card σ : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ((Fintype.card σ : ℝ) - 1)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    push_cast [Nat.cast_sub hn]
    field_simp
    ring
  have := tendsto_choose_div_pow_of_tendsto_div h tendsto_inv_atTop_nhds_zero_nat (Fintype.card σ)
  rw [one_pow] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [← Finsupp.card_degree_le_eq_choose, Nat.le_sub_one_iff_lt hn]

/-- The square root of the ratio of fixed-order binomial coefficients tends to `1` when
both upper indices are asymptotic to the natural index. -/
theorem tendsto_sqrt_choose_div_choose {k e : ℕ → ℕ}
    (hk : Tendsto (fun l ↦ (k l : ℝ) / l) atTop (𝓝 1))
    (he : Tendsto (fun l ↦ (e l : ℝ) / l) atTop (𝓝 1)) (n : ℕ) :
    Tendsto (fun l ↦ √(((k l + n).choose n : ℝ) / (e l).choose n)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun l : ℕ ↦ ((l : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hkn : Tendsto (fun l ↦ ((k l + n : ℕ) : ℝ) / l) atTop (𝓝 1) := by
    have h := hk.add (hinv.const_mul (n : ℝ))
    rw [mul_zero, add_zero] at h
    exact h.congr fun l ↦ by rw [Nat.cast_add, add_div, div_eq_mul_inv (n : ℝ)]
  have h := ((tendsto_choose_div_pow_of_tendsto_div hkn hinv n).div
    (tendsto_choose_div_pow_of_tendsto_div he hinv n) (by positivity)).sqrt
  rw [div_self (by positivity), Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with l hl
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hl))]

/-- If the marked proportion `K N / N` tends to `p`, the product of the normalized marked and
unmarked binomial coefficients, divided by the normalized total one, tends to the corresponding
ratio of limits. -/
theorem tendsto_choose_mul_div_choose_of_tendsto_div (p : ℝ) (K : ℕ → ℕ)
    (hK : ∀ᶠ N in atTop, K N ≤ N)
    (hKp : Tendsto (fun N ↦ (K N : ℝ) / N) atTop (nhds p)) (n k : ℕ) :
    Tendsto (fun N : ℕ ↦
        ((K N).choose k / (N : ℝ) ^ k * ((N - K N).choose (n - k) / (N : ℝ) ^ (n - k))) /
          ((id N).choose n / (N : ℝ) ^ n)) atTop
      (nhds (p ^ k / (k.factorial : ℝ) * ((1 - p) ^ (n - k) / ((n - k).factorial : ℝ)) /
        (1 ^ n / (n.factorial : ℝ)))) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hcomplement :
      Tendsto (fun N ↦ ((N - K N : ℕ) : ℝ) / N) atTop
        (nhds (1 - (p : ℝ))) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub hKp)
    filter_upwards [eventually_ge_atTop 1, hK] with N hN hKN
    have hN0 : N ≠ 0 := by omega
    have hN0' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
    rw [Nat.cast_sub hKN, sub_div, div_self hN0']
  have htotal : Tendsto (fun N : ℕ ↦ (N : ℝ) / N) atTop (nhds 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : N ≠ 0 := by omega
    have hN0' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
    rw [div_self hN0']
  have hmarked := tendsto_choose_div_pow_of_tendsto_div
    (a := K) (b := fun N : ℕ ↦ (N : ℝ)) hKp hinv k
  have hunmarked :=
    tendsto_choose_div_pow_of_tendsto_div (a := fun N ↦ N - K N)
      (b := fun N : ℕ ↦ (N : ℝ)) hcomplement hinv (n - k)
  have hpopulation := tendsto_choose_div_pow_of_tendsto_div
    (a := id) (b := fun N : ℕ ↦ (N : ℝ)) htotal hinv n
  -- Combine the three limits before identifying the normalized ratio with the mass.
  exact (hmarked.mul hunmarked).div hpopulation (by positivity)

/-- For any base `B` and positive rate `a`, there is a fraction `0 < δ ≤ 1` such that
`d.choose k * B ^ k ≤ exp (a * d)` whenever `k ≤ δ * d`. -/
theorem exists_pos_choose_mul_pow_le_exp (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ d k : ℕ, (k : ℝ) ≤ δ * d →
      (d.choose k : ℝ) * B ^ k ≤ Real.exp (a * d) := by
  let r := a / 2
  have hr : 0 < r := half_pos ha
  let b := |B| / r
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hr.le
  let δ := min 1 (r / (1 + b))
  have hδb : δ * b ≤ r := by
    have h : δ * (1 + b) ≤ r := (le_div_iff₀ (by positivity : 0 < 1 + b)).mp
      (min_le_right (1 : ℝ) (r / (1 + b)))
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans h
  refine ⟨δ, lt_min one_pos (by positivity), min_le_left _ _, fun d k hk ↦ ?_⟩
  have hterm : (d.choose k : ℝ) * r ^ k ≤ Real.exp (r * d) := calc
    _ ≤ ((d : ℝ) ^ k / k.factorial) * r ^ k :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k d) (by positivity)
    _ = (r * d) ^ k / k.factorial := by rw [mul_pow]; ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _
  have hpow : b ^ k ≤ Real.exp (b * k) := by
    rw [mul_comm b _, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hb
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp b)) _
  calc
    _ ≤ (d.choose k : ℝ) * |B| ^ k := by
      rw [← abs_pow]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    _ = ((d.choose k : ℝ) * r ^ k) * b ^ k := by
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne']
    _ ≤ Real.exp (r * d) * Real.exp (b * k) :=
      mul_le_mul hterm hpow (by positivity) (by positivity)
    _ = Real.exp (r * d + b * k) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hbk := mul_le_mul_of_nonneg_left hk hb
      have hbudget := mul_le_mul_of_nonneg_right hδb (Nat.cast_nonneg d)
      dsimp only [r] at hbudget ⊢
      nlinarith only [hbk, hbudget]

/-- The sum of the binomial coefficients `n.choose j` with `j ≥ c` is at most `exp n`. -/
theorem sum_range_choose_add_le_exp (n c : ℕ) :
    ∑ j ∈ Finset.range (n + 1 - c), (n.choose (j + c) : ℝ) ≤ Real.exp n := by
  calc _ = ∑ j ∈ Finset.Ico c (n + 1), (n.choose j : ℝ) := by
        simp_rw [Finset.sum_Ico_eq_sum_range, add_comm c]
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (by rw [Finset.range_eq_Ico]; exact Finset.Ico_subset_Ico_left (Nat.zero_le c))
          fun _ _ _ ↦ by positivity
    _ ≤ Real.exp n := by
        rcases n.eq_zero_or_pos with rfl | hn
        · simp
        · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          simpa only [div_mul_cancel₀ _ hn', ← Real.exp_natCast_mul, mul_one] using
            (Real.sum_choose_le_exp_pow (d := n) (m := n) le_rfl)

/-- For all natural `n`, `m` and `k`, the binomial term `C(n, k) (1 - k/n)^m` is at most
`(n e^(-m/n))^k / k!` in absolute value. For `k ≤ n` this follows from `C(n, k) ≤ n^k / k!` and
`1 - k/n ≤ e^(-k/n)`; for `k > n` the binomial coefficient vanishes. -/
theorem _root_.Nat.abs_choose_mul_one_sub_div_pow_le (n m k : ℕ) :
    |(n.choose k : ℝ) * (1 - k / n) ^ m| ≤ (n * Real.exp (-(m / n))) ^ k / k.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases k with _ | k <;> simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbound : 0 ≤ (n * Real.exp (-(m / n))) ^ k / k.factorial := by positivity
  rcases le_or_gt k n with hk | hk
  · have hk' : (k : ℝ) / n ≤ 1 := (div_le_one hn').2 (Nat.cast_le.2 hk)
    have h0 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.2 hk'
    have hexp : (1 - (k : ℝ) / n) ^ m ≤ Real.exp (-(m / n)) ^ k := by
      calc (1 - (k : ℝ) / n) ^ m ≤ Real.exp (-(k / n)) ^ m :=
            pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) m
        _ = Real.exp (-(m / n)) ^ k := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          ring_nf
    rw [abs_of_nonneg (by positivity), mul_pow, mul_div_right_comm]
    exact mul_le_mul (Nat.choose_le_pow_div k n) hexp (by positivity) (by positivity)
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, abs_zero]
    exact hbound

/-- `n.choose k ≤ (e n / k) ^ k` for all `n` and `k`. For `k ≤ n` this is one term of
`Real.sum_choose_le_exp_pow`, which bounds the sum of the `n.choose i` with `i ≤ k`. -/
theorem _root_.Nat.choose_le_exp_one_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  rcases le_or_gt k n with hk | hk
  · refine ((Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.self_mem_range_succ k)).trans (Real.sum_choose_le_exp_pow hk)).trans_eq ?_
    ring
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
    positivity

/-- For `k ≤ p`, `log (p.choose k) ≤ k log (e p / k)`: the logarithm of
`Nat.choose_le_exp_one_mul_div_pow`. For `k = 0` both sides vanish. -/
theorem log_choose_le_mul_log {p k : ℕ} (hk : k ≤ p) :
    Real.log (p.choose k) ≤ k * Real.log (Real.exp 1 * p / k) := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos hk) (p.choose_le_exp_one_mul_div_pow k)

/-- For `k ≤ a`, every coefficient `(k l choose m) a ^ (k l - m) / k! ^ l` of
`(Y + a) ^ (k l) / k! ^ l` is at most `(e a / k) ^ (k l)`. This combines
`(k l choose m) ≤ k ^ m l ^ m / m! ≤ k ^ m e ^ l` with Stirling's lower bound, which gives
`e / k! ≤ (e / k) ^ k`. For `k = 0` the right side is `1` and the bound is trivial. -/
theorem inv_factorial_pow_mul_pow_mul_choose_le {k l m : ℕ} {a : ℝ} (hka : (k : ℝ) ≤ a) :
    ((k.factorial : ℝ)⁻¹) ^ l * (a ^ (k * l - m) * ((k * l).choose m : ℝ)) ≤
      (Real.exp 1 * a / k) ^ (k * l) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases m with _ | m <;> simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < a := hk'.trans_le hka
  rcases lt_or_ge (k * l) m with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero, mul_zero]
    positivity
  -- `(k l choose m) a ^ (k l - m) ≤ e ^ l a ^ (k l)`, from `(k l) ^ m / m! = k ^ m l ^ m / m!`.
  have hchoose : a ^ (k * l - m) * ((k * l).choose m : ℝ) ≤ Real.exp l * a ^ (k * l) := by
    calc a ^ (k * l - m) * ((k * l).choose m : ℝ)
        ≤ a ^ (k * l - m) * (k ^ m * Real.exp l) := by
          gcongr
          calc ((k * l).choose m : ℝ) ≤ ((k * l : ℕ) : ℝ) ^ m / m.factorial :=
                Nat.choose_le_pow_div m _
            _ = k ^ m * ((l : ℝ) ^ m / m.factorial) := by push_cast; ring
            _ ≤ k ^ m * Real.exp l := by
              gcongr
              exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg l) m
      _ ≤ a ^ (k * l - m) * a ^ m * Real.exp l := by
          rw [← mul_assoc]
          gcongr
      _ = Real.exp l * a ^ (k * l) := by rw [← pow_add, Nat.sub_add_cancel hm, mul_comm]
  -- Stirling's formula gives `e / k! ≤ (e / k) ^ k`.
  have hstirling : Real.exp 1 / k.factorial ≤ (Real.exp 1 / k) ^ k := by
    rw [div_le_iff₀ (by positivity)]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      simp
    have he : Real.exp 1 ≤ √(2 * Real.pi * k) := by
      rw [Real.le_sqrt (Real.exp_pos 1).le (by positivity)]
      have h3 := Real.exp_one_lt_three
      have hπ := Real.pi_gt_three
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith [Real.exp_pos 1]
    calc Real.exp 1 ≤ √(2 * Real.pi * k) := he
      _ = (Real.exp 1 / k) ^ k * (√(2 * Real.pi * k) * (k / Real.exp 1) ^ k) := by
          rw [mul_left_comm, ← mul_pow, div_mul_div_comm, mul_comm (Real.exp 1) (k : ℝ),
            div_self (by positivity), one_pow, mul_one]
      _ ≤ (Real.exp 1 / k) ^ k * k.factorial := by
          gcongr
          exact Stirling.le_factorial_stirling k
  calc ((k.factorial : ℝ)⁻¹) ^ l * (a ^ (k * l - m) * ((k * l).choose m : ℝ))
      ≤ ((k.factorial : ℝ)⁻¹) ^ l * (Real.exp l * a ^ (k * l)) := by gcongr
    _ = (Real.exp 1 / k.factorial) ^ l * a ^ (k * l) := by
        rw [← Real.exp_one_pow, div_eq_mul_inv, mul_pow]
        ring
    _ ≤ ((Real.exp 1 / k) ^ k) ^ l * a ^ (k * l) := by gcongr
    _ = (Real.exp 1 * a / k) ^ (k * l) := by
        rw [← pow_mul, mul_div_right_comm, mul_pow]

/-- **Solving a binomial-sum inequality with a logarithmic upper index.** Let `0 < ε ≤ 1`. If
`N ≤ ∑ k ≤ d, n.choose k` for every `n > 2 * log N / ε`, then `N ≤ (6 / ε) ^ (2 * d)`. Such an
inequality comes from the Sauer–Shelah lemma applied to a sample whose size depends on `log N`. -/
theorem cast_le_div_pow_of_forall_le_sum_choose {N d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ n : ℕ, 2 * Real.log N < ε * n → N ≤ ∑ k ∈ Finset.range (d + 1), n.choose k) :
    (N : ℝ) ≤ (6 / ε) ^ (2 * d) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero]
    positivity
  -- The least `n ≥ d` to which `h` applies.
  set n : ℕ := max d (⌊2 * Real.log N / ε⌋₊ + 1)
  have hNn : N ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := h n <| by
    rw [← div_lt_iff₀' hε]
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast le_max_right d _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using hNn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨u, hu⟩ : ∃ u, Real.log N = d * u := ⟨Real.log N / d, by field_simp⟩
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (hu ▸ Real.log_natCast_nonneg N) (by positivity)
  have hNu : (N : ℝ) = Real.exp u ^ d := by
    rw [← Real.exp_natCast_mul, ← hu, Real.exp_log (by exact_mod_cast hN)]
  have hn : (n : ℝ) ≤ (2 * u + 1) / ε * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε, Nat.cast_max, max_mul_of_nonneg _ _ hε.le]
    refine max_le (by nlinarith) ?_
    have hfl := Nat.floor_le (show 0 ≤ 2 * Real.log N / ε by positivity)
    rw [le_div_iff₀ hε] at hfl
    push_cast
    rw [hu] at hfl ⊢
    nlinarith
  have h1 : Real.exp u ≤ Real.exp 1 / d * n := by
    refine le_of_pow_le_pow_left₀ hd.ne' (by positivity) (hNu.symm.trans_le ?_)
    exact le_trans (by exact_mod_cast hNn) (Real.sum_choose_le_exp_pow (le_max_left d _))
  have hsq : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, Real.exp_half_mul_exp_half]
  have h2 : Real.exp (u / 2) ≤ 6 / ε := by
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (u / 2))
    calc Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← sq, hsq]
      _ ≤ Real.exp 1 / d * ((2 * u + 1) / ε * d) := h1.trans (by gcongr)
      _ = Real.exp 1 * ((2 * u + 1) / ε) := by field_simp
      _ ≤ 3 * (2 * Real.exp (u / 2) / ε) := by
        gcongr
        · exact Real.exp_one_lt_three.le
        · exact two_mul_add_one_le_two_mul_exp_half u
      _ = 6 / ε * Real.exp (u / 2) := by ring
  calc (N : ℝ) = Real.exp (u / 2) ^ (2 * d) := by rw [hNu, pow_mul, hsq]
    _ ≤ (6 / ε) ^ (2 * d) := by gcongr

open Asymptotics

/-- The ratio of two binomial coefficients tends to zero when the upper index grows and
the numerator has smaller fixed lower index. -/
theorem tendsto_choose_div_choose_of_lt {j k : ℕ} (h : j < k) :
    Tendsto (fun n : ℕ ↦ (n.choose j : ℝ) / n.choose k) atTop (𝓝 0) := by
  have ht := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) h).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (((isTheta_choose j).isBigO.trans_isLittleO ht).trans_isBigO
    (isTheta_choose k).isBigO_symm).tendsto_div_nhds_zero

/-- As `n → ∞`, the sum `∑ j ≤ k, ((n.choose j : ℝ) / n.choose k) • v j` tends to `v k`. -/
theorem tendsto_sum_choose_div_choose_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (v : ℕ → E) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 (v k)) := by
  have ht : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k,
      ((n.choose j : ℝ) / n.choose k) • v j) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range k) fun j hj ↦
      (tendsto_choose_div_choose_of_lt (Finset.mem_range.mp hj)).smul_const (v j)
    simpa using h
  have hh := ht.add (tendsto_const_nhds (x := v k))
  rw [zero_add] at hh
  refine hh.congr' ((eventually_ge_atTop k).mono fun n hn ↦ ?_)
  dsimp only
  rw [Finset.sum_range_succ, div_self (by exact_mod_cast (Nat.choose_pos hn).ne'), one_smul]

/-- For `0 ≤ r ≤ η < 1`, the factor `(n + 1) ^ ρ r ^ (n + 1)` decays exponentially in the
`d`-th root of `(n + d).choose d`, uniformly in `r`. -/
theorem exists_rpow_mul_pow_le_exp_neg_choose (ρ : ℝ) {η : ℝ} (hη : η < 1) (d : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ η →
      ((n : ℝ) + 1) ^ ρ * r ^ (n + 1) ≤
        c₁ * Real.exp (-c₂ * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
  -- Write `η ≤ exp (-2 b)` with `b > 0`; one factor `exp (-b (n + 1))` absorbs `(n + 1) ^ ρ`.
  obtain ⟨a, haη, ha1⟩ := exists_between (max_lt hη one_pos)
  have ha0 : 0 < a := (le_max_right _ _).trans_lt haη
  set b := -Real.log a / 2 with hb
  have hb0 : 0 < b := by have := Real.log_neg ha0 ha1; linarith
  have hab : a = Real.exp (-b + -b) := by
    rw [hb, neg_div, neg_neg, add_halves, Real.exp_log ha0]
  obtain ⟨K, _, hK⟩ := exists_rpow_mul_exp_neg_mul_le_of_le ρ hb0 (x₀ := 1) one_pos
  refine ⟨max K 1 * Real.exp (b * d), b, by positivity, hb0, fun n r hr hrη ↦ ?_⟩
  have hK' : ((n : ℝ) + 1) ^ ρ * Real.exp (-b * ((n : ℝ) + 1)) ≤ K := by
    simpa only [neg_mul] using hK (n + 1) (by simp)
  have hroot : ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹ ≤ (n : ℝ) + 1 + d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · calc ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹ ≤ (((n : ℝ) + d) ^ d) ^ (d : ℝ)⁻¹ := by
            gcongr; exact_mod_cast Nat.choose_le_pow (n + d) d
        _ = (n : ℝ) + d := Real.pow_rpow_inv_natCast (by positivity) hd
        _ ≤ _ := by linarith
  calc ((n : ℝ) + 1) ^ ρ * r ^ (n + 1) ≤ ((n : ℝ) + 1) ^ ρ * a ^ (n + 1) := by
        gcongr; exact hrη.trans ((le_max_left _ _).trans haη.le)
    _ = ((n : ℝ) + 1) ^ ρ * Real.exp (-b * ((n : ℝ) + 1)) * Real.exp (-b * ((n : ℝ) + 1)) := by
        rw [hab, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ max K 1 * Real.exp (b * d + -b * ((n + d).choose d : ℝ) ^ (d : ℝ)⁻¹) := by
        gcongr
        · exact hK'.trans (le_max_left _ _)
        · nlinarith
    _ = _ := by rw [Real.exp_add, mul_assoc]

end TauCeti
