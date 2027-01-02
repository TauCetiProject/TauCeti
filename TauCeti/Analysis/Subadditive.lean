/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Fekete's lemma without a lower bound, with an error term, in `ℝ≥0∞`, and greedy covering

This file provides three extensions of Mathlib's Fekete lemma (`Subadditive.tendsto_lim`) together
with a deterministic greedy covering bound for two-index subadditive arrays:

1. **Unbounded Fekete in `EReal`**: for any subadditive sequence `u : ℕ → ℝ` (without a lower bound
   on `u n / n`), `u n / n` converges in `EReal` to `⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)`
   (possibly `⊥`), with positive-index subadditive and superadditive variants leaving `u 0`
   unconstrained, and with a variant for sequences whose values may themselves be infinite.
2. **Fekete's lemma with an error term** (de Bruijn and Erdős): let `f : ℕ → ℝ` be nondecreasing
   with `∑ₖ f k / k ^ 2 < ∞`, and let `a : ℕ → ℝ` satisfy `a (n + m) ≥ a n + a m - f (n + m)` for
   all `n, m ≥ n₀` with `n ≤ 2 m` and `m ≤ 2 n`. Then `a n / n` converges in `(-∞, +∞]`: to a real
   limit if `a n / n` is bounded above, and to `+∞` otherwise.
3. **Greedy covering bound**: a deterministic inequality for two-index subadditive arrays
   `F : ℕ → ℕ → ℝ`, used for orbit-covering estimates such as in Steele's proof of Kingman's
   subadditive ergodic theorem.
4. **Fekete in `ℝ≥0∞`**: a subadditive sequence `u : ℕ → ℝ≥0∞` with `u 1 < ∞`, or with
   `u 1 ≤ u n` for every `n > 0`, has `u n / n` converging to `⨅ n, u (n + 1) / (n + 1)`, for
   instance the entropies of the convolution powers of a step law, divided by the time. Dually, a
   superadditive sequence `u : ℕ → ℝ≥0∞` has `u n / n` converging to `⨆ n, u (n + 1) / (n + 1)`
   with no hypothesis at all, for instance the orders `ord_I(xⁿ)` of the powers of a ring element
   with respect to an ideal, which give the asymptotic Samuel function.

## Main results

* `Subadditive.tendsto_div_ereal`: Fekete's lemma in `EReal` without a lower bound.
* `TauCeti.tendsto_div_ereal_of_subadditive`: Fekete's lemma in `EReal` assuming
  `u (m + n) ≤ u m + u n` only for `m, n > 0` (leaving `u 0` unconstrained).
* `EReal.tendsto_div_of_subadditive`: Fekete's lemma for sequences with values in
  `[-∞, ∞]` and `u 1 ≠ ∞`.
* `TauCeti.tendsto_div_ereal_of_superadditive`: superadditive dual in `EReal` without an upper
  bound, assuming `u m + u n ≤ u (m + n)` only for `m, n > 0` (leaving `u 0` unconstrained).
* `TauCeti.le_mul_add_mul_add_sum_add_sum_of_subadditive`: deterministic greedy covering inequality
  for two-index subadditive real arrays `F : ℕ → ℕ → ℝ`.
* `TauCeti.tendsto_div_of_superadditive_error`: if `a n / n` is bounded above, it converges.
* `TauCeti.tendsto_div_atTop_of_superadditive_error`: otherwise `a n / n` tends to `+∞`.
* `TauCeti.iSup_pos_and_tendsto_rpow_inv_of_supermultiplicative`: the `n`-th roots of a positive
  supermultiplicative sequence bounded by `C ^ n` converge to their supremum, which is positive.
* `TauCeti.eventually_pow_le_of_supermultiplicative`: if `r ^ k ≤ q k` for one `k ≠ 0`, an
  eventually positive supermultiplicative sequence `q` is eventually at least `s ^ n`, for
  `0 ≤ s < r`.
* `TauCeti.tendsto_div_ennreal_of_subadditive`: Fekete's lemma in `ℝ≥0∞` when `u 1 < ∞`.
* `TauCeti.tendsto_div_ennreal_of_subadditive_of_le`: Fekete's lemma in `ℝ≥0∞` when `u 1 ≤ u n`
  for every `n > 0`, allowing `u 1 = ∞`.
* `TauCeti.tendsto_div_ennreal_of_superadditive`: Fekete's lemma in `ℝ≥0∞` for superadditive
  sequences, which needs no finiteness hypothesis.

## Implementation notes

For `Subadditive.tendsto_div_ereal`: the proof adapts Mathlib's `Submultiplicative.tendsto_lim` and
`Subadditive.tendsto_lim` (`Mathlib/Analysis/Subadditive.lean`) via
`Subadditive.submultiplicative_exp` and `Submultiplicative.eventually_rpow_lt_of_rpow_lt`.

For the error-term theorem (de Bruijn–Erdős): fix `m ≥ n₀` and write `N = j m + p` with
`m ≤ p < 2 m`. Splitting `j` copies of `m` and the extra
piece `p` along a balanced binary tree, every split is admissible, and a node of size `x` whose
parts are `u, v ≥ m` loses `f x`. The losses are absorbed by the invariant
`a x ≥ (lower bound) - x E (x)` with `E (x) = 6 ∑_{2m ≤ n < 2x} f n / n ^ 2`: as both parts are at
most `2x / 3`, the at least `2x / 3` terms `f n / n ^ 2 ≥ f x / (2x) ^ 2` with `max u v ≤ n / 2 < x`
pay for `f x`. Since `E (x)` is at most a tail of the convergent series, this gives
`a N ≥ N (a m / m - δ m) + C` with `δ m → 0`, which yields `liminf ≥ limsup`.

## References

* N. G. de Bruijn and P. Erdős, Some linear and some quadratic recursion formulas II,
  Indag. Math. 14 (1952), 152–163, Theorem 23 (p. 162).
* H. Chen, Convergence des polygones de Harder–Narasimhan, Mém. Soc. Math. Fr. 120 (2010),
  Corollaire 1.3.6 (p. 25), a variant with the error `f n + f m`, for sequences with `a n ≤ c n`
  and `f` with `∑ₖ f (2 ^ k) / 2 ^ k < ∞`.
* O. Kallenberg, Foundations of Modern Probability, 3rd ed., Springer, 2021, Lemma 25.19
  (for the unbounded `EReal` statement `Subadditive.tendsto_div_ereal`).
* M. Viana, Lectures on Lyapunov Exponents, Cambridge University Press, 2014, Lemma 3.4
  (for the unbounded `EReal` statement `Subadditive.tendsto_div_ereal`).
* J. M. Steele, Kingman's subadditive ergodic theorem, Ann. Inst. Henri Poincaré Probab. Statist.
  **25**(1) (1989), 93–98 (for the deterministic covering bound
  `TauCeti.le_mul_add_mul_add_sum_add_sum_of_subadditive`).
-/

@[expose] public section

open Filter Finset Topology
open scoped ENNReal

namespace TauCeti

section ErrorTerm

variable {a f : ℕ → ℝ} {n₀ : ℕ}

/-- The loss budget `6 ∑_{2m ≤ n < 2x} f n / n ^ 2` of a node of size `x`. -/
private noncomputable def lossBudget (f : ℕ → ℝ) (m x : ℕ) : ℝ :=
  6 * ∑ n ∈ Ico (2 * m) (2 * x), f n / (n : ℝ) ^ 2

private lemma lossBudget_nonneg (hf0 : ∀ n, 0 ≤ f n) (m x : ℕ) : 0 ≤ lossBudget f m x :=
  mul_nonneg (by norm_num) <| sum_nonneg fun n _ ↦ div_nonneg (hf0 n) (sq_nonneg _)

private lemma lossBudget_mono (hf0 : ∀ n, 0 ≤ f n) (m : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    lossBudget f m x ≤ lossBudget f m y :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega))
    fun n _ _ ↦ div_nonneg (hf0 n) (sq_nonneg _)) (by norm_num)

/-- A split of a node of size `u + v` into parts `m ≤ u, v` with `u ≤ 2v` and `v ≤ 2u` is paid
for by the loss budget. -/
private lemma lossBudget_split (hf : Monotone f) (hf0 : ∀ n, 0 ≤ f n) {m u v : ℕ} (hm : 0 < m)
    (hu : m ≤ u) (hv : m ≤ v) (huv : u ≤ 2 * v) (hvu : v ≤ 2 * u) :
    u * lossBudget f m u + v * lossBudget f m v + f (u + v) ≤
      ((u + v : ℕ) : ℝ) * lossBudget f m (u + v) := by
  set x := u + v
  set w := max u v
  have hwx : 3 * w ≤ 2 * x := by omega
  have hxw : x ≤ 2 * w := by omega
  have h1 : (u : ℝ) * lossBudget f m u + v * lossBudget f m v ≤ x * lossBudget f m w := by
    have := lossBudget_nonneg hf0 m w
    have := lossBudget_mono hf0 m (le_max_left u v)
    have := lossBudget_mono hf0 m (le_max_right u v)
    have : (x : ℝ) = u + v := by push_cast [x]; ring
    nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u), (Nat.cast_nonneg v : (0 : ℝ) ≤ v)]
  have hsplit : lossBudget f m x =
      lossBudget f m w + 6 * ∑ n ∈ Ico (2 * w) (2 * x), f n / (n : ℝ) ^ 2 := by
    simp only [lossBudget]
    rw [← sum_Ico_consecutive _ (by omega : 2 * m ≤ 2 * w) (by omega : 2 * w ≤ 2 * x)]
    ring
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hterm : ∀ n ∈ Ico (2 * w) (2 * x), f x / (2 * x : ℝ) ^ 2 ≤ f n / (n : ℝ) ^ 2 := by
    intro n hn
    rw [mem_Ico] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnx : (n : ℝ) ≤ 2 * x := by exact_mod_cast hn.2.le
    exact div_le_div₀ (hf0 n) (hf (by omega)) (by positivity) (by gcongr)
  have hsum : ((2 * x - 2 * w : ℕ) : ℝ) * (f x / (2 * x : ℝ) ^ 2) ≤
      ∑ n ∈ Ico (2 * w) (2 * x), f n / (n : ℝ) ^ 2 := by
    simpa [Nat.card_Ico] using card_nsmul_le_sum _ _ _ hterm
  have hkey : f x ≤ 6 * x * (((2 * x - 2 * w : ℕ) : ℝ) * (f x / (2 * x : ℝ) ^ 2)) := by
    have hw : (3 : ℝ) * w ≤ 2 * x := by exact_mod_cast hwx
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [show (6 : ℝ) * x * ((2 * x - 2 * w) * (f x / (2 * x) ^ 2)) =
      f x * (3 * (x - w) / x) by field_simp; ring]
    have : 1 ≤ 3 * ((x : ℝ) - w) / x := by rw [le_div_iff₀ hx0]; linarith
    nlinarith [hf0 x]
  rw [hsplit]
  nlinarith

/-- Combining lower bounds on `a u` and `a v` along an admissible split. -/
private lemma le_of_split (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - f (n + m) ≤ a (n + m))
    (hf : Monotone f) (hf0 : ∀ n, 0 ≤ f n) {m u v : ℕ} (hm : 0 < m) (hm₀ : n₀ ≤ m)
    (hu : m ≤ u) (hv : m ≤ v) (huv : u ≤ 2 * v) (hvu : v ≤ 2 * u) {bu bv : ℝ}
    (hbu : bu - u * lossBudget f m u ≤ a u) (hbv : bv - v * lossBudget f m v ≤ a v) :
    bu + bv - ((u + v : ℕ) : ℝ) * lossBudget f m (u + v) ≤ a (u + v) := by
  have := ha u v (by omega) (by omega) huv hvu
  have := lossBudget_split hf hf0 hm hu hv huv hvu
  linarith

/-- The `j` copies of `m`: `a (j m) ≥ j m μ - j m E (j m)` when `a m = m μ`. -/
private lemma le_copies (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - f (n + m) ≤ a (n + m))
    (hf : Monotone f) (hf0 : ∀ n, 0 ≤ f n) {m : ℕ} (hm : 0 < m) (hm₀ : n₀ ≤ m) {μ : ℝ}
    (hμ : a m = m * μ) (j : ℕ) (hj : 0 < j) :
    ((j * m : ℕ) : ℝ) * μ - (j * m : ℕ) * lossBudget f m (j * m) ≤ a (j * m) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj2
  · simp [lossBudget, hμ]
  have hj1 : j - j / 2 < j := by omega
  have hj2' : j / 2 < j := by omega
  have hsplit : j * m = (j - j / 2) * m + j / 2 * m := by
    rw [← add_mul]; congr 1; omega
  have h := le_of_split ha hf hf0 hm hm₀ (u := (j - j / 2) * m) (v := j / 2 * m)
    (Nat.le_mul_of_pos_left m (by omega)) (Nat.le_mul_of_pos_left m (by omega))
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right m (by omega))
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right m (by omega))
    (ih _ hj1 (by omega)) (ih _ hj2' (by omega))
  rw [hsplit]
  convert h using 2
  push_cast
  ring

/-- `j` copies of `m` and one extra piece `p ∈ [m, 2m)`: `a x ≥ x μ + C - x E (x)` for
`x = j m + p`, when `a n ≥ n μ + C` for `n < 4m`. -/
private lemma le_copies_add (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - f (n + m) ≤ a (n + m))
    (hf : Monotone f) (hf0 : ∀ n, 0 ≤ f n) {m : ℕ} (hm : 0 < m) (hm₀ : n₀ ≤ m) {μ C : ℝ}
    (hμ : a m = m * μ) (hC : ∀ n < 4 * m, n * μ + C ≤ a n) {p : ℕ} (hp : m ≤ p)
    (hp' : p < 2 * m) (j : ℕ) :
    ((j * m + p : ℕ) : ℝ) * μ + C - (j * m + p : ℕ) * lossBudget f m (j * m + p) ≤
      a (j * m + p) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases (by omega : j ≤ 2 ∨ 3 ≤ j) with hj | hj
  · have := hC (j * m + p) (by nlinarith)
    have := lossBudget_nonneg hf0 m (j * m + p)
    have : (0 : ℝ) ≤ ((j * m + p : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsplit : j * m + p = (j - j / 2) * m + (j / 2 * m + p) := by
    rw [← add_assoc, ← add_mul]; congr 2; omega
  have h := le_of_split ha hf hf0 hm hm₀ (u := (j - j / 2) * m) (v := j / 2 * m + p)
    (Nat.le_mul_of_pos_left m (by omega)) (by omega)
    (by have := Nat.mul_le_mul_right m (by omega : j - j / 2 ≤ 2 * (j / 2)); nlinarith)
    (by have := Nat.mul_le_mul_right m (by omega : j / 2 + 2 ≤ 2 * (j - j / 2)); nlinarith)
    (le_copies ha hf hf0 hm hm₀ hμ _ (by omega)) (ih _ (by omega))
  rw [hsplit]
  convert h using 2
  push_cast
  ring

/-- For `m ≥ n₀`, `a N ≥ N (a m / m - δ) + C` for all `N ≥ m`, where `δ` is `6` times a tail of
`∑ₖ f k / k ^ 2`. -/
private lemma exists_le_of_nonneg (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - f (n + m) ≤ a (n + m))
    (hf : Monotone f) (hf0 : ∀ n, 0 ≤ f n) (hs : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ 2)
    {m : ℕ} (hm : 0 < m) (hm₀ : n₀ ≤ m) :
    ∃ C, ∀ N, m ≤ N → N * (a m / m - 6 * ∑' k, f (k + 2 * m) / ((k + 2 * m : ℕ) : ℝ) ^ 2) + C ≤
      a N := by
  set μ := a m / m
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hμ : a m = m * μ := by simp only [μ]; field_simp
  obtain ⟨C, hC⟩ := ((Set.finite_Iio (4 * m)).image fun n ↦ a n - n * μ).bddBelow
  refine ⟨C, fun N hN ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, N / m = j + 1 := ⟨N / m - 1, by have := Nat.div_pos hN hm; omega⟩
  have hN' : N = j * m + (m + N % m) := by
    have := Nat.div_add_mod' N m; rw [hj, add_mul, one_mul] at this; omega
  have h := le_copies_add ha hf hf0 hm hm₀ hμ
    (fun n hn ↦ by have := hC ⟨n, hn, rfl⟩; simp only at this; linarith)
    (p := m + N % m) (by omega) (by have := Nat.mod_lt N hm; omega) j
  rw [← hN'] at h
  have htail : lossBudget f m N ≤
      6 * ∑' k, f (k + 2 * m) / ((k + 2 * m : ℕ) : ℝ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [sum_Ico_eq_sum_range]
    simp_rw [add_comm (2 * m)]
    exact ((summable_nat_add_iff (2 * m)).2 hs).sum_le_tsum _
      fun k _ ↦ div_nonneg (hf0 _) (sq_nonneg _)
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- The common core of both theorems: `a n / n` is eventually at least `a m / m - δ m - ε`,
with `δ m → 0`. -/
private lemma exists_tendsto_zero (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - f (n + m) ≤ a (n + m))
    (hf : Monotone f) (hs : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ 2) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ m, max n₀ 1 ≤ m → ∀ ε > 0, ∀ᶠ N in atTop, a m / m - δ m - ε ≤ a N / N := by
  set g : ℕ → ℝ := fun n ↦ max (f n) 0
  have hg : Monotone g := hf.max monotone_const
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ le_max_right _ _
  have hgs : Summable fun n : ℕ ↦ g n / (n : ℝ) ^ 2 :=
    hs.abs.of_nonneg_of_le (fun n ↦ div_nonneg (hg0 n) (sq_nonneg _)) fun n ↦ by
      rw [abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
      exact div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)
  have hga : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n →
      a n + a m - g (n + m) ≤ a (n + m) := fun n m h1 h2 h3 h4 ↦
    (sub_le_sub_left (le_max_left _ _) _).trans (ha n m h1 h2 h3 h4)
  refine ⟨fun m ↦ 6 * ∑' k, g (k + 2 * m) / ((k + 2 * m : ℕ) : ℝ) ^ 2, ?_, ?_⟩
  · simpa using ((tendsto_sum_nat_add fun n : ℕ ↦ g n / (n : ℝ) ^ 2).comp
      (tendsto_id.const_mul_atTop' two_pos)).const_mul 6
  intro m hm ε hε
  obtain ⟨C, hC⟩ := exists_le_of_nonneg hga hg hg0 hgs (m := m) (by omega) (by omega)
  filter_upwards [eventually_ge_atTop m, (tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (lt_mem_nhds (neg_lt_zero.2 hε))] with N hN hCN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [le_div_iff₀ hN0]
  have := hC N hN
  have : -ε * N < C := by rwa [lt_div_iff₀ hN0] at hCN
  nlinarith

/-- **Fekete's lemma with an error term** (de Bruijn and Erdős). Let `f` be nondecreasing with
`∑ₖ f k / k ^ 2 < ∞`, and let `a (n + m) ≥ a n + a m - f (n + m)` for all `n, m ≥ n₀` with
`n ≤ 2m` and `m ≤ 2n`. If `a n / n` is bounded above, then it converges. -/
theorem tendsto_div_of_superadditive_error (hf : Monotone f)
    (hs : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ 2)
    (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n → a n + a m - f (n + m) ≤ a (n + m))
    (hbdd : BddAbove (Set.range fun n ↦ a n / n)) :
    ∃ L, Tendsto (fun n ↦ a n / n) atTop (𝓝 L) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_tendsto_zero ha hf hs
  obtain ⟨B, hB⟩ := hbdd
  set u : ℕ → ℝ := fun n ↦ a n / n
  have hbu : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨B, fun n ↦ hB ⟨n, rfl⟩⟩
  have hbl : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (hlow _ le_rfl 1 one_pos)
  refine ⟨limsup u atTop, tendsto_of_le_liminf_of_limsup_le ?_ le_rfl hbu hbl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hbl.isCoboundedUnder_le ?_
  filter_upwards [eventually_ge_atTop (max n₀ 1),
    hδ.eventually (gt_mem_nhds (half_pos hε))] with m hm hδm
  have := le_liminf_of_le hbu.isCoboundedUnder_ge (hlow m hm _ (half_pos hε))
  simp only [u] at this ⊢
  linarith

/-- **Fekete's lemma with an error term** (de Bruijn and Erdős), unbounded case. Under the
hypotheses of `TauCeti.tendsto_div_of_superadditive_error`, if `a n / n` is not bounded above,
then it tends to `+∞`. -/
theorem tendsto_div_atTop_of_superadditive_error (hf : Monotone f)
    (hs : Summable fun n : ℕ ↦ f n / (n : ℝ) ^ 2)
    (ha : ∀ n m, n₀ ≤ n → n₀ ≤ m → n ≤ 2 * m → m ≤ 2 * n → a n + a m - f (n + m) ≤ a (n + m))
    (hbdd : ¬BddAbove (Set.range fun n ↦ a n / n)) :
    Tendsto (fun n ↦ a n / n) atTop atTop := by
  obtain ⟨δ, hδ, hlow⟩ := exists_tendsto_zero ha hf hs
  have hunb : ∀ M B, ∃ m, M ≤ m ∧ B < a m / m := by
    intro M B
    by_contra! h
    obtain ⟨B', hB'⟩ := ((Set.finite_Iio M).image fun n ↦ a n / n).bddAbove
    refine hbdd ⟨max B B', ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n M with hn | hn
    exacts [le_max_of_le_right (hB' ⟨n, hn, rfl⟩), le_max_of_le_left (h n hn)]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds one_pos))
  refine tendsto_atTop.2 fun B ↦ ?_
  obtain ⟨m, hm, hBm⟩ := hunb (max M (max n₀ 1)) (B + 2)
  filter_upwards [hlow m (le_of_max_le_right hm) 1 one_pos] with N hN
  have := hM m (le_of_max_le_left hm)
  linarith

end ErrorTerm

end TauCeti

/-- **Fekete's lemma** without a lower bound: for a subadditive real sequence `u`, `u n / n`
converges in `EReal` to the infimum `⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)`, which may
be `⊥`. -/
theorem Subadditive.tendsto_div_ereal {u : ℕ → ℝ} (hu : Subadditive u) :
    Tendsto (fun n : ℕ ↦ ((u n / n : ℝ) : EReal)) atTop
      (𝓝 (⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal))) := by
  set L : EReal := ⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun M hM ↦ ?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn ↦
      hl.trans_le (iInf₂_le (f := fun k _ ↦ ((u k / k : ℝ) : EReal)) n hn)
  · rcases EReal.exists_rat_btwn_of_lt hM with ⟨r, hr1, hr2⟩
    obtain ⟨m, hm, hmm⟩ := by simpa only [L, iInf_lt_iff] using hr1
    have h0 n : (u n).exp ^ (n : ℝ)⁻¹ = (u n / n).exp := by rw [← Real.exp_mul, div_eq_mul_inv]
    have hm_exp : (u m).exp ^ (m : ℝ)⁻¹ < Real.exp r := by
      rw [h0 m]
      exact Real.exp_lt_exp.mpr (EReal.coe_lt_coe_iff.mp hmm)
    have hev := hu.submultiplicative_exp.eventually_rpow_lt_of_rpow_lt
      (fun _ ↦ (Real.exp_pos _).le) hm.ne' hm_exp
    refine hev.mono fun n hn ↦ ?_
    have hlt_exp : (u n / n).exp < Real.exp r := by
      rw [← h0 n]
      exact hn
    exact (EReal.coe_lt_coe_iff.mpr (Real.exp_lt_exp.mp hlt_exp)).trans hr2

namespace TauCeti

/-- **Fekete's lemma** without a lower bound for sequences subadditive on positive indices: if
`u (m + n) ≤ u m + u n` for all `m, n > 0` (leaving `u 0` unconstrained), then `u n / n` converges
in `EReal` to `⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)`, which may be `⊥`. -/
theorem tendsto_div_ereal_of_subadditive {u : ℕ → ℝ}
    (hu : ∀ m n, 0 < m → 0 < n → u (m + n) ≤ u m + u n) :
    Tendsto (fun n : ℕ ↦ ((u n / n : ℝ) : EReal)) atTop
      (𝓝 (⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal))) := by
  let v : ℕ → ℝ := fun n ↦ if n = 0 then 0 else u n
  have hv : Subadditive v := fun m n ↦ by
    rcases eq_or_ne m 0 with rfl | hm; · simp [v]
    rcases eq_or_ne n 0 with rfl | hn; · simp [v]
    simpa [v, hm, hn] using hu m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)
  have hinf : (⨅ (n : ℕ) (_ : 0 < n), ((v n / n : ℝ) : EReal)) =
      ⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal) :=
    iInf_congr fun n ↦ iInf_congr fun hn ↦ by simp [v, hn.ne']
  rw [← hinf]
  exact hv.tendsto_div_ereal.congr'
    ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [v, hn.ne'])

/-- **Fekete's lemma** for sequences with values in `[-∞, ∞]`: if `u (m + n) ≤ u m + u n` for all
`m, n > 0` (leaving `u 0` unconstrained) and `u 1 ≠ ∞`, then `u n / n` converges to
`⨅ (n : ℕ) (_ : 0 < n), u n / n`, which may be `⊥`. -/
theorem _root_.EReal.tendsto_div_of_subadditive {u : ℕ → EReal} (h1 : u 1 ≠ ⊤)
    (hu : ∀ m n, 0 < m → 0 < n → u (m + n) ≤ u m + u n) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (⨅ (n : ℕ) (_ : 0 < n), u n / n)) := by
  have htop (n : ℕ) (hn : 0 < n) : u n ≠ ⊤ := by
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ n hn ih => exact ne_top_of_le_ne_top (EReal.add_ne_top ih h1) (hu n 1 hn one_pos)
  by_cases hbot : ∃ m, 0 < m ∧ u m = ⊥
  · -- After the first value `⊥` every value is `⊥`.
    obtain ⟨m, hm, hum⟩ := hbot
    have hdiv {n : ℕ} (hn : m < n) : u n / n = ⊥ := by
      have h := hu m (n - m) hm (Nat.sub_pos_of_lt hn)
      rw [Nat.add_sub_cancel' hn.le, hum, EReal.bot_add, le_bot_iff] at h
      rw [h, EReal.bot_div_of_pos_ne_top (by exact_mod_cast hm.trans hn) (EReal.natCast_ne_top n)]
    have hinf : ⨅ (n : ℕ) (_ : 0 < n), u n / n = ⊥ :=
      le_bot_iff.1 ((iInf₂_le (m + 1) m.succ_pos).trans_eq (hdiv m.lt_succ_self))
    rw [hinf]
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop m).mono fun n hn ↦ (hdiv hn).symm)
  · push Not at hbot
    have hcoe (n : ℕ) (hn : 0 < n) : (((u n).toReal / n : ℝ) : EReal) = u n / n := by
      rw [EReal.coe_div, EReal.coe_toReal (htop n hn) (hbot n hn), EReal.coe_natCast]
    have h := tendsto_div_ereal_of_subadditive (u := fun n ↦ (u n).toReal) fun m n hm hn ↦ by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal (htop m hm) (hbot m hm),
        EReal.coe_toReal (htop n hn) (hbot n hn),
        EReal.coe_toReal (htop _ (by lia)) (hbot _ (by lia))]
      exact hu m n hm hn
    rw [iInf_congr fun n ↦ iInf_congr (hcoe n)] at h
    exact h.congr' ((eventually_gt_atTop 0).mono hcoe)

/-- **Fekete's lemma** without an upper bound: for a real sequence `u` satisfying
`u m + u n ≤ u (m + n)` for all `m, n > 0` (leaving `u 0` unconstrained), `u n / n` converges in
`EReal` to the supremum `⨆ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)`, which may be `⊤`. -/
theorem tendsto_div_ereal_of_superadditive {u : ℕ → ℝ}
    (hu : ∀ m n, 0 < m → 0 < n → u m + u n ≤ u (m + n)) :
    Tendsto (fun n : ℕ ↦ ((u n / n : ℝ) : EReal)) atTop
      (𝓝 (⨆ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal))) := by
  have ht := (continuous_neg.tendsto _).comp <|
    tendsto_div_ereal_of_subadditive (u := fun n ↦ -u n) fun m n hm hn ↦
      (neg_le_neg (hu m n hm hn)).trans_eq (neg_add _ _)
  have hsup : -(⨅ (n : ℕ) (_ : 0 < n), ((-u n / n : ℝ) : EReal)) =
      ⨆ (n : ℕ) (_ : 0 < n), -((-u n / n : ℝ) : EReal) :=
    EReal.negOrderIso.map_iInf₂ _
  have hsup' : (⨆ (n : ℕ) (_ : 0 < n), -((-u n / n : ℝ) : EReal)) =
      ⨆ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal) :=
    iSup_congr fun n ↦ iSup_congr fun _ ↦ by simp [neg_div]
  rw [hsup, hsup'] at ht
  exact ht.congr fun n ↦ by simp [neg_div]

/-- **Greedy covering bound for two-index subadditive arrays.** Let `N, M : ℕ` and suppose
`F : ℕ → ℕ → ℝ` satisfies, for all `j : ℕ`, `F j (m + n) ≤ F j m + F (j + m) n` for all `m, n > 0`,
`F j r ≤ ∑ s ∈ Ico j (j + r), b s` for `0 < r < N` with `b ≥ 0`, and
`F j (t j) ≤ t j * c + h j` with `h ≥ 0` and step lengths `1 ≤ t j ≤ N`. Then for every `k < M`,
`F k (M - k) ≤ (M - k) * c + N * max (-c) 0 + ∑ s ∈ Ico k M, h s + ∑ s ∈ Ico (M - N) M, b s`,
where `M - N` denotes truncated natural subtraction. -/
theorem le_mul_add_mul_add_sum_add_sum_of_subadditive {F : ℕ → ℕ → ℝ} {b h : ℕ → ℝ} {t : ℕ → ℕ}
    {c : ℝ} {N M : ℕ} (hsub : ∀ j m n, 0 < m → 0 < n → F j (m + n) ≤ F j m + F (j + m) n)
    (hb : ∀ j r, 0 < r → r < N → F j r ≤ ∑ s ∈ Ico j (j + r), b s)
    (hb0 : ∀ s, 0 ≤ b s) (hh0 : ∀ s, 0 ≤ h s) (ht1 : ∀ j, 1 ≤ t j) (htN : ∀ j, t j ≤ N)
    (hstep : ∀ j, F j (t j) ≤ t j * c + h j) {k : ℕ} (hk : k < M) :
    F k (M - k) ≤ ((M - k : ℕ) : ℝ) * c + N * max (-c) 0 +
      (∑ s ∈ Ico k M, h s) + ∑ s ∈ Ico (M - N) M, b s := by
  induction d : M - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    have hlt : k < k + t k := Nat.lt_add_of_pos_right (ht1 k)
    rcases lt_trichotomy (k + t k) M with h1 | h1 | h1
    · have ih' := ih (M - (k + t k)) (by omega) h1 rfl
      have hf := hsub k (t k) (M - (k + t k)) (ht1 k) (by omega)
      have hadd : t k + (M - (k + t k)) = M - k := by omega
      rw [hadd] at hf
      have hsum : h k + ∑ s ∈ Ico (k + t k) M, h s ≤ ∑ s ∈ Ico k M, h s := by
        have h1' := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
        linarith [Finset.sum_Ico_consecutive h (le_of_lt hlt) (le_of_lt h1)]
      have hc : (t k : ℝ) * c + ((M - (k + t k) : ℕ) : ℝ) * c = ((M - k : ℕ) : ℝ) * c := by
        rw [← add_mul, ← Nat.cast_add, hadd]
      rw [← d]; linarith [hstep k]
    · have hMk : M - k = t k := by omega
      rw [← d, hMk]
      have hhk := Finset.single_le_sum (fun s _ ↦ hh0 s) (Finset.mem_Ico.mpr ⟨le_rfl, hk⟩)
      have hNK := mul_nonneg (Nat.cast_nonneg N) (le_max_right (-c) 0)
      have hb_sum : 0 ≤ ∑ s ∈ Ico (M - N) M, b s := Finset.sum_nonneg fun s _ ↦ hb0 s
      linarith [hstep k, hhk, hNK, hb_sum]
    · have hr : M - k < N := by have := htN k; omega
      have hfr := hb k (M - k) (by omega) hr
      rw [Nat.add_sub_cancel' hk.le] at hfr
      have hb_le := Finset.sum_le_sum_of_subset_of_nonneg (f := b) (s := Ico k M)
        (t := Ico (M - N) M) (Finset.Ico_subset_Ico_left (by omega)) fun _ _ _ ↦ hb0 _
      have hc_le : 0 ≤ ((M - k : ℕ) : ℝ) * c + (N : ℝ) * max (-c) 0 := by
        have hmkN : ((M - k : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hr.le
        nlinarith [le_max_left (-c) 0, le_max_right (-c) 0]
      have hh_sum : 0 ≤ ∑ s ∈ Ico k M, h s := Finset.sum_nonneg fun s _ ↦ hh0 s
      rw [← d]; linarith [hfr, hb_le, hc_le, hh_sum]

/-- **Fekete's lemma for supermultiplicative sequences.** If a positive sequence satisfies
`q m * q n ≤ q (m + n)` and is bounded by `C ^ n`, then its `n`-th roots `q n ^ (1 / n)`
converge to their supremum over `n ≥ 1`, which is positive. -/
theorem iSup_pos_and_tendsto_rpow_inv_of_supermultiplicative {q : ℕ → ℝ} (hpos : ∀ n, 0 < q n)
    (hmul : ∀ m n, q m * q n ≤ q (m + n)) {C : ℝ} (hC : ∀ n, q n ≤ C ^ n) :
    0 < ⨆ n : ℕ, q (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹ ∧
      Tendsto (fun n ↦ q n ^ (n : ℝ)⁻¹) atTop (𝓝 (⨆ n : ℕ, q (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹)) := by
  have hC₀ : 0 < C := by simpa using (hpos 1).trans_le (hC 1)
  have hroot n : 0 < q n ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos (hpos n) _
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ q (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (Real.rpow_le_rpow (hpos _).le (hC _) (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hC₀.le n.succ_ne_zero)
  have hle : ∀ n ≠ 0, q n ^ (n : ℝ)⁻¹ ≤ ⨆ n : ℕ, q (n + 1) ^ ((n + 1 : ℕ) : ℝ)⁻¹ := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact le_ciSup hbdd m
  have hS := (hroot 1).trans_le (hle 1 one_ne_zero)
  refine ⟨hS, ?_⟩
  -- The reciprocals `(q n)⁻¹` are submultiplicative, and their roots are bounded below by the
  -- reciprocal of the supremum.
  have hsub : Submultiplicative fun n ↦ (q n)⁻¹ := fun m n ↦ by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos (hpos m) (hpos n)) (hmul m n)
  have hnn n : 0 ≤ (q n)⁻¹ := (inv_pos.2 (hpos n)).le
  have hlim := hsub.tendsto_lim hnn
  have hlpos : 0 < hsub.lim := (inv_pos.2 hS).trans_le <|
    ge_of_tendsto hlim <| (eventually_ne_atTop 0).mono fun n hn ↦ by
      rw [Real.inv_rpow (hpos n).le]
      exact inv_anti₀ (hroot n) (hle n hn)
  have hlim' : Tendsto (fun n ↦ q n ^ (n : ℝ)⁻¹) atTop (𝓝 hsub.lim⁻¹) :=
    (hlim.inv₀ hlpos.ne').congr fun n ↦ by rw [Real.inv_rpow (hpos n).le, inv_inv]
  convert hlim' using 2
  refine le_antisymm (ciSup_le fun n ↦ ?_)
    (le_of_tendsto hlim' ((eventually_ne_atTop 0).mono hle))
  have h := hsub.lim_le_rpow hnn n.succ_ne_zero
  rwa [Real.inv_rpow (hpos _).le, le_inv_comm₀ hlpos (hroot _)] at h

/-- **Exponential lower bounds for supermultiplicative sequences.** Let `q` be
supermultiplicative and eventually positive. If `r ^ k ≤ q k` for a single `k ≠ 0`, then for every
`0 ≤ s < r` the bound `s ^ n ≤ q n` holds for all large `n`. The sequence may vanish or be negative
at small indices. -/
theorem eventually_pow_le_of_supermultiplicative {q : ℕ → ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < q n) (hmul : ∀ m n, q m * q n ≤ q (m + n)) {r s : ℝ} (hs : 0 ≤ s)
    (hsr : s < r) {k : ℕ} (hk : k ≠ 0) (hr : r ^ k ≤ q k) : ∀ᶠ n in atTop, s ^ n ≤ q n := by
  have hr0 : 0 < r := hs.trans_lt hsr
  have hqk : 0 ≤ q k := (pow_nonneg hr0.le k).trans hr
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hpos
  -- `q b / r ^ b` is at least some `c > 0` on the window `[J, J + k)`.
  obtain ⟨b₀, hb₀, hmin⟩ := (Finset.Ico J (J + k)).exists_min_image (fun b ↦ q b / r ^ b)
    ⟨J, by simp [Nat.pos_of_ne_zero hk]⟩
  have hc : 0 < q b₀ / r ^ b₀ := div_pos (hJ b₀ (Finset.mem_Ico.1 hb₀).1) (pow_pos hr0 _)
  have hpow : ∀ a, q k ^ a ≤ q (k * a) ∨ a = 0 := fun a ↦ by
    induction a with
    | zero => exact .inr rfl
    | succ a ih =>
      left
      obtain ih | rfl := ih
      · rw [pow_succ, Nat.mul_succ]
        exact (mul_le_mul_of_nonneg_right ih hqk).trans (hmul _ _)
      · simp
  have hlim : Tendsto (fun n : ℕ ↦ (s / r) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr0.le) ((div_lt_one hr0).2 hsr)
  filter_upwards [hlim.eventually (ge_mem_nhds hc), eventually_ge_atTop J] with n hn hnJ
  -- Write `n = k * a + b` with `b` in the window.
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b ∈ Finset.Ico J (J + k) ∧ n = k * a + b :=
    ⟨(n - J) / k, J + (n - J) % k, by simp [Nat.mod_lt _ (Nat.pos_of_ne_zero hk)], by
      have := Nat.div_add_mod (n - J) k
      omega⟩
  have hb' : q b₀ / r ^ b₀ * r ^ b ≤ q b := (le_div_iff₀ (pow_pos hr0 b)).1 (hmin b hb)
  have hqb : 0 ≤ q b := (hJ b (Finset.mem_Ico.1 hb).1).le
  have hstep : q k ^ a * q b ≤ q (k * a + b) := by
    obtain h | rfl := hpow a
    · exact (mul_le_mul_of_nonneg_right h hqb).trans (hmul _ _)
    · simp
  rw [div_pow, div_le_iff₀ (pow_pos hr0 _)] at hn
  calc s ^ (k * a + b) ≤ (r ^ k) ^ a * (q b₀ / r ^ b₀ * r ^ b) := by
        rw [← pow_mul]
        exact hn.trans_eq (by ring)
    _ ≤ q k ^ a * q b := by
        have := pow_nonneg hqk a
        gcongr
    _ ≤ q (k * a + b) := hstep

/-- **Fekete's lemma in `ℝ≥0∞`.** If `u : ℕ → ℝ≥0∞` is subadditive and `u 1` is finite, then
`u n / n` converges to its infimum `⨅ n, u (n + 1) / (n + 1)` over the positive indices. In
`ℝ≥0∞` subadditivity at the index `0` holds automatically, and finiteness of `u 1` cannot be
dropped: the subadditive sequence equal to `∞` at the odd indices and to `0` at the even ones
has no limit. -/
theorem tendsto_div_ennreal_of_subadditive {u : ℕ → ℝ≥0∞}
    (hu : ∀ m n, u (m + n) ≤ u m + u n) (h1 : u 1 ≠ ∞) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (⨅ n : ℕ, u (n + 1) / (n + 1))) := by
  have hfin (n : ℕ) : u (n + 1) ≠ ∞ := by
    induction n with
    | zero => exact h1
    | succ n ih => exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h1⟩) (hu (n + 1) 1)
  -- Apply Mathlib's Fekete lemma to the real sequence `v`, which agrees with `u` at the
  -- positive indices.
  set v : ℕ → ℝ := fun n ↦ (u n).toReal
  have hv : Subadditive v := fun m n ↦ by
    rcases m with _ | m
    · simp [v]
    rcases n with _ | n
    · simp [v]
    rw [← ENNReal.toReal_add (hfin m) (hfin n)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin m, hfin n⟩) (hu _ _)
  have hbdd : BddBelow (Set.range fun n ↦ v n / n) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have huv (n : ℕ) : u (n + 1) / (n + 1) = ENNReal.ofReal (v (n + 1) / (n + 1 : ℕ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal (hfin n),
      ENNReal.ofReal_natCast, Nat.cast_succ]
  have hlim : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (ENNReal.ofReal hv.lim)) := by
    refine (ENNReal.tendsto_ofReal (hv.tendsto_lim hbdd)).congr'
      (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.cast_succ] using (huv k).symm
  convert hlim using 2
  refine le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩))
    (le_iInf fun n ↦ ?_)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.cast_succ] using iInf_le (fun k : ℕ ↦ u (k + 1) / (k + 1)) k
  · rw [huv]
    exact ENNReal.ofReal_le_ofReal (hv.lim_le_div hbdd n.succ_ne_zero)

/-- **Fekete's lemma in `ℝ≥0∞`, allowing `u 1 = ∞`.** If `u : ℕ → ℝ≥0∞` is subadditive and
`u 1 ≤ u n` for every `n > 0`, then `u n / n` converges to its infimum
`⨅ n, u (n + 1) / (n + 1)` over the positive indices. When `u 1 = ∞`, every term of positive
index and the infimum are `∞`; otherwise this is `TauCeti.tendsto_div_ennreal_of_subadditive`. -/
theorem tendsto_div_ennreal_of_subadditive_of_le {u : ℕ → ℝ≥0∞}
    (hu : ∀ m n, u (m + n) ≤ u m + u n) (hle : ∀ n, 0 < n → u 1 ≤ u n) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (⨅ n : ℕ, u (n + 1) / (n + 1))) := by
  rcases ne_or_eq (u 1) ∞ with h1 | h1
  · exact tendsto_div_ennreal_of_subadditive hu h1
  have h (n : ℕ) (hn : 0 < n) : u n / n = ∞ := by
    rw [top_le_iff.1 (h1.symm.trans_le (hle n hn)),
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  have hinf : ⨅ n : ℕ, u (n + 1) / (n + 1) = ∞ := by
    simpa only [Nat.cast_succ] using iInf_eq_top.2 fun n ↦ h (n + 1) n.succ_pos
  rw [hinf]
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ (h n hn).symm⟩)

/-- **Fekete's lemma in `ℝ≥0∞` for superadditive sequences.** If `u : ℕ → ℝ≥0∞` satisfies
`u m + u n ≤ u (m + n)` for all `m, n`, then `u n / n` converges to its supremum
`⨆ n, u (n + 1) / (n + 1)` over the positive indices. No finiteness hypothesis is needed: the
terms and the limit may be `∞`. When every term is finite, this is
`TauCeti.tendsto_div_ereal_of_superadditive` transferred to `ℝ≥0∞`. -/
theorem tendsto_div_ennreal_of_superadditive {u : ℕ → ℝ≥0∞}
    (hu : ∀ m n, u m + u n ≤ u (m + n)) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 (⨆ n : ℕ, u (n + 1) / (n + 1))) := by
  have hle (n : ℕ) (hn : n ≠ 0) : u n / n ≤ ⨆ n : ℕ, u (n + 1) / (n + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa only [Nat.cast_succ] using le_iSup (fun m : ℕ ↦ u (m + 1) / (m + 1)) m
  by_cases htop : ∃ k, u k = ∞
  · -- as every term is nonnegative, `u` is monotone, so the tail and the supremum are `∞`
    obtain ⟨k, hk⟩ := htop
    have hmono : Monotone u := monotone_nat_of_le_succ fun n ↦ le_self_add.trans (hu n 1)
    have hev : ∀ᶠ n : ℕ in atTop, u n / n = ∞ := by
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [top_unique (hk ▸ hmono hn : ∞ ≤ u n),
        ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
    obtain ⟨n, hn, hn0⟩ := (hev.and (eventually_ne_atTop 0)).exists
    rw [top_unique (hn ▸ hle n hn0 : ∞ ≤ ⨆ n : ℕ, u (n + 1) / (n + 1))]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
  -- otherwise apply the `EReal` lemma to the real sequence `v`
  push Not at htop
  set v : ℕ → ℝ := fun n ↦ (u n).toReal
  have hv (m n : ℕ) (_ : 0 < m) (_ : 0 < n) : v m + v n ≤ v (m + n) := by
    rw [← ENNReal.toReal_add (htop m) (htop n)]
    exact ENNReal.toReal_mono (htop _) (hu m n)
  have huv (n : ℕ) (hn : n ≠ 0) : u n / n = ((v n / n : ℝ) : EReal).toENNReal := by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal (htop n),
      ENNReal.ofReal_natCast]
  have hlim := (EReal.continuous_toENNReal.tendsto _).comp (tendsto_div_ereal_of_superadditive hv)
  replace hlim : Tendsto (fun n : ℕ ↦ u n / n) atTop _ :=
    hlim.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ (huv n hn).symm)
  convert hlim using 2
  refine le_antisymm (iSup_le fun n ↦ ?_)
    (le_of_tendsto hlim ((eventually_ne_atTop 0).mono hle))
  rw [← Nat.cast_succ, huv _ n.succ_ne_zero]
  exact EReal.toENNReal_le_toENNReal
    (le_iSup₂_of_le (f := fun n (_ : 0 < n) ↦ ((v n / n : ℝ) : EReal)) (n + 1) n.succ_pos le_rfl)

end TauCeti
