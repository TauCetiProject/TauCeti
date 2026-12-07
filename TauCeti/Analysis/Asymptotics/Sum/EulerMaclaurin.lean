/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.NumberTheory.ZetaValues

/-!
# The Euler–Maclaurin summation formula

For integers `a ≤ n`, the Euler–Maclaurin formula expresses `∑_{j=a}^n f(j)` through the
integral `∫_a^n f`, the endpoint values of `f` and of its odd-order derivatives weighted by
Bernoulli numbers, and an exact remainder integral against the periodic Bernoulli function
`Bₖ({x})`, where `{x} = x - ⌊x⌋` is the fractional part, written
`bernoulliFun k (Int.fract x)`. The function `f` takes values in a real Banach space `E`, so
complex-valued `f` is included.

For the first-order formula, the endpoints may instead be real `0 ≤ a ≤ b`. The sum runs over
natural indices in `(⌊a⌋₊, ⌊b⌋₊]`, with endpoint terms
`B₁({a}) • f a - B₁({b}) • f b`, where `B₁({x}) = bernoulliFun 1 (Int.fract x)`.

It is the basic tool for the asymptotics of sums `∑_{j<n} f(j)` as `n → ∞`, such as those of
`∑ j^α`, `∑ 1/j` and `∑ j log j`: the remainder integral is controlled by `f^{(k)}` alone.

## Main results

* `TauCeti.sum_Ioc_floor_eq_eulerMaclaurin_one`: the first-order formula for nonnegative real
  endpoints and a real Banach-valued function with pointwise derivative and integrable derivative.
  The finite sum is over the natural indices between the endpoint floors.
* `TauCeti.abs_bernoulliFun_one_fract_le`, `TauCeti.norm_bernoulliFun_one_fract_le` and
  `TauCeti.isBigO_bernoulliFun_one_fract`: the sawtooth `B₁({x}) = {x} - 1/2` is bounded by `1/2`,
  also viewed in `ℂ`, hence `O(1)` along every filter.
* `TauCeti.exists_norm_bernoulliFun_fract_le`: every periodic Bernoulli function `Bₖ({x})` is
  bounded.
* `IntervalIntegrable.bernoulliFun_fract_smul`: the remainder integrands
  `Bₖ({x}) g(x)` are interval integrable whenever `g` is.
* `TauCeti.intervalIntegrable_bernoulliFun_fract`: `Bₖ({x})` is interval integrable.
* `TauCeti.integral_bernoulliFun_fract_add_intCast_eq_zero`: for `k ≠ 0`, the periodic Bernoulli
  function `Bₖ({x})` has integral zero over every interval of integer length.
* `TauCeti.sum_Icc_eq_eulerMaclaurin_of_hasDerivAt`: the formula of any order `k ≥ 1`, for a
  family `g` with `g 0 = f` continuous on `[a, n]` up to order `k - 1`, each `g i` having
  derivative `g (i + 1)` on `(a, n)`, and `g k` interval integrable:
  `∑_{j=a}^n g₀(j) = ∫_a^n g₀ + (g₀(a) + g₀(n))/2 + ∑_{s=2}^k Bₛ/s! (g_{s-1}(n) - g_{s-1}(a))
    - (-1)^k/k! ∫_a^n Bₖ({x}) g_k(x) dx`.
* `TauCeti.sum_Icc_eq_eulerMaclaurin`: the even-order form of DLMF 2.10.1 for `f` of class
  `C^{2m}` on `[a, n]`, with derivatives taken within `[a, n]`, and remainder
  `∫_a^n (B_{2m} - B_{2m}({x}))/(2m)! f^{(2m)}(x) dx`.
* `TauCeti.exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq`: the mean value form of that
  remainder on `[0, N]`: the kernel `(B_{2k} - B_{2k}({x}))/(2k)!` has constant sign
  (`TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg`) and integral
  `B_{2k} N/(2k)!`, so the integral against a continuous `g` is `B_{2k}/(2k)! N g(z)` for some
  `z ∈ (0, N)`.

The integer-endpoint proof integrates by parts on each unit interval `[j, j + 1]`, on whose
interior `(j, j + 1)` we have `Bₖ({x}) = Bₖ(x - j)` (the endpoints do not affect the integral),
using `Bₖ' = k Bₖ₋₁`
(`hasDerivAt_bernoulliFun`), `Bₖ(1) = Bₖ(0) = Bₖ` for `k ≠ 1`
(`bernoulliFun_endpoints_eq_of_ne_one`) and the vanishing of the odd Bernoulli numbers beyond
`B₁` (`bernoulli_eq_zero_of_odd`).

The first-order real-endpoint proof rearranges Abel summation; continuous real duals lift the
scalar identity to Banach-valued functions.

## References

* [PNT+ real-endpoint Euler–Maclaurin proof]
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/5754873e8dae73f3b50f8f2b7a4f0b15d4df58aa/PrimeNumberTheoremAnd/EulerMaclaurin.lean),
  for the Abel-summation rearrangement.
* NIST *Digital Library of Mathematical Functions*, §2.10(i), formula 2.10.1.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §1.
-/

public section

open Finset intervalIntegral MeasureTheory
open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The periodic Bernoulli function `Bₖ({x})`, where `{x} = x - ⌊x⌋`, is bounded: `Bₖ` is
continuous on the compact interval `[0, 1]`, which contains every fractional part. -/
theorem TauCeti.exists_norm_bernoulliFun_fract_le (k : ℕ) :
    ∃ M, ∀ x : ℝ, ‖bernoulliFun k (Int.fract x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  exact ⟨M, fun x => hM _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩

omit [CompleteSpace E] in
/-- The product of an interval integrable function with the periodic Bernoulli function
`Bₖ({x})`, where `{x} = x - ⌊x⌋`, is interval integrable, so the remainder integrals of the
Euler–Maclaurin formula exist. -/
theorem IntervalIntegrable.bernoulliFun_fract_smul {u : ℝ → E} {a b : ℝ}
    (hu : IntervalIntegrable u volume a b) (k : ℕ) :
    IntervalIntegrable (fun x => bernoulliFun k (Int.fract x) • u x) volume a b := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_bernoulliFun_fract_le k
  rw [intervalIntegrable_iff] at hu ⊢
  exact hu.bdd_smul C
    ((continuous_bernoulliFun k).measurable.comp measurable_fract).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

namespace TauCeti

/-- The periodic Bernoulli function `Bₖ({x})`, where `{x} = x - ⌊x⌋`, is interval integrable on
every interval. -/
theorem intervalIntegrable_bernoulliFun_fract (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ bernoulliFun k (Int.fract x)) volume a b := by
  simpa only [smul_eq_mul, mul_one] using
    (intervalIntegrable_const (c := (1 : ℝ))).bernoulliFun_fract_smul k

/-- For `k ≠ 0`, the periodic Bernoulli function `Bₖ({x})` has integral zero over every interval
`[t, t + n]` of integer length: it is `1`-periodic with integral zero over `[0, 1]`. -/
theorem integral_bernoulliFun_fract_add_intCast_eq_zero {k : ℕ} (hk : k ≠ 0) (t : ℝ) (n : ℤ) :
    ∫ x in t..t + n, bernoulliFun k (Int.fract x) = 0 := by
  have hper : Function.Periodic (fun x : ℝ ↦ bernoulliFun k (Int.fract x)) 1 :=
    fun x ↦ congrArg (bernoulliFun k) (Int.fract_add_one x)
  have hone : ∫ x in t..t + 1, bernoulliFun k (Int.fract x) = 0 := by
    rw [hper.intervalIntegral_add_eq t 0, zero_add]
    calc ∫ x in (0 : ℝ)..1, bernoulliFun k (Int.fract x) = ∫ x in (0 : ℝ)..1, bernoulliFun k x :=
          integral_congr_uIoo fun x hx ↦ by
            rw [Set.uIoo_of_le zero_le_one] at hx
            exact congrArg (bernoulliFun k) (Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩)
      _ = 0 := integral_bernoulliFun_eq_zero hk
  simpa only [zsmul_eq_mul, mul_one, hone, mul_zero] using
    hper.intervalIntegral_add_zsmul_eq n t (intervalIntegrable_bernoulliFun_fract k)

/-- The sawtooth `B₁({x}) = {x} - 1/2`, the periodic Bernoulli function of order one, has absolute
value at most `1/2`. -/
theorem abs_bernoulliFun_one_fract_le (x : ℝ) : |bernoulliFun 1 (Int.fract x)| ≤ 1 / 2 := by
  rw [bernoulliFun_one, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

/-- The sawtooth `B₁({x})`, viewed in `ℂ`, has norm at most `1/2`. -/
theorem norm_bernoulliFun_one_fract_le (x : ℝ) : ‖(bernoulliFun 1 (Int.fract x) : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_bernoulliFun_one_fract_le x

/-- The sawtooth `B₁({x}) = {x} - 1/2` is bounded, so it is `O(1)` along every filter. -/
theorem isBigO_bernoulliFun_one_fract (l : Filter ℝ) :
    (fun x ↦ bernoulliFun 1 (Int.fract x)) =O[l] fun _ ↦ (1 : ℝ) :=
  Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, norm_one, mul_one] using abs_bernoulliFun_one_fract_le x)

/-- One integration by parts against a shifted Bernoulli polynomial on `[t, t + 1]`. -/
private theorem integral_bernoulliFun_sub_smul {u u' : ℝ → E} {t : ℝ} (k : ℕ)
    (hu : ContinuousOn u (Set.Icc t (t + 1)))
    (hderiv : ∀ x ∈ Set.Ioo t (t + 1), HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable u' volume t (t + 1)) :
    ∫ x in t..t + 1, bernoulliFun k (x - t) • u x =
      ((k + 1 : ℝ)⁻¹ * bernoulliFun (k + 1) 1) • u (t + 1) -
        ((k + 1 : ℝ)⁻¹ * bernoulliFun (k + 1) 0) • u t -
        (k + 1 : ℝ)⁻¹ • ∫ x in t..t + 1, bernoulliFun (k + 1) (x - t) • u' x := by
  have ht : t ≤ t + 1 := by linarith
  have hB : ∀ x, HasDerivAt (fun x => (k + 1 : ℝ)⁻¹ * bernoulliFun (k + 1) (x - t))
      (bernoulliFun k (x - t)) x := fun x => by
    simpa [div_eq_inv_mul] using (antideriv_bernoulliFun k (x - t)).comp_sub_const x t
  have h := integral_smul_deriv_eq_deriv_smul_of_hasDerivAt (by fun_prop)
    (by rwa [Set.uIcc_of_le ht]) (fun x _ => hB x)
    (fun x hx => hderiv x (by rwa [min_eq_left ht, max_eq_right ht] at hx))
    ((by fun_prop : Continuous _).intervalIntegrable _ _) hint
  simp only [add_sub_cancel_left, sub_self, mul_smul, intervalIntegral.integral_smul] at h
  rw [mul_smul, mul_smul, h]
  abel

/-- The Euler–Maclaurin formula of order `k ≥ 1` on one unit interval `[t, t + 1]`, with the
remainder written against the shifted Bernoulli polynomial `Bₖ(x - t)`. -/
private theorem inv_two_smul_add_eq_eulerMaclaurin {g : ℕ → ℝ → E} {t : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc t (t + 1)))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo t (t + 1), HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume t (t + 1)) :
    (2 : ℝ)⁻¹ • (g 0 t + g 0 (t + 1)) = (∫ x in t..t + 1, g 0 x) +
      ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) (t + 1) - g (s - 1) t) -
      ((-1) ^ k / k ! : ℝ) • ∫ x in t..t + 1, bernoulliFun k (x - t) • g k x := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := integral_bernoulliFun_sub_smul 0 (hcont 0 one_pos) (hderiv 0 one_pos) hint
    simp only [bernoulliFun_zero, one_smul, zero_add, Nat.cast_zero, inv_one, one_mul,
      bernoulliFun_eval_one, bernoulliFun_eval_zero, bernoulli_one] at h
    rw [Icc_eq_empty (by norm_num), sum_empty, h]
    norm_num
    module
  | succ k hk ih =>
    have hgk : IntervalIntegrable (g k) volume t (t + 1) :=
      ((hcont k (by omega)).mono (Set.uIcc_of_le (by linarith)).subset).intervalIntegrable
    have h := integral_bernoulliFun_sub_smul k (hcont k (by omega)) (hderiv k (by omega)) hint
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero] at h
    -- `(-1)^k Bₖ₊₁ = -Bₖ₊₁`: either `k` is odd, or `k + 1 ≥ 3` is odd and `Bₖ₊₁ = 0`.
    have hB : (-1 : ℝ) ^ k * bernoulli (k + 1) = -bernoulli (k + 1) := by
      rcases Nat.even_or_odd k with he | ho
      · simp [bernoulli_eq_zero_of_odd he.add_one (by omega)]
      · rw [ho.neg_one_pow, neg_one_mul]
    rw [ih (fun i hi => hcont i (by omega)) (fun i hi => hderiv i (by omega)) hgk, h,
      sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (norm := module)
      (-(k ! : ℝ)⁻¹ * (k + 1 : ℝ)⁻¹ * hB) • (g k (t + 1) - g k t)

/-- On `(n, n + 1)` the periodic Bernoulli function is the shifted Bernoulli polynomial. -/
private theorem eqOn_bernoulliFun_fract (k : ℕ) (n : ℤ) :
    Set.EqOn (fun x => bernoulliFun k (Int.fract x)) (fun x => bernoulliFun k (x - n))
      (Set.uIoo (n : ℝ) (n + 1)) := by
  intro x hx
  rw [Set.uIoo_of_le (by linarith)] at hx
  simp only [Int.fract, Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩]

/-- **Euler–Maclaurin formula** of order `k ≥ 1`. Let `g 0 = f` and suppose that, on `[a, n]`
for integers `a ≤ n`, each `g i` with `i < k` is continuous and has derivative `g (i + 1)` at
every interior point, and that `g k` is interval integrable. Then
`∑_{j=a}^n f(j) = ∫_a^n f + (f(a) + f(n))/2 + ∑_{s=2}^k Bₛ/s! (g_{s-1}(n) - g_{s-1}(a))
  - (-1)^k/k! ∫_a^n Bₖ({x}) g_k(x) dx`,
where `Bₖ({x})`, with `{x} = x - ⌊x⌋` the fractional part, is the periodic Bernoulli
function. -/
theorem sum_Icc_eq_eulerMaclaurin_of_hasDerivAt {g : ℕ → ℝ → E} {a n : ℤ} (han : a ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (hcont : ∀ i < k, ContinuousOn (g i) (Set.Icc (a : ℝ) n))
    (hderiv : ∀ i < k, ∀ x ∈ Set.Ioo (a : ℝ) n, HasDerivAt (g i) (g (i + 1) x) x)
    (hint : IntervalIntegrable (g k) volume a n) :
    ∑ j ∈ Icc a n, g 0 j = (∫ x in a..n, g 0 x) + (2 : ℝ)⁻¹ • (g 0 a + g 0 n) +
      ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) n - g (s - 1) a) -
      ((-1) ^ k / k ! : ℝ) • ∫ x in a..n, bernoulliFun k (Int.fract x) • g k x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = a + m := ⟨(n - a).toNat, by omega⟩
  clear han
  induction m with
  | zero => simp [← two_smul ℝ (g 0 a), smul_smul]
  | succ m ih =>
    -- Split `[a, a + m + 1]` as `[a, a + m] ∪ [a + m, a + m + 1]`.
    set t : ℝ := a + m with ht
    have hcast : (((a + (m + 1 : ℕ) : ℤ)) : ℝ) = t + 1 := by push_cast; ring
    have hcast' : (((a + m : ℤ)) : ℝ) = t := by push_cast; ring
    rw [hcast] at hcont hderiv hint ⊢
    rw [hcast'] at ih
    have ha : (a : ℝ) ≤ t := by rw [ht]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have h₁ : Set.uIcc (a : ℝ) t ⊆ Set.Icc (a : ℝ) (t + 1) := by
      rw [Set.uIcc_of_le ha]; exact Set.Icc_subset_Icc_right (by linarith)
    have h₂ : Set.uIcc t (t + 1) ⊆ Set.Icc (a : ℝ) (t + 1) := by
      rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left ha
    have hab : Set.uIcc (a : ℝ) (t + 1) = Set.Icc (a : ℝ) (t + 1) := Set.uIcc_of_le (by linarith)
    have hint₁ : IntervalIntegrable (g k) volume a t := hint.mono_set (hab ▸ h₁)
    have hint₂ : IntervalIntegrable (g k) volume t (t + 1) := hint.mono_set (hab ▸ h₂)
    have hg₁ : IntervalIntegrable (g 0) volume a t :=
      ((hcont 0 hk).mono h₁).intervalIntegrable
    have hg₂ : IntervalIntegrable (g 0) volume t (t + 1) :=
      ((hcont 0 hk).mono h₂).intervalIntegrable
    have hunit := inv_two_smul_add_eq_eulerMaclaurin (t := t) hk
      (fun i hi => (hcont i hi).mono (Set.uIcc_of_le (by linarith : t ≤ t + 1) ▸ h₂))
      (fun i hi x hx => hderiv i hi x ⟨ha.trans_lt hx.1, hx.2⟩) hint₂
    rw [← integral_congr_uIoo fun x hx => congrArg (· • g k x) (by
      simpa [ht] using eqOn_bernoulliFun_fract k (a + m) (by simpa [ht] using hx))] at hunit
    have hsum : Icc a (a + (m + 1 : ℕ)) = insert (a + m + 1) (Icc a (a + m)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hsum, sum_insert (by simp), ih (fun i hi => (hcont i hi).mono (Set.uIcc_of_le ha ▸ h₁))
      (fun i hi x hx => hderiv i hi x ⟨hx.1, hx.2.trans (by linarith)⟩) hint₁,
      ← integral_add_adjacent_intervals hg₁ hg₂,
      ← integral_add_adjacent_intervals (hint₁.bernoulliFun_fract_smul k)
        (hint₂.bernoulliFun_fract_smul k)]
    have hlast : ((a + m + 1 : ℤ) : ℝ) = t + 1 := by push_cast; ring
    have hΔ : ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) (t + 1) - g (s - 1) a) =
        ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) t - g (s - 1) a) +
          ∑ s ∈ Icc 2 k, (bernoulli s / s ! : ℝ) • (g (s - 1) (t + 1) - g (s - 1) t) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by module
    rw [hlast, hΔ]
    linear_combination (norm := module) hunit

/-- Reindex an Euler–Maclaurin Bernoulli sum over `s ∈ Icc 2 (2 * m)` to even indices
`j ∈ Icc 1 m`, discarding the odd-index terms via `bernoulli_eq_zero_of_odd`. -/
theorem sum_Icc_two_mul_bernoulli_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (m : ℕ) (v : ℕ → M) :
    ∑ s ∈ Icc 2 (2 * m), (bernoulli s / (s ! : ℝ) : ℝ) • v s =
      ∑ j ∈ Icc 1 m, (bernoulli (2 * j) / ((2 * j)! : ℝ) : ℝ) • v (2 * j) := by
  have hfilt :
      ∑ s ∈ Icc 2 (2 * m), (bernoulli s / (s ! : ℝ) : ℝ) • v s =
        ∑ s ∈ (Icc 2 (2 * m)).filter Even, (bernoulli s / (s ! : ℝ) : ℝ) • v s := by
    refine (Finset.sum_filter_of_ne fun s hs hne ↦ ?_).symm
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    apply hne
    rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, zero_div, zero_smul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs
    rcases hs.2 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
  · intro j _
    rfl

/-- **Euler–Maclaurin formula** (DLMF 2.10.1). For integers `a ≤ n`, `m ≥ 1` and `f` of class
`C^{2m}` on `[a, n]`, with derivatives `f^{(i)}` taken within `[a, n]`,
`∑_{j=a}^n f(j) = ∫_a^n f + f(a)/2 + f(n)/2
  + ∑_{s=1}^{m-1} B_{2s}/(2s)! (f^{(2s-1)}(n) - f^{(2s-1)}(a))
  + ∫_a^n (B_{2m} - B_{2m}({x}))/(2m)! f^{(2m)}(x) dx`,
where `B_{2m}({x})`, with `{x} = x - ⌊x⌋` the fractional part, is the periodic Bernoulli
function. -/
theorem sum_Icc_eq_eulerMaclaurin {f : ℝ → E} {a n : ℤ} (han : a ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (hf : ContDiffOn ℝ (2 * m : ℕ) f (Set.Icc (a : ℝ) n)) :
    ∑ j ∈ Icc a n, f j = (∫ x in a..n, f x) + (2 : ℝ)⁻¹ • f a + (2 : ℝ)⁻¹ • f n +
      ∑ s ∈ Ico 1 m, (bernoulli (2 * s) / (2 * s)! : ℝ) •
        (iteratedDerivWithin (2 * s - 1) f (Set.Icc a n) n -
          iteratedDerivWithin (2 * s - 1) f (Set.Icc a n) a) +
      ∫ x in a..n, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) / (2 * m)!) •
        iteratedDerivWithin (2 * m) f (Set.Icc a n) x := by
  rcases han.lt_or_eq with han | rfl
  swap
  · simp [← add_smul]
    norm_num
  set g : ℕ → ℝ → E := fun i => iteratedDerivWithin i f (Set.Icc a n) with hg
  have han' : (a : ℝ) ≤ n := by exact_mod_cast han.le
  have hU : UniqueDiffOn ℝ (Set.Icc (a : ℝ) n) := uniqueDiffOn_Icc (by exact_mod_cast han)
  have hcont : ∀ i ≤ 2 * m, ContinuousOn (g i) (Set.Icc (a : ℝ) n) := fun i hi =>
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hU
  have hderiv : ∀ i < 2 * m, ∀ x ∈ Set.Ioo (a : ℝ) n, HasDerivAt (g i) (g (i + 1) x) x := by
    intro i hi x hx
    have hx' : Set.Icc (a : ℝ) n ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hd := hf.differentiableOn_iteratedDerivWithin (m := i) (by exact_mod_cast hi) hU x
      (Set.Ioo_subset_Icc_self hx)
    simp only [hg, iteratedDerivWithin_succ, derivWithin_of_mem_nhds hx']
    exact (hd.differentiableAt hx').hasDerivAt
  have hint : ∀ i ≤ 2 * m, IntervalIntegrable (g i) volume a n := fun i hi =>
    (hcont i hi).intervalIntegrable_of_Icc han'
  have hEM := sum_Icc_eq_eulerMaclaurin_of_hasDerivAt (g := g) han.le (k := 2 * m) (by omega)
    (fun i hi => hcont i hi.le) hderiv (hint _ le_rfl)
  -- The `s = m` term is absorbed into the remainder by
  -- `∫_a^n f^{(2m)} = f^{(2m-1)}(n) - f^{(2m-1)}(a)`.
  have hFTC : ∫ x in a..n, g (2 * m) x = g (2 * m - 1) n - g (2 * m - 1) a := by
    have h := integral_eq_sub_of_hasDerivAt_of_le han' (hcont (2 * m - 1) (by omega))
      (fun x hx => hderiv (2 * m - 1) (by omega) x hx) (hint (2 * m - 1 + 1) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at h
  rw [sum_Icc_two_mul_bernoulli_smul m (fun s ↦ g (s - 1) n - g (s - 1) a),
    ← Finset.Ico_add_one_right_eq_Icc 1 m, sum_Ico_succ_top hm] at hEM
  have hR : ∫ x in a..n, ((bernoulli (2 * m) - bernoulliFun (2 * m) (Int.fract x)) / (2 * m)!) •
        g (2 * m) x =
      (bernoulli (2 * m) / (2 * m)! : ℝ) • (∫ x in a..n, g (2 * m) x) -
        (1 / (2 * m)! : ℝ) • ∫ x in a..n, bernoulliFun (2 * m) (Int.fract x) • g (2 * m) x := by
    have h₁ : IntervalIntegrable (fun x => (bernoulli (2 * m) / (2 * m)! : ℝ) • g (2 * m) x)
        volume a n := (hint _ le_rfl).smul _
    have h₂ : IntervalIntegrable (fun x => (1 / (2 * m)! : ℝ) •
        bernoulliFun (2 * m) (Int.fract x) • g (2 * m) x) volume a n :=
      ((hint _ le_rfl).bernoulliFun_fract_smul _).smul _
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_sub h₁ h₂]
    exact integral_congr fun x _ => by module
  simp only [hg, iteratedDerivWithin_zero] at hEM hR hFTC ⊢
  rw [hEM, hR, hFTC, pow_mul, neg_one_sq, one_pow]
  module

/-- **Mean value form of the Euler–Maclaurin remainder.** For `k ≠ 0`, `0 < N` and `g` continuous
on `[0, N]`, the integral of `g` against the kernel `(B_{2k} - B_{2k}({x})) / (2k)!` over `[0, N]`
is `B_{2k} / (2k)! * N * g z` for some `z ∈ (0, N)`: the kernel has constant sign and integral
`B_{2k} N / (2k)!`. -/
theorem exists_integral_bernoulli_sub_bernoulliFun_fract_mul_eq {g : ℝ → ℝ} {k N : ℕ}
    (hk : k ≠ 0) (hN : 0 < N) (hg : ContinuousOn g (Set.Icc 0 (N : ℝ))) :
    ∃ z ∈ Set.Ioo (0 : ℝ) N,
      ∫ x in (0 : ℝ)..N,
          ((bernoulli (2 * k) : ℝ) - bernoulliFun (2 * k) (Int.fract x)) / (2 * k)! * g x =
        (bernoulli (2 * k) : ℝ) / (2 * k)! * N * g z := by
  set b : ℝ := (bernoulli (2 * k) : ℝ)
  set B : ℝ → ℝ := fun x ↦ bernoulliFun (2 * k) (Int.fract x)
  set q : ℝ := (-1) ^ (k + 1)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hI {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntervalIntegrable (fun x ↦ (b - B x) * u x) volume 0 N := by
    simpa only [sub_mul, B, smul_eq_mul] using
      (hu.const_mul b).sub (hu.bernoulliFun_fract_smul (2 * k))
  have hrestrict {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 N) :
      IntegrableOn u (Set.Ioo 0 (N : ℝ)) := by
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hu.1
  have hW : IntervalIntegrable (fun x ↦ q * (b - B x)) volume 0 N := by
    simpa only [mul_one] using (hI (intervalIntegrable_const (c := (1 : ℝ)))).const_mul q
  have hWg : IntervalIntegrable (fun x ↦ g x * (q * (b - B x))) volume 0 N := by
    simpa only [mul_assoc, mul_comm (g _), mul_left_comm (g _)] using
      (hI (hg.intervalIntegrable_of_Icc hN'.le)).const_mul q
  obtain ⟨z, hz, hmean⟩ := exists_eq_const_mul_setIntegral_of_nonneg (isConnected_Ioo hN')
    measurableSet_Ioo (hg.mono Set.Ioo_subset_Icc_self) (hrestrict hW) (hrestrict hWg)
    fun x _ ↦ neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg k x
  simp only [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hN'.le] at hmean
  have hweight : ∫ x in (0 : ℝ)..N, b - B x = N * b := by
    have hB := integral_bernoulliFun_fract_add_intCast_eq_zero (k := 2 * k) (by omega) 0 N
    rw [zero_add, Int.cast_natCast] at hB
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegrable_bernoulliFun_fract (2 * k) 0 N),
      intervalIntegral.integral_const, hB, smul_eq_mul, sub_zero, sub_zero]
  have hraw : ∫ x in (0 : ℝ)..N, (b - B x) * g x = N * b * g z := by
    refine mul_left_cancel₀ (pow_ne_zero (k + 1) (neg_ne_zero.mpr one_ne_zero) : q ≠ 0) ?_
    simp only [mul_comm (g _), mul_assoc, intervalIntegral.integral_const_mul, hweight] at hmean
    simpa only [mul_assoc, mul_left_comm (g _), intervalIntegral.integral_const_mul] using hmean
  refine ⟨z, hz, ?_⟩
  calc _ = ((2 * k)! : ℝ)⁻¹ * ∫ x in (0 : ℝ)..N, (b - B x) * g x := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = _ := by rw [hraw]; ring

/-- The scalar finite-remainder assembly used to test the vector identity by real duals. -/
private theorem sum_Ioc_floor_eq_eulerMaclaurin_one_real {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntervalIntegrable (deriv f) volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      bernoulliFun 1 (Int.fract a) * f a - bernoulliFun 1 (Int.fract b) * f b +
      (∫ t in a..b, f t) + ∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv f t := by
  have hB : IntervalIntegrable (fun t => bernoulliFun 1 (Int.fract t) * deriv f t)
      volume a b := by simpa only [smul_eq_mul] using hf_int.bernoulliFun_fract_smul 1
  have hD : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t :=
    fun t ht => (hf_diff t ((Set.uIcc_of_le hab) ▸ ht)).hasDerivAt
  have hparts := integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ Set.uIcc a b) => (hasDerivAt_id t).add_const (1 / 2 : ℝ))
    hD intervalIntegrable_const hf_int
  simp only [one_mul, id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * (⌊t⌋₊ + 1)) =
      (∫ t in a..b, (t + 1 / 2) * deriv f t) -
        ∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv f t := by
    rw [← integral_sub (hf_int.continuousOn_mul (by fun_prop)) hB]
    apply integral_congr
    intro t ht
    have ht0 : 0 ≤ t := ha.trans (((Set.uIcc_of_le hab) ▸ ht).1)
    simp only [bernoulliFun_one, Int.fract, ← Int.natCast_floor_eq_floor ht0]
    push_cast
    ring
  have hsum := sum_mul_eq_sub_sub_integral_mul (fun _ => (1 : ℝ)) ha hab hf_diff
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_int)
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hsum
  rw [← integral_of_le hab, hsplit, hparts] at hsum
  rw [bernoulliFun_one, bernoulliFun_one, Int.fract, Int.fract,
    ← Int.natCast_floor_eq_floor ha, ← Int.natCast_floor_eq_floor (ha.trans hab)]
  push_cast at hsum ⊢
  linarith

/-- First-order Euler–Maclaurin summation between nonnegative real endpoints.

The sum uses the half-open natural-index interval between the floors of the endpoints. Only
pointwise differentiability and integrability of the derivative are required; continuity of the
derivative is not assumed. The periodic Bernoulli function is `bernoulliFun 1 (Int.fract t)`.
-/
theorem sum_Ioc_floor_eq_eulerMaclaurin_one {f : ℝ → E} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntervalIntegrable (deriv f) volume a b) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      bernoulliFun 1 (Int.fract a) • f a - bernoulliFun 1 (Int.fract b) • f b +
      (∫ t in a..b, f t) + ∫ t in a..b, bernoulliFun 1 (Int.fract t) • deriv f t := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro L
  have hD (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x => L (f x)) (L (deriv f t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hf_diff t ht).hasDerivAt
  have hiL : IntervalIntegrable (fun t => L (deriv f t)) volume a b :=
    ⟨L.integrable_comp hf_int.1, L.integrable_comp hf_int.2⟩
  have hiD : IntervalIntegrable (deriv (fun t => L (f t))) volume a b :=
    hiL.congr fun t ht => (hD t ((Set.uIcc_of_le hab) ▸ (Set.uIoc_subset_uIcc ht))).deriv.symm
  have hFcont : ContinuousOn f (Set.uIcc a b) := fun t ht =>
    (hf_diff t ((Set.uIcc_of_le hab) ▸ ht)).continuousAt.continuousWithinAt
  have hB := hf_int.bernoulliFun_fract_smul 1
  have hI : (∫ t in a..b, bernoulliFun 1 (Int.fract t) * deriv (fun x => L (f x)) t) =
      L (∫ t in a..b, bernoulliFun 1 (Int.fract t) • deriv f t) := by
    rw [← L.intervalIntegral_comp_comm hB]
    apply integral_congr
    intro t ht
    dsimp only
    rw [(hD t ((Set.uIcc_of_le hab) ▸ ht)).deriv, map_smul, smul_eq_mul]
  have h := sum_Ioc_floor_eq_eulerMaclaurin_one_real ha hab
    (fun t ht => (hD t ht).differentiableAt) hiD
  rw [hI, L.intervalIntegral_comp_comm hFcont.intervalIntegrable] at h
  simpa only [map_sum, map_add, map_sub, map_smul, smul_eq_mul] using h

end TauCeti
