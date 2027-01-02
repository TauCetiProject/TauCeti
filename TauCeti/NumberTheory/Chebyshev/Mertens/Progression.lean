/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.NumberTheory.Chebyshev.LogPsiAP
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Tail
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.AbelSummation.Basic
import TauCeti.NumberTheory.Chebyshev.Mertens.Basic
import TauCeti.NumberTheory.Chebyshev.Mertens.WeightedTail
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem

/-!
# The Mertens constant of an arithmetic progression

For a modulus `q` and a reduced residue `a` modulo `q`, the logarithmic progression sum
`L(x; q, a) = ∑_{n ≤ x, n ≡ a (q)} Λ(n) / n` (`Chebyshev.logPsiAP`) satisfies
`L(x; q, a) = log x / φ(q) + C(q, a) + o(1)`. This file defines the constant `C(q, a)` and proves
the exact identity for the remainder

`L(x; q, a) - log x / φ(q) - C(q, a) = E(x) / x - ∫_x^∞ E(t) / t² dt`,
`E(t) = ψ(t; q, a) - t / φ(q)`,

which converts an explicit bound for `E` into an explicit bound for `L`. Summing over the
reduced classes gives `∑_a C(q, a) = -γ - ∑_{p ∣ q} log p / (p - 1)`; in particular
`C(1, 0) = -γ` and `C(2, 1) = -γ - log 2`.

The existence of the limit uses the prime number theorem in a fixed progression with an error
`O(t / log² t)` (`Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow`), which makes `E`
absolutely integrable against `dt / t²`.

Partial summation gives Mertens' second theorem in the progression: the sum of `1 / p` over the
primes `p ≤ x` with `p ≡ a (q)` is `log log x / φ(q) + B + O(1 / log x)`.

## Main definitions

* `Chebyshev.mertensProgressionConstant q a`: the constant `C(q, a)`, the limit of
  `L(x; q, a) - log x / φ(q)`.

## Main results

* `Chebyshev.tendsto_logPsiAP_sub_log_div_totient`: for a unit `a`, the limit exists.
* `Chebyshev.mertensProgressionConstant_eq_inv_add_integral`:
  `C(q, a) = 1 / φ(q) + ∫_1^∞ E(t) / t² dt`.
* `Chebyshev.logPsiAP_sub_log_div_sub_mertensProgressionConstant_eq`: the exact remainder above.
* `Chebyshev.abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le`: if
  `|E(t)| ≤ ε(t) t / φ(q)` for `t > x`, then the remainder is at most
  `|E(x)| / x + φ(q)⁻¹ ∫_x^∞ ε(t) / t dt`.
* `Chebyshev.sum_mertensProgressionConstant`: the sum of `C(q, a)` over the reduced classes.
* `Chebyshev.exists_abs_sum_primesLE_filter_log_div_sub_le`: Mertens' first theorem for the primes
  of the class, `∑_{p ≤ x, p ≡ a (q)} log p / p = log x / φ(q) + O(1)`.
* `Chebyshev.exists_abs_sum_primesLE_filter_inv_sub_log_log_le`: Mertens' second theorem for the
  primes of the class.

## References

* O. Ramaré, *Sur un théorème de Mertens*, Manuscripta Math. 108 (2002), 495–513.
* O. Ramaré, *Explicit estimates for the summatory function of Λ(n)/n from the one of Λ(n)*,
  Acta Arith. 159 (2013), 113–122.
-/

public section

open ArithmeticFunction Filter Finset MeasureTheory Set
open scoped Topology

namespace Chebyshev

variable {q : ℕ} {a : ZMod q}

/-- The Mertens constant `C(q, a)` of the residue class `a` modulo `q`: the limit of
`∑_{n ≤ x, n ≡ a (q)} Λ(n) / n - log x / φ(q)` as `x → ∞`. The limit exists when `a` is a unit
(`Chebyshev.tendsto_logPsiAP_sub_log_div_totient`); for a non-unit class of a positive modulus
the expression tends to `-∞` and the value is junk. -/
noncomputable def mertensProgressionConstant (q : ℕ) (a : ZMod q) : ℝ :=
  limUnder atTop fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient

private theorem rpow_neg_one_sub_one (y : ℝ) : y ^ (-1 - 1 : ℝ) = (y ^ 2)⁻¹ := by
  rw [show (-1 - 1 : ℝ) = -2 by norm_num, Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]

/-- In a reduced class, the progression error `ψ(t; q, a) - t / φ(q)` is integrable against
`dt / t²` above one. -/
theorem integrableOn_psiAP_sub_div_totient_div_sq (ha : IsUnit a) :
    IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioi 1) := by
  obtain ⟨C, -, hC⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow q 2
  have hmeas : Measurable fun t : ℝ ↦ psiAP q a t - t / q.totient :=
    (psiAP_mono q a).measurable.sub (by fun_prop)
  have htail : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioi 3) := by
    have h := TauCeti.integrableOn_Ioi_inv_sq_smul_of_log_rpow (x := 3) (b := 1) (C := C)
      (by norm_num) one_pos hmeas.aestronglyMeasurable fun t ht ↦ by
        rw [Real.norm_eq_abs, rpow_neg_one_sub_one, ← div_eq_mul_inv]
        exact hC a ha t (mem_Ioi.mp ht).le
    simpa only [smul_eq_mul, inv_mul_eq_div] using h
  have hloc : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioc 1 3) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 3)).mp ?_
    simp only [div_eq_mul_inv (psiAP q a _ - _)]
    exact ((psiAP_mono q a).intervalIntegrable.sub
      (Continuous.intervalIntegrable (by fun_prop) 1 3)).mul_continuousOn
        ((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero _ (by
          rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht
          exact (zero_lt_one.trans_le ht.1).ne'))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 3)]
  exact hloc.union htail

private theorem integrableOn_psiAP_sub_inv_mul_div_sq (ha : IsUnit a) :
    IntegrableOn (fun t : ℝ ↦ (psiAP q a t - (q.totient : ℝ)⁻¹ * t) / t ^ 2) (Ioi 1) := by
  simpa only [inv_mul_eq_div] using integrableOn_psiAP_sub_div_totient_div_sq ha

private theorem tendsto_logPsiAP_sub_log_div_totient_inv_add_integral (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient) atTop
      (𝓝 ((q.totient : ℝ)⁻¹ +
        ∫ t in Ioi (1 : ℝ), (psiAP q a t - t / q.totient) / t ^ 2)) := by
  have h := tendsto_logPsiAP_sub_mul_log_sub (integrableOn_psiAP_sub_inv_mul_div_sq ha)
  simp only [inv_mul_eq_div] at h
  simpa using h.add ((tendsto_psiAP_div_atTop ha).sub_const (q.totient : ℝ)⁻¹)

/-- The Mertens constant of a reduced class is `1 / φ(q) + ∫_1^∞ (ψ(t; q, a) - t / φ(q)) / t² dt`.
-/
theorem mertensProgressionConstant_eq_inv_add_integral (ha : IsUnit a) :
    mertensProgressionConstant q a =
      (q.totient : ℝ)⁻¹ + ∫ t in Ioi (1 : ℝ), (psiAP q a t - t / q.totient) / t ^ 2 :=
  (tendsto_logPsiAP_sub_log_div_totient_inv_add_integral ha).limUnder_eq

/-- **Mertens' theorem in an arithmetic progression.** For a unit `a` modulo `q`,
`∑_{n ≤ x, n ≡ a (q)} Λ(n) / n - log x / φ(q)` tends to the constant `C(q, a)`. -/
theorem tendsto_logPsiAP_sub_log_div_totient (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient) atTop
      (𝓝 (mertensProgressionConstant q a)) := by
  rw [mertensProgressionConstant_eq_inv_add_integral ha]
  exact tendsto_logPsiAP_sub_log_div_totient_inv_add_integral ha

/-- The exact remainder in Mertens' theorem in an arithmetic progression: with
`E(t) = ψ(t; q, a) - t / φ(q)`, for a unit `a` and `x > 0`,
`logPsiAP q a x - log x / φ(q) - C(q, a) = E(x) / x - ∫_x^∞ E(t) / t² dt`. -/
theorem logPsiAP_sub_log_div_sub_mertensProgressionConstant_eq (ha : IsUnit a) {x : ℝ}
    (hx : 0 < x) :
    logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a =
      (psiAP q a x - x / q.totient) / x -
        ∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2 := by
  have h := logPsiAP_eq_mul_log_add_sub_integral hx (integrableOn_psiAP_sub_inv_mul_div_sq ha)
  simp only [inv_mul_eq_div] at h
  rw [mertensProgressionConstant_eq_inv_add_integral ha, h]
  ring

/-- Transfer of a bound for `ψ(t; q, a)` to the logarithmic progression sum. If
`|ψ(t; q, a) - t / φ(q)| ≤ ε(t) t / φ(q)` for every `t > x > 0`, and `ε(t) / t` is integrable
above `x`, then `logPsiAP q a x - log x / φ(q)` differs from `C(q, a)` by at most
`|ψ(x; q, a) - x / φ(q)| / x + φ(q)⁻¹ ∫_x^∞ ε(t) / t dt`. -/
theorem abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le (ha : IsUnit a) {x : ℝ}
    (hx : 0 < x) {ε : ℝ → ℝ} (hε : IntegrableOn (fun t ↦ ε t / t) (Ioi x))
    (hE : ∀ t ∈ Ioi x, |psiAP q a t - t / q.totient| ≤ ε t * t / q.totient) :
    |logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a| ≤
      |psiAP q a x - x / q.totient| / x + (q.totient : ℝ)⁻¹ * ∫ t in Ioi x, ε t / t := by
  rw [logPsiAP_sub_log_div_sub_mertensProgressionConstant_eq ha hx, ← integral_const_mul]
  refine (abs_sub _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hx]) ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hε.const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht₀ : 0 < t := hx.trans ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht₀ 2), div_le_iff₀ (pow_pos ht₀ 2)]
  refine (hE t ht).trans_eq ?_
  field_simp

/-- The transfer for an error decaying like `1 / log² t`: if
`|ψ(t; q, a) - t / φ(q)| ≤ η t / (φ(q) log² t)` for every `t > x > 1`, then
`logPsiAP q a x - log x / φ(q)` differs from `C(q, a)` by at most
`|ψ(x; q, a) - x / φ(q)| / x + η / (φ(q) log x)`. -/
theorem abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le_of_log_sq (ha : IsUnit a)
    {x η : ℝ} (hx : 1 < x)
    (hE : ∀ t ∈ Ioi x, |psiAP q a t - t / q.totient| ≤ η * t / (q.totient * Real.log t ^ 2)) :
    |logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a| ≤
      |psiAP q a x - x / q.totient| / x + η / (q.totient * Real.log x) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  rw [logPsiAP_sub_log_div_sub_mertensProgressionConstant_eq ha hx₀]
  refine (abs_sub _ _).trans (add_le_add (by rw [abs_div, abs_of_pos hx₀]) ?_)
  have h := TauCeti.norm_integral_Ioi_inv_sq_smul_le_of_log_rpow
    (f := fun t ↦ psiAP q a t - t / q.totient) (C := η / q.totient) hx one_pos fun t ht ↦ by
      rw [Real.norm_eq_abs, rpow_neg_one_sub_one]
      exact (hE t ht).trans_eq (by ring)
  simp only [smul_eq_mul, inv_mul_eq_div, Real.norm_eq_abs, div_one, Real.rpow_neg_one] at h
  exact h.trans_eq (by ring)

/-- The Mertens constants of the reduced classes modulo `q` add up to
`-γ - ∑_{p ∣ q} log p / (p - 1)`. The prime divisors of `q` account for the classes that are
not units, which together contribute a bounded amount to `∑_{n ≤ x} Λ(n) / n`. -/
theorem sum_mertensProgressionConstant [NeZero q] :
    ∑ a : ZMod q with IsUnit a, mertensProgressionConstant q a =
      -Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1) := by
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hunits := tendsto_finsetSum (s := ({a : ZMod q | IsUnit a} : Finset (ZMod q)))
    fun a ha ↦ tendsto_logPsiAP_sub_log_div_totient (mem_filter.mp ha).2
  refine tendsto_nhds_unique hunits
    ((tendsto_sum_vonMangoldt_div_sub_log.sub (tendsto_sum_logPsiAP_not_isUnit q)).congr
      fun x ↦ ?_)
  rw [sum_sub_distrib, sum_const, ZMod.card_filter_isUnit q, nsmul_eq_mul,
    mul_div_cancel₀ _ hφ, ← sum_logPsiAP (q := q), ← sum_filter_add_sum_filter_not univ IsUnit]
  ring

/-- At level one the Mertens constant is `-γ`. -/
@[simp]
theorem mertensProgressionConstant_one (a : ZMod 1) :
    mertensProgressionConstant 1 a = -Real.eulerMascheroniConstant := by
  have h := sum_mertensProgressionConstant (q := 1)
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨mem_univ _, isUnit_of_subsingleton _⟩)
    fun b _ hb ↦ (hb (Subsingleton.elim b a)).elim] at h
  simpa using h

/-- The odd integers have Mertens constant `-γ - log 2`. -/
theorem mertensProgressionConstant_two_one :
    mertensProgressionConstant 2 1 = -Real.eulerMascheroniConstant - Real.log 2 := by
  have h := sum_mertensProgressionConstant (q := 2)
  rw [sum_eq_single_of_mem 1 (by simp) fun b hb hb1 ↦ (hb1 (by simpa using hb)).elim] at h
  norm_num [Nat.prime_two.primeFactors] at h
  exact h

/-! ### Sums over the primes of the progression -/

/-- The prime part of `logPsiAP q a x` differs from it by at most `2 log 4`. -/
private theorem abs_sum_primesLE_filter_log_div_sub_logPsiAP_le (q : ℕ) (a : ZMod q) (x : ℝ) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, Real.log p / p - logPsiAP q a x| ≤
      2 * Real.log 4 := by
  have hsplit : logPsiAP q a x -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, Real.log p / p =
        ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, (if n.Prime then 0 else Λ n) / n := by
    rw [logPsiAP_def, Nat.primesLE_eq_filter_Ioc_zero, filter_comm,
      sum_filter Nat.Prime,
      ← sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n.Prime <;> simp [hn, vonMangoldt_apply_prime]
  have hnonneg (n : ℕ) : 0 ≤ (if n.Prime then 0 else Λ n) / n :=
    div_nonneg (by split_ifs <;> simp [vonMangoldt_nonneg]) n.cast_nonneg
  rw [abs_sub_comm, hsplit, abs_of_nonneg (sum_nonneg fun n _ ↦ hnonneg n)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ ↦ hnonneg n).trans ?_
  have h := sum_vonMangoldt_div_sub_sum_primesLE_log_div_le ⌊x⌋₊
  rwa [sum_Ioc_vonMangoldt_div_eq_sum_primesLE_add, add_sub_cancel_left] at h

/-- **Mertens' first theorem for the primes of an arithmetic progression.** For a unit `a` modulo
`q`, the sum `∑_{p ≤ x, p ≡ a (q)} log p / p` over primes differs from `log x / φ(q)` by a bounded
amount for `x ≥ 1`. -/
theorem exists_abs_sum_primesLE_filter_log_div_sub_le (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, Real.log p / p -
        Real.log x / q.totient| ≤ C := by
  -- Beyond some `X` the difference is close to its limit; below `X` both terms are monotone.
  have hlim := (tendsto_logPsiAP_sub_log_div_totient ha).abs.eventually_le_const
    (lt_add_one |mertensProgressionConstant q a|)
  obtain ⟨X, hX⟩ := eventually_atTop.1 hlim
  set K := max (|mertensProgressionConstant q a| + 1) (logPsiAP q a X + Real.log X / q.totient)
  refine ⟨2 * Real.log 4 + K, fun x hx ↦ ?_⟩
  have hK : |logPsiAP q a x - Real.log x / q.totient| ≤ K := by
    rcases le_or_gt X x with h | h
    · exact (hX x h).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h₁ := logPsiAP_nonneg q a x
      have h₂ : 0 ≤ Real.log x / q.totient :=
        div_nonneg (Real.log_nonneg hx) (Nat.cast_nonneg _)
      have h₃ := logPsiAP_mono q a h.le
      have h₄ : Real.log x / q.totient ≤ Real.log X / q.totient := by gcongr
      rw [abs_le]
      constructor <;> linarith
  exact (abs_sub_le _ (logPsiAP q a x) _).trans
    (add_le_add (abs_sum_primesLE_filter_log_div_sub_logPsiAP_le q a x) hK)

/-- **Mertens' second theorem in an arithmetic progression.** For a unit `a` modulo `q`, there are
constants `B` and `C` with `|∑_{p ≤ x, p ≡ a (q)} 1 / p - log log x / φ(q) - B| ≤ C / log x`, the
sum running over primes, for every `x ≥ 2`. -/
theorem exists_abs_sum_primesLE_filter_inv_sub_log_log_le (ha : IsUnit a) :
    ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, (p : ℝ)⁻¹ -
        Real.log (Real.log x) / q.totient - B| ≤ C / Real.log x := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- A prime congruent to a unit modulo `0` would be coprime to `0`, hence equal to `1`.
    refine ⟨0, 0, fun x _ ↦ ?_⟩
    rw [filter_eq_empty_iff.2 fun p hp h ↦ ?_]
    · simp
    · exact (Nat.prime_of_mem_primesLE hp).ne_one
        ((Nat.coprime_zero_right p).1 ((ZMod.isUnit_iff_coprime p 0).1 (h ▸ ha)))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_filter_log_div_sub_le ha
  -- Partial summation applies to the coefficients `φ(q) log p / p` on the primes of the class.
  let c (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then q.totient * (Real.log n / n) else 0
  have hsum (g : ℕ → ℝ) (y : ℝ) : ∑ n ∈ Finset.Icc 2 ⌊y⌋₊,
      (if n.Prime ∧ (n : ZMod q) = a then g n else 0) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊ with ((p : ℕ) : ZMod q) = a, g p := by
    rw [← sum_filter, Nat.primesLE_eq_filter_Icc_two, filter_filter]
  have hc (t : ℝ) (ht : 2 ≤ t) : |∑ n ∈ Finset.Icc 2 ⌊t⌋₊, c n - Real.log t| ≤ q.totient * C := by
    have hlog : Real.log t = q.totient * (Real.log t / q.totient) := by field_simp
    rw [hsum fun n ↦ q.totient * (Real.log n / n), ← mul_sum, hlog, ← mul_sub, abs_mul,
      abs_of_pos hφ]
    exact mul_le_mul_of_nonneg_left (hC t (one_le_two.trans ht)) hφ.le
  obtain ⟨B, hB⟩ := TauCeti.exists_abs_sum_Icc_div_log_sub_log_log_sub_le hc
  refine ⟨B / q.totient, 2 * C, fun x hx ↦ ?_⟩
  have hweight : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, c n / Real.log n =
      q.totient * ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, (p : ℝ)⁻¹ := by
    rw [mul_sum, ← hsum fun n ↦ q.totient * (n : ℝ)⁻¹]
    refine sum_congr rfl fun n hn ↦ ?_
    have hlog : Real.log n ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (Finset.mem_Icc.1 hn).1)).ne'
    simp only [c]
    split_ifs
    · field_simp
    · simp
  have h := hB x hx
  rw [hweight] at h
  set S := ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, (p : ℝ)⁻¹
  -- `h` is `φ(q)` times the bound to prove.
  have hscaled : |q.totient * (S - Real.log (Real.log x) / q.totient - B / q.totient)| ≤
      q.totient * (2 * C / Real.log x) := by
    calc |q.totient * (S - Real.log (Real.log x) / q.totient - B / q.totient)|
        = |q.totient * S - Real.log (Real.log x) - B| := by field_simp
      _ ≤ 2 * (q.totient * C) / Real.log x := h
      _ = q.totient * (2 * C / Real.log x) := by ring
  rw [abs_mul, abs_of_pos hφ] at hscaled
  exact le_of_mul_le_mul_left hscaled hφ

end Chebyshev
