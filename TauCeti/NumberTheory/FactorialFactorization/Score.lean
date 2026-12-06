/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.FactorialFactorization.Balance
public import TauCeti.NumberTheory.FactorialFactorization.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Waste-and-score reduction for bounded factorial factorizations

For an approximate factorization `A` of `n!` into positive factors at most `n`, the **waste**
`Nat.factorialFactorizationWaste n A` is `∑ a ∈ A, log (n / a) ≥ 0`, and the **total imbalance**
`Nat.factorialFactorizationImbalance n A` is `∑_{p ≤ n} |balance_p|`. When the total imbalance
vanishes, `A.prod = n!` and `waste = A.card * log n - log (n!)`.

Given a cutoff `L : ℕ`, the **score** `Nat.factorialFactorizationScore n L A` adds to the waste an
imbalance indicator `log n` (when `imbalance ≠ 0`) and a prime penalty
`Nat.factorialFactorizationPrimePenalty n L p (balance_p)` for each prime `p ≤ n`:
- `balance_p * log p` for surplus primes (`balance_p ≥ 0`),
- `|balance_p| * log L` for small deficit primes (`balance_p < 0`, `p ≤ L`),
- `|balance_p| * log (n / p)` for large deficit primes (`balance_p < 0`, `p > L`).

Whenever the total imbalance is nonzero, one elementary move strictly reduces the imbalance without
increasing the score (`Nat.exists_factorialFactorizationScore_reduction`): divide out a surplus
prime from a factor containing it, insert a large deficit prime as a new factor, or group small
deficit primes into a single factor in `[n / L + 1, n]`. Strong induction on the imbalance then
yields an exact factorization of `n!` with `factorialFactorCount n n * log n ≤ log (n!) + score`
(`Nat.factorialFactorCount_mul_log_le_add_score`).

## References

* A. Kontorovich, T. Tao and contributors, *Prime Number Theorem And …*, blueprint, §8.1,
  Theorems 8.1.1–8.1.2 (waste-and-score framework).
* T. F. Bloom, *Erdős problem #392*, <https://www.erdosproblems.com/392>.
* T. Tao and contributors, *IEANTN: Integrated Explicit Analytic Number Theory Network*, the
  Erdős 392 blueprint, <https://github.com/teorth/IEANTN>.
* B. Alexeev et al., *Decomposing a factorial into large factors*, arXiv:2503.20170v4, §1.
-/

public section

open Multiset Finset

namespace Nat

/-! ### Waste -/

/-- The waste `∑ a ∈ A, log (n / a)` of an approximate factorization `A` of `n!`. -/
noncomputable def factorialFactorizationWaste (n : ℕ) (A : Multiset ℕ) : ℝ :=
  (A.map fun a : ℕ ↦ Real.log ((n : ℝ) / (a : ℝ))).sum

/-- Defining formula for `Nat.factorialFactorizationWaste`. -/
theorem factorialFactorizationWaste_def (n : ℕ) (A : Multiset ℕ) :
    factorialFactorizationWaste n A =
      (A.map fun a : ℕ ↦ Real.log ((n : ℝ) / (a : ℝ))).sum := (rfl)

@[simp]
theorem factorialFactorizationWaste_zero (n : ℕ) :
    factorialFactorizationWaste n 0 = 0 := by
  simp [factorialFactorizationWaste_def]

@[simp]
theorem factorialFactorizationWaste_singleton (n a : ℕ) :
    factorialFactorizationWaste n {a} = Real.log ((n : ℝ) / (a : ℝ)) := by
  simp [factorialFactorizationWaste_def]

@[simp]
theorem factorialFactorizationWaste_cons (n a : ℕ) (A : Multiset ℕ) :
    factorialFactorizationWaste n (a ::ₘ A) =
      Real.log ((n : ℝ) / (a : ℝ)) + factorialFactorizationWaste n A := by
  simp [factorialFactorizationWaste_def]

@[simp]
theorem factorialFactorizationWaste_add (n : ℕ) (A B : Multiset ℕ) :
    factorialFactorizationWaste n (A + B) =
      factorialFactorizationWaste n A + factorialFactorizationWaste n B := by
  simp [factorialFactorizationWaste_def]

@[simp]
theorem factorialFactorizationWaste_nsmul (n k : ℕ) (A : Multiset ℕ) :
    factorialFactorizationWaste n (k • A) = k * factorialFactorizationWaste n A := by
  rw [factorialFactorizationWaste_def, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul,
    factorialFactorizationWaste_def]

/-- Every factor `a ≤ n` contributes nonnegative waste `log (n / a) ≥ 0`
(at `a = 0`, `log 0 = 0`). -/
theorem factorialFactorizationWaste_nonneg {n : ℕ} {A : Multiset ℕ} (hA : ∀ a ∈ A, a ≤ n) :
    0 ≤ factorialFactorizationWaste n A := by
  refine Multiset.sum_nonneg fun x hx ↦ ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha_pos : (0 : ℝ) < a := by positivity
    exact Real.log_nonneg ((one_le_div ha_pos).2 (by exact_mod_cast hA a ha))

/-- For `n ≠ 0` and a nonzero product `A.prod ≠ 0`, `waste = A.card * log n - log A.prod`. -/
theorem factorialFactorizationWaste_eq_card_mul_log_sub_log_prod {n : ℕ} (hn : n ≠ 0)
    {A : Multiset ℕ} (hA : A.prod ≠ 0) :
    factorialFactorizationWaste n A = A.card * Real.log n - Real.log A.prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have ha : a ≠ 0 := fun h ↦ hA (by simp [h])
    have hA' : A.prod ≠ 0 := fun h ↦ hA (by simp [h])
    rw [factorialFactorizationWaste_cons, ih hA', Multiset.card_cons, Nat.cast_succ,
      Multiset.prod_cons, Nat.cast_mul, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring

/-- When `A` is an exact factorization of `n!`, `waste = A.card * log n - log (n!)`. -/
theorem factorialFactorizationWaste_eq_of_prod_eq_factorial {n : ℕ} {A : Multiset ℕ}
    (hprod : A.prod = n !) :
    factorialFactorizationWaste n A = A.card * Real.log n - Real.log (n !) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [factorial_zero, Nat.cast_zero, Real.log_zero, mul_zero, Nat.cast_one, Real.log_one,
      sub_zero]
    rw [factorialFactorizationWaste_def, Multiset.sum_eq_zero]
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    simp
  · rw [factorialFactorizationWaste_eq_card_mul_log_sub_log_prod hn (hprod ▸ factorial_ne_zero n),
      hprod]

/-! ### Total imbalance -/

/-- The total prime-exponent imbalance `∑_{p ≤ n} |balance_p|` of `A` relative to `n!`. -/
def factorialFactorizationImbalance (n : ℕ) (A : Multiset ℕ) : ℕ :=
  ∑ p ∈ Nat.primesLE n, (factorialFactorizationBalance n A p).natAbs

/-- Defining formula for `Nat.factorialFactorizationImbalance`. -/
theorem factorialFactorizationImbalance_def (n : ℕ) (A : Multiset ℕ) :
    factorialFactorizationImbalance n A =
      ∑ p ∈ Nat.primesLE n, (factorialFactorizationBalance n A p).natAbs := (rfl)

/-- The total imbalance vanishes if and only if the balance vanishes at every prime `p ≤ n`. -/
theorem factorialFactorizationImbalance_eq_zero_iff (n : ℕ) (A : Multiset ℕ) :
    factorialFactorizationImbalance n A = 0 ↔
      ∀ p, p.Prime → p ≤ n → factorialFactorizationBalance n A p = 0 := by
  rw [factorialFactorizationImbalance_def, Finset.sum_eq_zero_iff]
  simp only [Nat.mem_primesLE, Int.natAbs_eq_zero, and_imp]
  exact ⟨fun h p hp hpn ↦ h p hpn hp, fun h p hpn hp ↦ h p hp hpn⟩

/-- For factors at most `n` with nonzero product, `A.prod = n!` iff total imbalance is `0`. -/
theorem prod_eq_factorial_iff_factorialFactorizationImbalance_eq_zero {n : ℕ} {A : Multiset ℕ}
    (hprod : A.prod ≠ 0) (hbound : ∀ a ∈ A, a ≤ n) :
    A.prod = n ! ↔ factorialFactorizationImbalance n A = 0 :=
  (prod_eq_factorial_iff_factorialFactorizationBalance_eq_zero hprod hbound).trans
    (factorialFactorizationImbalance_eq_zero_iff n A).symm

/-! ### Prime penalty and score -/

/-- The penalty contributed by a prime `p` with signed balance `b` at cutoff `L` for `n!`. -/
noncomputable def factorialFactorizationPrimePenalty (n L p : ℕ) (b : ℤ) : ℝ :=
  if 0 ≤ b then (b : ℝ) * Real.log p
  else (-b : ℝ) * if p ≤ L then Real.log L else Real.log ((n : ℝ) / p)

/-- Defining formula for `Nat.factorialFactorizationPrimePenalty`. -/
theorem factorialFactorizationPrimePenalty_def (n L p : ℕ) (b : ℤ) :
    factorialFactorizationPrimePenalty n L p b =
      if 0 ≤ b then (b : ℝ) * Real.log p
      else (-b : ℝ) * if p ≤ L then Real.log L else Real.log ((n : ℝ) / p) := (rfl)

@[simp]
theorem factorialFactorizationPrimePenalty_zero (n L p : ℕ) :
    factorialFactorizationPrimePenalty n L p 0 = 0 := by
  simp [factorialFactorizationPrimePenalty_def]

/-- Prime penalty for nonnegative balance. -/
theorem factorialFactorizationPrimePenalty_of_nonneg {n L p : ℕ} {b : ℤ} (hb : 0 ≤ b) :
    factorialFactorizationPrimePenalty n L p b = (b : ℝ) * Real.log p := by
  simp [factorialFactorizationPrimePenalty_def, hb]

/-- Prime penalty for negative balance when `p ≤ L`. -/
theorem factorialFactorizationPrimePenalty_of_neg_of_le {n L p : ℕ} {b : ℤ} (hb : b < 0)
    (hpL : p ≤ L) :
    factorialFactorizationPrimePenalty n L p b = (-b : ℝ) * Real.log L := by
  simp [factorialFactorizationPrimePenalty_def, hb.not_ge, hpL]

/-- Prime penalty for negative balance when `L < p`. -/
theorem factorialFactorizationPrimePenalty_of_neg_of_gt {n L p : ℕ} {b : ℤ} (hb : b < 0)
    (hpL : L < p) :
    factorialFactorizationPrimePenalty n L p b = (-b : ℝ) * Real.log ((n : ℝ) / p) := by
  simp [factorialFactorizationPrimePenalty_def, hb.not_ge, hpL.not_ge]

/-- The prime penalty is nonnegative whenever `p ≤ n`. -/
theorem factorialFactorizationPrimePenalty_nonneg {n L p : ℕ} (hpn : p ≤ n) (b : ℤ) :
    0 ≤ factorialFactorizationPrimePenalty n L p b := by
  rw [factorialFactorizationPrimePenalty_def]
  split_ifs with hb hpL
  · exact mul_nonneg (by exact_mod_cast hb) (Real.log_natCast_nonneg p)
  · exact mul_nonneg (by exact_mod_cast Int.neg_nonneg.2 (not_le.1 hb).le)
      (Real.log_natCast_nonneg L)
  · refine mul_nonneg (by exact_mod_cast Int.neg_nonneg.2 (not_le.1 hb).le) ?_
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · simp
    · exact Real.log_nonneg ((one_le_div (by exact_mod_cast hp1)).2 (by exact_mod_cast hpn))

/-- The score `waste + (if imbalance ≠ 0 then log n else 0) + ∑_{p ≤ n} penalty_p` at cutoff `L`. -/
noncomputable def factorialFactorizationScore (n L : ℕ) (A : Multiset ℕ) : ℝ :=
  factorialFactorizationWaste n A +
    (if factorialFactorizationImbalance n A ≠ 0 then Real.log n else 0) +
    ∑ p ∈ Nat.primesLE n,
      factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p)

/-- Defining formula for `Nat.factorialFactorizationScore`. -/
theorem factorialFactorizationScore_def (n L : ℕ) (A : Multiset ℕ) :
    factorialFactorizationScore n L A =
      factorialFactorizationWaste n A +
        (if factorialFactorizationImbalance n A ≠ 0 then Real.log n else 0) +
        ∑ p ∈ Nat.primesLE n,
          factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p) := (rfl)

/-- When the total imbalance is `0`, the score equals the waste. -/
theorem factorialFactorizationScore_of_imbalance_eq_zero {n L : ℕ} {A : Multiset ℕ}
    (himb : factorialFactorizationImbalance n A = 0) :
    factorialFactorizationScore n L A = factorialFactorizationWaste n A := by
  have hbal := (factorialFactorizationImbalance_eq_zero_iff n A).1 himb
  simp only [factorialFactorizationScore_def, himb, ne_eq, not_true_eq_false, ↓reduceIte,
    add_zero]
  refine add_eq_left.2 (Finset.sum_eq_zero fun p hp ↦ ?_)
  rw [hbal p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp),
    factorialFactorizationPrimePenalty_zero]

/-! ### Reduction step -/

private lemma ite_imbalance_ne_zero_le {n : ℕ} {A A' : Multiset ℕ}
    (h : factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A) :
    (if factorialFactorizationImbalance n A' ≠ 0 then Real.log n else 0) ≤
      if factorialFactorizationImbalance n A ≠ 0 then Real.log n else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Real.log_natCast_nonneg n
  · exact le_rfl

private lemma imbalance_lt_of_single_prime_change {n p : ℕ} {A A' : Multiset ℕ}
    (hp : p ∈ Nat.primesLE n)
    (hbal_ne : ∀ q ≠ p, factorialFactorizationBalance n A' q = factorialFactorizationBalance n A q)
    (hbal_p : (factorialFactorizationBalance n A' p).natAbs <
        (factorialFactorizationBalance n A p).natAbs) :
    factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A := by
  rw [factorialFactorizationImbalance_def, factorialFactorizationImbalance_def,
    ← Finset.sum_erase_add _ _ hp, ← Finset.sum_erase_add _ _ hp]
  have hsum_eq : ∑ q ∈ (Nat.primesLE n).erase p, (factorialFactorizationBalance n A' q).natAbs =
      ∑ q ∈ (Nat.primesLE n).erase p, (factorialFactorizationBalance n A q).natAbs :=
    Finset.sum_congr rfl fun q hq ↦ by rw [hbal_ne q (Finset.ne_of_mem_erase hq)]
  omega

private lemma score_le_of_single_prime_change {n L p : ℕ} {A A' : Multiset ℕ}
    (hp : p ∈ Nat.primesLE n)
    (himb : factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A)
    (hbal_ne : ∀ q ≠ p, factorialFactorizationBalance n A' q = factorialFactorizationBalance n A q)
    (hwaste_pen : factorialFactorizationWaste n A' +
        factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A' p) ≤
      factorialFactorizationWaste n A +
        factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p)) :
    factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  rw [factorialFactorizationScore_def, factorialFactorizationScore_def,
    ← Finset.sum_erase_add _ _ hp, ← Finset.sum_erase_add _ _ hp]
  have hpen_eq : ∑ q ∈ (Nat.primesLE n).erase p,
        factorialFactorizationPrimePenalty n L q (factorialFactorizationBalance n A' q) =
      ∑ q ∈ (Nat.primesLE n).erase p,
        factorialFactorizationPrimePenalty n L q (factorialFactorizationBalance n A q) :=
    Finset.sum_congr rfl fun q hq ↦ by rw [hbal_ne q (Finset.ne_of_mem_erase hq)]
  have hlogn := ite_imbalance_ne_zero_le himb
  linarith

private lemma exists_reduction_of_balance_pos {n L p : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hp : p ∈ Nat.primesLE n)
    (hb : 0 < factorialFactorizationBalance n A p) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  have hp_prime := Nat.prime_of_mem_primesLE hp
  have hA0 : A.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by have := (hA 0 h).1; omega
  have hpdvd : p ∣ A.prod := (hp_prime.dvd_iff_one_le_factorization hA0).2
    (by rw [factorialFactorizationBalance_eq_sub] at hb; omega)
  obtain ⟨a, haA, hpa⟩ := hp_prime.prime.exists_mem_multiset_dvd hpdvd
  obtain ⟨A₀, hA_eq⟩ := Multiset.exists_cons_of_mem haA
  have hA₀ : ∀ b ∈ A₀, 1 ≤ b ∧ b ≤ n := fun b hb₀ ↦
    hA b (hA_eq ▸ Multiset.mem_cons_of_mem hb₀)
  have hA₀0 : A₀.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by have := (hA₀ 0 h).1; omega
  have hap_pos : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (hA a haA).1 hpa) hp_prime.pos
  let A' : Multiset ℕ := (a / p) ::ₘ A₀
  have hA' : ∀ b ∈ A', 1 ≤ b ∧ b ≤ n := fun b hb' ↦ by
    rcases Multiset.mem_cons.1 hb' with rfl | hb₀
    · exact ⟨hap_pos, (Nat.div_le_self _ _).trans (hA a haA).2⟩
    · exact hA₀ b hb₀
  have hfac (q : ℕ) : a.factorization q = (a / p).factorization q + (if p = q then 1 else 0) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hpa]
    rw [factorization_mul hp_prime.ne_zero (by omega), Finsupp.add_apply, hp_prime.factorization,
      Finsupp.single_apply, add_comm]
  have hbal_p : factorialFactorizationBalance n A' p = factorialFactorizationBalance n A p - 1 := by
    rw [hA_eq, factorialFactorizationBalance_cons n p (by omega) hA₀0,
      factorialFactorizationBalance_cons n p (by have := (hA a haA).1; omega) hA₀0, hfac p]
    simp only [↓reduceIte]; omega
  have hbal_ne (q : ℕ) (hqp : q ≠ p) :
      factorialFactorizationBalance n A' q = factorialFactorizationBalance n A q := by
    rw [hA_eq, factorialFactorizationBalance_cons n q (by omega) hA₀0,
      factorialFactorizationBalance_cons n q (by have := (hA a haA).1; omega) hA₀0, hfac q]
    simp [hqp.symm]
  have himb_lt := imbalance_lt_of_single_prime_change hp hbal_ne (by rw [hbal_p]; omega)
  have hwaste : factorialFactorizationWaste n A' =
      factorialFactorizationWaste n A + Real.log p := by
    simp only [A', hA_eq, factorialFactorizationWaste_cons]
    have haR : (a : ℝ) = p * (a / p : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hpa).symm
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
    have hap0 : (0 : ℝ) < (a / p : ℕ) := by exact_mod_cast hap_pos
    have hn0 : (0 : ℝ) < n := by exact_mod_cast ((hA a haA).1.trans (hA a haA).2)
    rw [haR, Real.log_div hn0.ne' (mul_ne_zero hp0.ne' hap0.ne'),
      Real.log_div hn0.ne' hap0.ne', Real.log_mul hp0.ne' hap0.ne']; ring
  have hpen_p : factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A' p) =
      factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p) -
        Real.log p := by
    rw [factorialFactorizationPrimePenalty_of_nonneg hb.le, hbal_p,
      factorialFactorizationPrimePenalty_of_nonneg (by omega), Int.cast_sub, Int.cast_one]; ring
  exact ⟨A', hA', himb_lt, score_le_of_single_prime_change hp himb_lt hbal_ne (by linarith)⟩

private lemma exists_reduction_of_balance_neg_of_gt {n L p : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (hp : p ∈ Nat.primesLE n)
    (hb : factorialFactorizationBalance n A p < 0) (hpL : L < p) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  have hp_prime := Nat.prime_of_mem_primesLE hp
  have hA0 : A.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by have := (hA 0 h).1; omega
  let A' : Multiset ℕ := p ::ₘ A
  have hA' : ∀ a ∈ A', 1 ≤ a ∧ a ≤ n := fun a ha ↦ by
    rcases Multiset.mem_cons.1 ha with rfl | haA
    · exact ⟨hp_prime.one_le, Nat.le_of_mem_primesLE hp⟩
    · exact hA a haA
  have hbal_p : factorialFactorizationBalance n A' p = factorialFactorizationBalance n A p + 1 := by
    rw [factorialFactorizationBalance_cons n p hp_prime.ne_zero hA0, hp_prime.factorization,
      Finsupp.single_eq_same, Int.natCast_one]
  have hbal_ne (q : ℕ) (hqp : q ≠ p) :
      factorialFactorizationBalance n A' q = factorialFactorizationBalance n A q := by
    rw [factorialFactorizationBalance_cons n q hp_prime.ne_zero hA0, hp_prime.factorization,
      Finsupp.single_apply]
    simp [hqp.symm]
  have himb_lt := imbalance_lt_of_single_prime_change hp hbal_ne (by rw [hbal_p]; omega)
  have hwaste : factorialFactorizationWaste n A' =
      factorialFactorizationWaste n A + Real.log ((n : ℝ) / p) := by
    rw [factorialFactorizationWaste_cons, add_comm]
  have hpen_p : factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A' p) =
      factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p) -
        Real.log ((n : ℝ) / p) := by
    rw [factorialFactorizationPrimePenalty_of_neg_of_gt hb hpL, hbal_p]
    rcases lt_or_eq_of_le (by omega : factorialFactorizationBalance n A p + 1 ≤ 0) with hlt | heq
    · rw [factorialFactorizationPrimePenalty_of_neg_of_gt hlt hpL]
      push_cast; ring
    · rw [heq, factorialFactorizationPrimePenalty_zero,
        show factorialFactorizationBalance n A p = -1 by omega]
      simp
  exact ⟨A', hA', himb_lt, score_le_of_single_prime_change hp himb_lt hbal_ne (by linarith)⟩

private lemma deficitMultiset_count {n : ℕ} {A : Multiset ℕ} {p : ℕ} (hp : p ∈ Nat.primesLE n) :
    ((Nat.primesLE n).val.bind fun q ↦
        Multiset.replicate (factorialFactorizationBalance n A q).natAbs q).count p =
      (factorialFactorizationBalance n A p).natAbs := by
  classical
  rw [Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Multiset.count_replicate, hqp]
  · intro h
    exact (h hp).elim

private lemma deficitMultiset_mem_primes {n : ℕ} {A : Multiset ℕ} {q : ℕ}
    (hq : q ∈ (Nat.primesLE n).val.bind fun p ↦
      Multiset.replicate (factorialFactorizationBalance n A p).natAbs p) :
    q ∈ Nat.primesLE n ∧ factorialFactorizationBalance n A q ≠ 0 := by
  rw [Multiset.mem_bind] at hq
  obtain ⟨p, hp, hqp⟩ := hq
  rw [Multiset.mem_replicate] at hqp
  rcases hqp with ⟨h0, rfl⟩
  exact ⟨hp, by omega⟩

private lemma deficit_submultiset_prod_factorization {D S : Multiset ℕ}
    (hD_primes : ∀ q ∈ D, q.Prime) (hS_le : S ≤ D) {p : ℕ} (hp : p.Prime) :
    S.prod.factorization p = S.count p := by
  rw [Finset.prod_multiset_count, factorization_prod_apply fun q hq ↦
    pow_ne_zero _ (hD_primes q (Multiset.mem_of_le hS_le (Multiset.mem_toFinset.1 hq))).ne_zero,
    Finset.sum_eq_single p]
  · simp [hp.factorization]
  · intro q hq hqp
    simp [(hD_primes q (Multiset.mem_of_le hS_le (Multiset.mem_toFinset.1 hq))).factorization,
      hqp.symm]
  · intro h
    simp [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h)]

private lemma exists_reduction_of_deficitMultiset_prod_le {n L : ℕ} {A D : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (himb : factorialFactorizationImbalance n A ≠ 0)
    (hD_primes : ∀ q ∈ D, q.Prime) (hD_prod : D.prod ≤ n)
    (hD_count : ∀ p ∈ Nat.primesLE n, (D.count p : ℤ) = -factorialFactorizationBalance n A p) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  have hA0 : A.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by have := (hA 0 h).1; omega
  have hD0 : D.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ (hD_primes 0 h).ne_zero rfl
  let A' : Multiset ℕ := D.prod ::ₘ A
  have hA' : ∀ a ∈ A', 1 ≤ a ∧ a ≤ n := by
    rintro a ha
    rcases Multiset.mem_cons.1 ha with rfl | haA
    · exact ⟨Nat.pos_of_ne_zero hD0, hD_prod⟩
    · exact hA a haA
  have hbal' (p : ℕ) (hp : p ∈ Nat.primesLE n) : factorialFactorizationBalance n A' p = 0 := by
    rw [factorialFactorizationBalance_cons n p hD0 hA0,
      deficit_submultiset_prod_factorization hD_primes le_rfl (Nat.prime_of_mem_primesLE hp),
      hD_count p hp]; ring
  have himb' : factorialFactorizationImbalance n A' = 0 :=
    (factorialFactorizationImbalance_eq_zero_iff n A').2 fun p hp hpn ↦
      hbal' p (Nat.mem_primesLE.2 ⟨hpn, hp⟩)
  have hwaste : factorialFactorizationWaste n A' =
      factorialFactorizationWaste n A + Real.log ((n : ℝ) / D.prod) := by
    rw [factorialFactorizationWaste_cons, add_comm]
  have hD_pos : (0 : ℝ) < D.prod := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hD_ge : (1 : ℝ) ≤ D.prod := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hD0).trans_le hD_prod
  have hlog_le : Real.log ((n : ℝ) / D.prod) ≤ Real.log n :=
    Real.log_le_log (_root_.div_pos hn_pos hD_pos) (_root_.div_le_self hn_pos.le hD_ge)
  have hpen_nonneg : 0 ≤ ∑ p ∈ Nat.primesLE n,
      factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p) :=
    Finset.sum_nonneg fun p hp ↦
      factorialFactorizationPrimePenalty_nonneg (Nat.le_of_mem_primesLE hp) _
  refine ⟨A', hA', by omega, ?_⟩
  rw [factorialFactorizationScore_of_imbalance_eq_zero himb', factorialFactorizationScore_def,
    hwaste]
  split_ifs
  linarith

private lemma sum_primePenalty_add_submultiset_le {n L : ℕ} {A A' S : Multiset ℕ}
    (hS_count_le : ∀ p ∈ Nat.primesLE n,
      (S.count p : ℤ) ≤ -factorialFactorizationBalance n A p)
    (hbal' : ∀ p ∈ Nat.primesLE n,
      factorialFactorizationBalance n A' p = factorialFactorizationBalance n A p + S.count p)
    (hdef : ∀ p ∈ Nat.primesLE n, factorialFactorizationBalance n A p < 0 → p ≤ L) :
    ∑ p ∈ Nat.primesLE n,
        factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A' p) ≤
      (∑ p ∈ Nat.primesLE n,
        factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p)) -
          (∑ p ∈ Nat.primesLE n, (S.count p : ℝ)) * Real.log L := by
  have hpen_diff (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A' p) ≤
        factorialFactorizationPrimePenalty n L p (factorialFactorizationBalance n A p) -
          (S.count p : ℝ) * Real.log L := by
    rcases eq_or_ne (S.count p) 0 with h0 | _
    · simp [hbal' p hp, h0]
    have hbal_neg : factorialFactorizationBalance n A p < 0 := by
      have := hS_count_le p hp
      omega
    have hpL : p ≤ L := hdef p hp hbal_neg
    rw [factorialFactorizationPrimePenalty_of_neg_of_le hbal_neg hpL]
    rcases lt_or_eq_of_le (by have := hS_count_le p hp; rw [hbal' p hp]; omega :
        factorialFactorizationBalance n A' p ≤ 0) with hlt' | heq'
    · rw [factorialFactorizationPrimePenalty_of_neg_of_le hlt' hpL, hbal' p hp]
      push_cast
      linarith
    · rw [heq', factorialFactorizationPrimePenalty_zero]
      have hbal_eq : -factorialFactorizationBalance n A p = (S.count p : ℤ) := by
        rw [hbal' p hp] at heq'
        omega
      rw [← Int.cast_neg, hbal_eq]
      simp
  exact (Finset.sum_le_sum hpen_diff).trans_eq (by rw [Finset.sum_sub_distrib, ← Finset.sum_mul])

private lemma imbalance_eq_add_sum_count {n : ℕ} {A A' S : Multiset ℕ}
    (hS : ∀ p ∈ Nat.primesLE n, (S.count p : ℤ) ≤ -factorialFactorizationBalance n A p)
    (hbal : ∀ p ∈ Nat.primesLE n,
      factorialFactorizationBalance n A' p = factorialFactorizationBalance n A p + S.count p) :
    factorialFactorizationImbalance n A =
      factorialFactorizationImbalance n A' + ∑ p ∈ Nat.primesLE n, S.count p := by
  rw [factorialFactorizationImbalance_def, factorialFactorizationImbalance_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := hS p hp; rw [hbal p hp]; omega

private lemma exists_reduction_of_submultiset_prod_le {n L : ℕ} {A D S : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n)
    (hD_mem : ∀ q ∈ D, q ∈ Nat.primesLE n ∧ factorialFactorizationBalance n A q ≠ 0)
    (hD_le : ∀ p ∈ Nat.primesLE n, (D.count p : ℤ) = -factorialFactorizationBalance n A p)
    (hdef : ∀ p ∈ Nat.primesLE n, factorialFactorizationBalance n A p < 0 → p ≤ L)
    (hS_le : S ≤ D) (hS_ne : S ≠ 0) (hS_prod : S.prod ≤ n) (hn_lt : (n : ℝ) < L * S.prod) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  have hA0 : A.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ by have := (hA 0 h).1; omega
  have hS0 : S.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦
    (Nat.prime_of_mem_primesLE (hD_mem 0 (Multiset.mem_of_le hS_le h)).1).ne_zero rfl
  let A' : Multiset ℕ := S.prod ::ₘ A
  have hA' : ∀ a ∈ A', 1 ≤ a ∧ a ≤ n := fun a ha ↦ by
    rcases Multiset.mem_cons.1 ha with rfl | haA
    · exact ⟨Nat.pos_of_ne_zero hS0, hS_prod⟩
    · exact hA a haA
  have hS_count_le (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      (S.count p : ℤ) ≤ -factorialFactorizationBalance n A p :=
    (by exact_mod_cast Multiset.count_le_of_le p hS_le : (S.count p : ℤ) ≤ D.count p).trans_eq
      (hD_le p hp)
  have hbal' (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      factorialFactorizationBalance n A' p = factorialFactorizationBalance n A p + S.count p := by
    rw [factorialFactorizationBalance_cons n p hS0 hA0,
      deficit_submultiset_prod_factorization (fun q hq ↦
        Nat.prime_of_mem_primesLE (hD_mem q hq).1) hS_le (Nat.prime_of_mem_primesLE hp)]
  have himb_diff := imbalance_eq_add_sum_count hS_count_le hbal'
  obtain ⟨q₀, hq₀⟩ := Multiset.exists_mem_of_ne_zero hS_ne
  have hq₀_mem := hD_mem q₀ (Multiset.mem_of_le hS_le hq₀)
  have hsum_pos : 0 < ∑ p ∈ Nat.primesLE n, S.count p :=
    Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨q₀, hq₀_mem.1, Multiset.count_pos.2 hq₀⟩
  have hpen_sum := sum_primePenalty_add_submultiset_le (L := L) hS_count_le hbal' hdef
  have hL1 : 1 ≤ (L : ℝ) := by
    have hq1 : 1 ≤ q₀ := (Nat.prime_of_mem_primesLE hq₀_mem.1).one_le
    have hqL : q₀ ≤ L := hdef q₀ hq₀_mem.1 (by have := hS_count_le q₀ hq₀_mem.1; omega)
    exact_mod_cast hq1.trans hqL
  have hS_pos : (0 : ℝ) < S.prod := by exact_mod_cast Nat.pos_of_ne_zero hS0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hS0).trans_le hS_prod
  have hdrop_le : Real.log ((n : ℝ) / S.prod) ≤
      (∑ p ∈ Nat.primesLE n, (S.count p : ℝ)) * Real.log L :=
    ((Real.log_lt_log_iff (_root_.div_pos hn_pos hS_pos) (by linarith)).2
      ((div_lt_iff₀ hS_pos).2 hn_lt)).le.trans
      (le_mul_of_one_le_left (Real.log_nonneg hL1) (by exact_mod_cast hsum_pos))
  have hlogn := ite_imbalance_ne_zero_le (by omega :
    factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A)
  refine ⟨A', hA', by omega, ?_⟩
  rw [factorialFactorizationScore_def, factorialFactorizationScore_def,
    factorialFactorizationWaste_cons, add_comm (Real.log ((n : ℝ) / S.prod))]
  linarith

private lemma exists_maximal_submultiset_prod_le {n L : ℕ} {D : Multiset ℕ} (hn1 : 1 ≤ n)
    (hD_prod : n < D.prod) (hD_mem : ∀ q ∈ D, q ≤ n ∧ q ≤ L) :
    ∃ S : Multiset ℕ, S ≤ D ∧ S ≠ 0 ∧ S.prod ≤ n ∧ (n : ℝ) < L * S.prod := by
  classical
  let C : Finset (Multiset ℕ) := D.powerset.toFinset.filter fun S ↦ S.prod ≤ n
  have hC0 : (0 : Multiset ℕ) ∈ C := by simp [C, Multiset.mem_powerset, hn1]
  obtain ⟨S, hSC, hSmax⟩ := Finset.exists_max_image C Multiset.card ⟨0, hC0⟩
  have hS_le : S ≤ D :=
    Multiset.mem_powerset.1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hSC).1)
  have hS_prod : S.prod ≤ n := (Finset.mem_filter.1 hSC).2
  have hS_ne_D : S ≠ D := by rintro rfl; exact hD_prod.not_ge hS_prod
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero (mt tsub_eq_zero_iff_le.1
    fun h ↦ hS_ne_D (le_antisymm hS_le h))
  have hqD : q ∈ D := Multiset.mem_of_le (Multiset.sub_le_self _ _) hq
  have hqS_le : q ::ₘ S ≤ D := by
    obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 hS_le
    have hqT : q ∈ T := by have h2 : q ∈ D - S := hq; rwa [hT, add_tsub_cancel_left] at h2
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hqT
    exact Multiset.le_iff_exists_add.2 ⟨T', by rw [hT, Multiset.cons_add, Multiset.add_cons]⟩
  have hqS_prod : n < (q ::ₘ S).prod := by
    by_contra! hle'
    have := hSmax (q ::ₘ S) (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2
      (Multiset.mem_powerset.2 hqS_le), hle'⟩)
    simp at this
  have hS_ne : S ≠ 0 := by
    rintro rfl
    rw [Multiset.prod_cons, Multiset.prod_zero, mul_one] at hqS_prod
    exact absurd hqS_prod (hD_mem q hqD).1.not_gt
  have hn_lt : (n : ℝ) < L * S.prod :=
    (by exact_mod_cast (by simpa [Multiset.prod_cons] using hqS_prod) :
        (n : ℝ) < (q : ℝ) * S.prod).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (hD_mem q hqD).2) (Nat.cast_nonneg _))
  exact ⟨S, hS_le, hS_ne, hS_prod, hn_lt⟩

private lemma exists_reduction_of_all_deficit_le {n L : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (himb : factorialFactorizationImbalance n A ≠ 0)
    (hle : ∀ p ∈ Nat.primesLE n, factorialFactorizationBalance n A p ≤ 0)
    (hdef : ∀ p ∈ Nat.primesLE n, factorialFactorizationBalance n A p < 0 → p ≤ L) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  let D : Multiset ℕ := (Nat.primesLE n).val.bind fun p ↦
    Multiset.replicate (factorialFactorizationBalance n A p).natAbs p
  have hD_mem : ∀ q ∈ D, q ∈ Nat.primesLE n ∧ factorialFactorizationBalance n A q ≠ 0 :=
    fun _ hq ↦ deficitMultiset_mem_primes hq
  have hD_primes : ∀ q ∈ D, q.Prime := fun q hq ↦ Nat.prime_of_mem_primesLE (hD_mem q hq).1
  have hD_count (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      (D.count p : ℤ) = -factorialFactorizationBalance n A p := by
    rw [deficitMultiset_count hp]
    have := hle p hp
    omega
  by_cases hD_prod : D.prod ≤ n
  · exact exists_reduction_of_deficitMultiset_prod_le hA himb hD_primes hD_prod hD_count
  push Not at hD_prod
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    have h0 : n = 0 := by omega
    subst h0
    simp [factorialFactorizationImbalance_def] at himb
  have hD_bounds (q : ℕ) (hq : q ∈ D) : q ≤ n ∧ q ≤ L :=
    ⟨Nat.le_of_mem_primesLE (hD_mem q hq).1,
      hdef q (hD_mem q hq).1 (by
        have h1 := hle q (hD_mem q hq).1
        have h2 := (hD_mem q hq).2
        omega)⟩
  obtain ⟨S, hS_le, hS_ne, hS_prod, hn_lt⟩ :=
    exists_maximal_submultiset_prod_le hn1 hD_prod hD_bounds
  exact exists_reduction_of_submultiset_prod_le hA hD_mem hD_count hdef hS_le hS_ne hS_prod hn_lt

/-- **Waste-and-score reduction step.** If an approximate factorization `A` of `n!` into integers
in `[1, n]` has nonzero total imbalance, there exists another approximate factorization `A'` into
integers in `[1, n]` with strictly smaller total imbalance and no larger score at cutoff `L`. -/
theorem exists_factorialFactorizationScore_reduction {n L : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) (himb : factorialFactorizationImbalance n A ≠ 0) :
    ∃ A' : Multiset ℕ, (∀ a ∈ A', 1 ≤ a ∧ a ≤ n) ∧
      factorialFactorizationImbalance n A' < factorialFactorizationImbalance n A ∧
      factorialFactorizationScore n L A' ≤ factorialFactorizationScore n L A := by
  by_cases hpos : ∃ p ∈ Nat.primesLE n, 0 < factorialFactorizationBalance n A p
  · obtain ⟨p, hp, hbp⟩ := hpos
    exact exists_reduction_of_balance_pos hA hp hbp
  push Not at hpos
  by_cases hgt : ∃ p ∈ Nat.primesLE n, factorialFactorizationBalance n A p < 0 ∧ L < p
  · obtain ⟨p, hp, hbp, hpL⟩ := hgt
    exact exists_reduction_of_balance_neg_of_gt hA hp hbp hpL
  push Not at hgt
  exact exists_reduction_of_all_deficit_le hA himb hpos hgt

/-- **Waste-and-score exactness.** Every approximate factorization `A` of `n!` into integers in
`[1, n]` yields an exact factorization `B` of `n!` into factors in `[1, n]` with
`B.card * log n ≤ log (n!) + factorialFactorizationScore n L A`. -/
theorem exists_exact_factorization_card_mul_log_le_add_score {n L : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    ∃ B : Multiset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ n) ∧ B.prod = n ! ∧
      (B.card : ℝ) * Real.log n ≤ Real.log (n !) + factorialFactorizationScore n L A := by
  suffices h : ∀ k : ℕ, ∀ A : Multiset ℕ, factorialFactorizationImbalance n A = k →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) →
      ∃ B : Multiset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ n) ∧ B.prod = n ! ∧
        (B.card : ℝ) * Real.log n ≤ Real.log (n !) + factorialFactorizationScore n L A by
    exact h _ A rfl hA
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A hk hA'
    rcases eq_or_ne k 0 with rfl | hk0
    · have hprod : A.prod = n ! :=
        (prod_eq_factorial_iff_factorialFactorizationImbalance_eq_zero
          (Multiset.prod_ne_zero fun h ↦ by have := (hA' 0 h).1; omega)
          fun a ha ↦ (hA' a ha).2).2 hk
      refine ⟨A, hA', hprod, ?_⟩
      rw [factorialFactorizationScore_of_imbalance_eq_zero hk,
        factorialFactorizationWaste_eq_of_prod_eq_factorial hprod]
      linarith
    · obtain ⟨A', hA'', himb_lt, hscore_le⟩ :=
        exists_factorialFactorizationScore_reduction hA' (hk ▸ hk0)
      obtain ⟨B, hB, hprod, hle⟩ := ih _ (hk ▸ himb_lt) A' rfl hA''
      exact ⟨B, hB, hprod, hle.trans (by linarith)⟩

/-- For any approximate factorization `A` of `n!` into integers in `[1, n]`,
`factorialFactorCount n n * log n ≤ log (n!) + factorialFactorizationScore n L A`. -/
theorem factorialFactorCount_mul_log_le_add_score {n L : ℕ} {A : Multiset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n) :
    (factorialFactorCount n n : ℝ) * Real.log n ≤
      Real.log (n !) + factorialFactorizationScore n L A := by
  obtain ⟨B, hB, hprod, hle⟩ := exists_exact_factorization_card_mul_log_le_add_score (L := L) hA
  have hcard : factorialFactorCount n n ≤ B.card :=
    factorialFactorCount_le_card (fun b hb ↦ (hB b hb).2) hprod
  calc
    (factorialFactorCount n n : ℝ) * Real.log n ≤ (B.card : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_natCast_nonneg n)
    _ ≤ Real.log (n !) + factorialFactorizationScore n L A := hle

end Nat
