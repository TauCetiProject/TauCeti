/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# The Goldbach local factor in Chen's theorem

The universal product runs over odd primes. At a positive integer the finite
correction depends only on its distinct odd prime divisors. For a numerical
lower bound on the product, compare with the reciprocal Wallis product. Retain
the gain from omitting the composite odd integers up to 51.
-/

public section

open Finset Filter
open scoped Real

noncomputable section

namespace TauCeti.SieveWeighted.Chen

/-- The factor for the odd integer `2i + 3`. Nonprimes contribute one. -/
@[expose] def oddPrimeTerm (i : ℕ) : ℝ :=
  if (2 * i + 3).Prime then 1 - 1 / (2 * (i : ℝ) + 2) ^ 2 else 1

/-- The twin-prime constant, in the normalization of Chen's Theorem 1. -/
@[expose] def twinPrimeConstant : ℝ := ∏' i, oddPrimeTerm i

/-- Convergence of the universal product in the Goldbach local factor. -/
theorem multipliable_oddPrimeTerm : Multipliable oddPrimeTerm := by
  have hs : Summable fun i : ℕ ↦ 1 / (2 * (i : ℝ) + 2) ^ 2 := by
    have hinj : Function.Injective (fun i : ℕ ↦ 2 * i + 2) := by
      intro i j hij
      dsimp at hij
      omega
    simpa [Function.comp_def] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hinj
  have hd : Summable fun i ↦ 1 - oddPrimeTerm i := by
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hs <;>
      unfold oddPrimeTerm <;> split <;>
      simp only [sub_sub_cancel, sub_self, le_refl] <;> positivity
  simpa using Real.multipliable_one_add_of_summable hd.neg

private def adjustment (i : ℕ) : ℝ :=
  if (2 * i + 3).Prime then 1 else
    (2 * (i : ℝ) + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))

private theorem adjustment_ge_one (i : ℕ) : 1 ≤ adjustment i := by
  unfold adjustment
  split
  · exact le_rfl
  · field_simp
    nlinarith

private theorem prod_adjustment (n : ℕ) :
    ∏ i ∈ range n, adjustment i =
      Real.Wallis.W n * ∏ i ∈ range n, oddPrimeTerm i := by
  rw [Real.Wallis.W, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  unfold adjustment oddPrimeTerm
  split
  · field_simp
    ring
  · rw [mul_one]

private theorem correction :
    (3.1416 : ℝ) / 2 * 0.6563 < ∏ i ∈ range 25, adjustment i := by
  let a (i : ℕ) := if (2 * i + 3).Prime then 1 else (2 * i + 2) ^ 2
  let b (i : ℕ) := if (2 * i + 3).Prime then 1 else (2 * i + 1) * (2 * i + 3)
  have hadj (i : ℕ) : adjustment i = (a i : ℝ) / b i := by
    unfold a b adjustment
    split
    · simp
    · push_cast
      rw [div_mul_div_comm, sq]
  have hb : 0 < ∏ i ∈ range 25, b i :=
    prod_pos fun i _ ↦ by unfold b; split <;> positivity
  have hab : 31416 * 6563 * ∏ i ∈ range 25, b i < 200000000 * ∏ i ∈ range 25, a i := by
    unfold a b
    decide +kernel
  simp_rw [hadj]
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, lt_div_iff₀ (by exact_mod_cast hb)]
  have h : (31416 : ℝ) * 6563 * ↑(∏ i ∈ range 25, b i) <
      200000000 * ↑(∏ i ∈ range 25, a i) := by exact_mod_cast hab
  linarith

/-- Wallis' product, omitting the composites through 51, gives a uniform
numerical lower bound for the twin-prime constant. -/
theorem lt_twinPrimeConstant : 0.6563 < twinPrimeConstant := by
  have hprod := multipliable_oddPrimeTerm.hasProd.tendsto_prod_nat
  have hc : 3.1416 / 2 * 0.6563 ≤ π / 2 * twinPrimeConstant := by
    apply ge_of_tendsto (Real.Wallis.tendsto_W_nhds_pi_div_two.mul hprod)
    filter_upwards [eventually_ge_atTop 25] with n hn
    refine correction.le.trans ?_
    rw [← prod_adjustment]
    exact prod_le_prod_of_subset_of_one_le₀ (range_mono hn)
      (fun i _ ↦ zero_le_one.trans (adjustment_ge_one i)) (fun i _ _ ↦ adjustment_ge_one i)
  apply lt_of_mul_lt_mul_left _ Real.pi_div_two_pos.le
  linarith [Real.pi_lt_d4]

/-- The Goldbach local factor `C_N`. At zero use the value zero, since the
finite correction is only intended for a positive argument. -/
@[expose] def goldbachFactor (N : ℕ) : ℝ :=
  if N = 0 then 0 else twinPrimeConstant *
    ∏ p ∈ N.primeFactors with 2 < p, ((p : ℝ) - 1) / (p - 2)

/-- The value at zero is fixed by convention. -/
@[simp] theorem goldbachFactor_zero : goldbachFactor 0 = 0 := by
  simp [goldbachFactor]

/-- No finite correction occurs at two. -/
@[simp] theorem goldbachFactor_two : goldbachFactor 2 = twinPrimeConstant := by
  have h : ({2} : Finset ℕ).filter (fun p ↦ 2 < p) = ∅ := by decide
  rw [goldbachFactor, ite_eq_right (by decide : (2 : ℕ) ≠ 0), Nat.prime_two.primeFactors, h,
    prod_empty, mul_one]

/-- Each finite correction is at least one. -/
theorem twinPrimeConstant_le_goldbachFactor {N : ℕ} (hN : N ≠ 0) :
    twinPrimeConstant ≤ goldbachFactor N := by
  rw [goldbachFactor, ite_eq_right hN]
  refine le_mul_of_one_le_right (by linarith [lt_twinPrimeConstant]) (one_le_prod₀ fun p hp ↦ ?_)
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- A uniform lower bound for the factor at every positive argument. -/
theorem lt_goldbachFactor {N : ℕ} (hN : N ≠ 0) : 0.6563 < goldbachFactor N :=
  lt_twinPrimeConstant.trans_le (twinPrimeConstant_le_goldbachFactor hN)

/-- Only the set of odd prime divisors matters. The condition on divisors
also makes the two arguments vanish simultaneously. -/
theorem goldbachFactor_congr {M N : ℕ}
    (h : ∀ p : ℕ, p.Prime → 2 < p → (p ∣ M ↔ p ∣ N)) :
    goldbachFactor M = goldbachFactor N := by
  have h₀ (a b : ℕ) (h' : ∀ p : ℕ, p.Prime → 2 < p → (p ∣ a ↔ p ∣ b))
      (ha : a = 0) : b = 0 := by
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (b + 3)
    have hd := (h' p hp' (by omega)).mp (ha ▸ dvd_zero p)
    by_contra hb
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
    omega
  have he : M = 0 ↔ N = 0 :=
    ⟨h₀ M N h, h₀ N M fun p hp hp' ↦ (h p hp hp').symm⟩
  have hs : (M.primeFactors.filter fun p ↦ 2 < p) = N.primeFactors.filter fun p ↦ 2 < p := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, ne_eq, he]
    by_cases h' : p.Prime ∧ 2 < p
    · rw [h p h'.1 h'.2]
    · tauto
  simp only [goldbachFactor, he, hs]

/-- Adjoining a new odd prime divisor contributes its local correction. -/
theorem goldbachFactor_mul_prime {N p : ℕ} (hp : p.Prime) (h : 2 < p) (hd : ¬p ∣ N) :
    goldbachFactor (N * p) = goldbachFactor N * (((p : ℝ) - 1) / (p - 2)) := by
  have hN : N ≠ 0 := fun he ↦ hd (he ▸ dvd_zero p)
  have hnot : p ∉ N.primeFactors.filter (fun q ↦ 2 < q) :=
    fun hh ↦ hd (Nat.mem_primeFactors.mp (mem_filter.mp hh).1).2.1
  rw [goldbachFactor, goldbachFactor, ite_eq_right (mul_ne_zero hN hp.ne_zero), ite_eq_right hN,
    Nat.primeFactors_mul hN hp.ne_zero, hp.primeFactors, union_singleton, filter_insert,
    ite_eq_left h, prod_insert hnot]
  ring

/-- The correction at six is two. -/
theorem goldbachFactor_six : goldbachFactor 6 = 2 * twinPrimeConstant := by
  rw [show (6 : ℕ) = 2 * 3 from rfl,
    goldbachFactor_mul_prime Nat.prime_three (by decide) (by decide), goldbachFactor_two]
  push_cast
  ring

/-- The correction at ten is four thirds. -/
theorem goldbachFactor_ten : goldbachFactor 10 = 4 / 3 * twinPrimeConstant := by
  rw [show (10 : ℕ) = 2 * 5 from rfl,
    goldbachFactor_mul_prime (by decide) (by decide) (by decide), goldbachFactor_two]
  push_cast
  ring

/-- A repeated prime factor contributes no additional correction. -/
theorem goldbachFactor_eighteen : goldbachFactor 18 = goldbachFactor 6 := by
  apply goldbachFactor_congr
  intro p hp _
  change p ∣ 6 * 3 ↔ p ∣ 6
  rw [hp.dvd_mul]
  exact or_iff_left_of_imp fun hd ↦ hd.trans (by decide)

end TauCeti.SieveWeighted.Chen
