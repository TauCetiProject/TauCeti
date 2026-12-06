/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.RingTheory.Coprime.Lemmas

/-!
# The denominator error of a theta-lift chain

The common odd-class multiplier and the order of the chosen finite linear groups contribute to
the primewise denominator error. The rank and weight-gap estimates allow the logarithmically
weighted sum of this error to fit a polynomial budget, uniformly in the finite set of primes.

The coefficients and budget follow `New.Selmer.denominatorError` and
`New.Selmer.isNegligible_denominatorError` in `FirstOrder/TraceRelations.lean` and
`FitTwistsExist.lean` under `grh/src/New/Congruences/` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Real

namespace TauCeti.ThetaLift

/-- The denominator error at `p` from the common odd-class multiplier `o` and the order `g` of
the finite linear groups. The chain has `f` infinite places, row spacing parameter `t`, and
half-gap `h`. The error is a combination of natural prime multiplicities. -/
def denominatorError (f t h o g p : ℕ) : ℕ :=
  t * o.factorization p + (8 * f * t + 2 + ((4 * t + 1) * h ^ 22 + h)) * g.factorization p

/-- Expand the denominator error into the two prime multiplicities. -/
theorem denominatorError_def (f t h o g p : ℕ) :
    denominatorError f t h o g p =
      t * o.factorization p + (8 * f * t + 2 + ((4 * t + 1) * h ^ 22 + h)) * g.factorization p :=
  (rfl)

/-- Nonprime indices make no contribution to the denominator error. -/
@[simp] theorem denominatorError_of_not_prime (f t h o g : ℕ) {p : ℕ} (hp : ¬p.Prime) :
    denominatorError f t h o g p = 0 := by
  simp [denominatorError_def, Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem denominatorError_coeff_bounds {f r : ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hf : (f : ℝ) ≤ x ^ 12) (hr : (r : ℝ) ≤ 3 * x ^ 5) :
    ((5 * r : ℕ) : ℝ) ≤ x ^ 12 ∧
      ((8 * f * (5 * r) + 2 + ((4 * (5 * r) + 1) * (r ^ 8) ^ 22 + r ^ 8) : ℕ) : ℝ) ≤ x ^ 1300 := by
  have hx₁ : 1 ≤ x := by linarith
  have hr' : (r : ℝ) ≤ x ^ 7 := calc
    _ ≤ 3 * x ^ 5 := hr
    _ ≤ x ^ 2 * x ^ 5 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by rw [← pow_add]
  have ht : 5 * (r : ℝ) ≤ x ^ 12 := calc
    _ ≤ x ^ 3 * x ^ 7 := by
      gcongr
      exact (by norm_num : (5 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hx 3)
    _ = x ^ 10 := by rw [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
  have hh : (r : ℝ) ^ 8 ≤ x ^ 56 := calc
    _ ≤ (x ^ 7) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr' 8
    _ = _ := by rw [← pow_mul]
  push_cast
  refine ⟨ht, ?_⟩
  calc
    _ ≤ 8 * x ^ 12 * x ^ 12 + 2 + ((4 * x ^ 12 + 1) * (x ^ 56) ^ 22 + x ^ 56) := by
      gcongr
    _ = 8 * x ^ 24 + 2 + (4 * x ^ 1244 + x ^ 1232 + x ^ 56) := by ring
    _ ≤ 16 * x ^ 1244 := by
      nlinarith only [pow_le_pow_right₀ hx₁ (by decide : 24 ≤ 1244),
        one_le_pow₀ hx₁ (n := 1244), pow_le_pow_right₀ hx₁ (by decide : 1232 ≤ 1244),
        pow_le_pow_right₀ hx₁ (by decide : 56 ≤ 1244)]
    _ ≤ x ^ 4 * x ^ 1244 := mul_le_mul_of_nonneg_right
      ((by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hx 4)) (by positivity)
    _ = x ^ 1248 := by rw [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)

/-- At row spacing `5r` and half-gap `r⁸`, the weighted sum of denominator errors is at most
`x ^ 4000`. The odd-class contribution needs only the bound on the finite set being summed;
for the group order, a bound on its logarithm controls every such finite set. -/
theorem sum_denominatorError_mul_log_le (S : Finset ℕ) {f r o g : ℕ} {x : ℝ}
    (hx : 2 ≤ x) (hf : (f : ℝ) ≤ x ^ 12) (hr : (r : ℝ) ≤ 3 * x ^ 5)
    (ho : ∑ p ∈ S, (o.factorization p : ℝ) * log p ≤ x ^ 2000) (hg : log g ≤ x ^ 32) :
    ∑ p ∈ S, (denominatorError f (5 * r) (r ^ 8) o g p : ℝ) * log p ≤ x ^ 4000 := by
  let t := 5 * r
  let h := r ^ 8
  let e := 8 * f * t + 2 + ((4 * t + 1) * h ^ 22 + h)
  have hmass : (∑ p ∈ S, (g.factorization p : ℝ) * log p) ≤ log g := by
    rcases g.eq_zero_or_pos with rfl | hg₀
    · simp
    classical
    have hdvd : ∏ p ∈ S.filter Nat.Prime, (p : ℤ) ^ g.factorization p ∣ (g : ℤ) :=
      Finset.prod_primes_pow_dvd (fun p hp ↦ (Finset.mem_filter.mp hp).2) _ fun p _ ↦ by
        exact_mod_cast Nat.ordProj_dvd g p
    have hlog := Int.sum_mul_log_le_log_abs _ (by exact_mod_cast hg₀.ne') hdvd
    calc
      _ = ∑ p ∈ S.filter Nat.Prime, (g.factorization p : ℝ) * log p := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hfilter ↦ ?_
        have hnp : ¬p.Prime := fun hprime ↦ hfilter (Finset.mem_filter.mpr ⟨hp, hprime⟩)
        simp [Nat.factorization_eq_zero_of_not_prime _ hnp]
      _ ≤ _ := by simpa using hlog
  have hsum_nonneg (n : ℕ) : 0 ≤ ∑ p ∈ S, (n.factorization p : ℝ) * log p :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p)
  have hx₁ : 1 ≤ x := by linarith
  obtain ⟨ht, he⟩ := denominatorError_coeff_bounds hx hf hr
  calc
    _ = (t : ℝ) * (∑ p ∈ S, (o.factorization p : ℝ) * log p) +
        (e : ℝ) * (∑ p ∈ S, (g.factorization p : ℝ) * log p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [denominatorError_def, e, t, h, Nat.cast_add, Nat.cast_mul]
      ring
    _ ≤ x ^ 12 * x ^ 2000 + x ^ 1300 * x ^ 32 := by
      exact add_le_add (mul_le_mul ht ho (hsum_nonneg o) (by positivity))
        (mul_le_mul he (hmass.trans hg) (hsum_nonneg g) (by positivity))
    _ ≤ x ^ 2013 := by
      rw [← pow_add, ← pow_add, pow_succ x 2012]
      norm_num only [Nat.reduceAdd]
      nlinarith only [pow_le_pow_right₀ hx₁ (by decide : 1332 ≤ 2012),
        mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans hx₁) 2012)]
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)

end TauCeti.ThetaLift
