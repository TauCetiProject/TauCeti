/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LocalPrimeSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reciprocal contributions at quadratic primes

For the reciprocal kernel, the local prime sum gives the coefficient that multiplies a column
count in a theta-jet divisibility estimate. The ramified contribution is half of the positive
geometric tail; the inert contribution uses only its odd terms. Both are bounded by `2 / p`.

These are the reciprocal coefficients of `New.gammaPrime` in lsernau/grh-lean at `72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

/-- The reciprocal contribution of the ramified prime is `1 / (2(d − 1))`. -/
theorem localPrimeSum_inv_self (d : ℕ) [Fact d.Prime] :
    localPrimeSum d d (fun n ↦ (n : ℝ)⁻¹) = 1 / (2 * ((d : ℝ) - 1)) := by
  have hd : (1 : ℝ) < d := by exact_mod_cast (Fact.out : d.Prime).one_lt
  have hinv := inv_lt_one_of_one_lt₀ hd
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (d : ℝ)⁻¹) hinv
  have htail : Summable (fun n : ℕ ↦ if 0 < n then (d : ℝ)⁻¹ ^ n else 0) :=
    hg.of_nonneg_of_le (fun n ↦ by split <;> positivity) (fun n ↦ by
      split
      · exact le_rfl
      · positivity)
  rw [localPrimeSum_self]
  simp only [Nat.cast_pow, ← inv_pow]
  rw [htail.tsum_eq_zero_add]
  simp only [lt_irrefl, ↓reduceIte, zero_add, Nat.zero_lt_succ, pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by positivity) hinv]
  field_simp

/-- The reciprocal contribution of an inert prime is `p / (p² − 1)`. -/
theorem localPrimeSum_inv_of_legendreSym_eq_neg_one {d p : ℕ} [Fact d.Prime]
    (hχ : legendreSym d p = -1) :
    localPrimeSum d p (fun n ↦ (n : ℝ)⁻¹) = (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  have hp : 2 ≤ p := by
    by_contra! h
    interval_cases p <;> simp at hχ
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hinv := inv_lt_one_of_one_lt₀ hp'
  let e : ℕ ≃ ↑({n : ℕ | Odd n} : Set ℕ) :=
    ⟨fun n ↦ ⟨2 * n + 1, ⟨n, by omega⟩⟩, fun n ↦ n / 2,
      fun n ↦ by dsimp; omega,
      fun n ↦ Subtype.ext (by dsimp; obtain ⟨k, hk⟩ := n.property; omega)⟩
  have hs := tsum_subtype {n : ℕ | Odd n} (fun n ↦ ((p ^ n : ℕ) : ℝ)⁻¹)
  rw [localPrimeSum_eq_tsum_of_legendreSym_eq_neg_one hχ]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hs
  rw [← hs, ← e.tsum_eq (fun n ↦ ((p ^ (n : ℕ) : ℕ) : ℝ)⁻¹)]
  simp only [e, Equiv.coe_fn_mk, Nat.cast_pow, ← inv_pow]
  simp_rw [pow_add, pow_mul, pow_one]
  rw [tsum_mul_right,
    tsum_geometric_of_lt_one (by positivity) (pow_lt_one₀ (by positivity) hinv (by decide))]
  field_simp

/-- The reciprocal contribution is at most `2 / p`; this includes the vanishing cases. -/
theorem localPrimeSum_inv_le (d p : ℕ) [Fact d.Prime] :
    localPrimeSum d p (fun n ↦ (n : ℝ)⁻¹) ≤ 2 / (p : ℝ) := by
  by_cases hpd : p = d
  · subst p
    have hd : (2 : ℝ) ≤ d := by exact_mod_cast (Fact.out : d.Prime).two_le
    rw [localPrimeSum_inv_self, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  by_cases hχ : legendreSym d p = -1
  · have hp : 2 ≤ p := by
      by_contra! h
      interval_cases p <;> simp at hχ
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [localPrimeSum_inv_of_legendreSym_eq_neg_one hχ,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  · simpa only [localPrimeSum_def, hpd, hχ, false_and, or_self, and_false, ite_false,
      tsum_zero, mul_zero] using (by positivity : 0 ≤ 2 / (p : ℝ))

end TauCeti.OneSidedBound
