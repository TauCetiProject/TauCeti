/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.SquarefreeTotientSum.Weighted
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Units
import TauCeti.Analysis.Fourier.LargeSieve.ForbiddenResidues
import TauCeti.Analysis.Fourier.ZMod

/-!
# A lower bound for weighted exponential sums over reduced fractions

For a sequence missing one residue class modulo each prime up to `Q` not dividing `k`,
Montgomery's local inequality gives a contribution at every squarefree denominator coprime
to `k`. Summing with Montgomery and Vaughan's weights gives the lower bound
`weightedSieveDiagonal_mul_norm_sum_sq_le`. The right side includes *all* reduced fractions,
indexed as in `TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le`, so it can be
compared directly to an upper large sieve bound with the same weights.

For indices `m` where `l + k m` is prime and exceeds `Q`, the forbidden class is the root
of `l + k m` modulo each such prime. The resulting bound
`weightedSieveDiagonal_mul_card_sq_le` is the arithmetic side of the Brun–Titchmarsh sieve.

## References

* H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika 20 (1973), Theorem 2.
* H. L. Montgomery, *The analytic principle of the large sieve*, Bull. Amer. Math. Soc.
  84 (1978), §§6 and 8.
-/

public section

open Finset ArithmeticFunction
open scoped Moebius

namespace TauCeti

/-- Montgomery–Vaughan weighted lower bound for complex coefficients vanishing on one
class modulo each prime up to `Q` coprime to `k`. The weight parameter `N` need not bound
the span of the support for this direction. The denominator at index `q` is `q + 1`. -/
theorem weightedSieveDiagonal_mul_norm_sum_sq_le {k Q : ℕ} (N : ℕ) (a : ℤ → ℂ)
    (s : Finset ℤ) (r : (p : ℕ) → ZMod p)
    (ha : ∀ p : ℕ, p.Prime → p ≤ Q → p.Coprime k →
      ∀ m ∈ s, (m : ZMod p) = r p → a m = 0) :
    weightedSieveDiagonal k Q N * ‖∑ m ∈ s, a m‖ ^ 2 ≤
      ∑ q ∈ range Q, ((N : ℝ) + 3 / 2 * (q + 1 : ℕ) * Q)⁻¹ *
        ∑ u : (ZMod (q + 1))ˣ, ‖∑ m ∈ s, a m *
          (Real.fourierChar ((m : ℝ) *
            (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 := by
  rw [weightedSieveDiagonal_def, sum_filter, ← Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel, sum_mul]
  refine sum_le_sum fun q hq ↦ ?_
  rw [add_comm 1 q]
  have hQ : q + 1 ≤ Q := mem_range.mp hq
  split_ifs with hcop
  · by_cases hsq : Squarefree (q + 1)
    · have hlocal := norm_sum_sq_div_totient_le_sum_units a s hsq r fun p hp ↦
        ha p (Nat.prime_of_mem_primeFactors hp) ((Nat.le_of_mem_primeFactors hp).trans hQ)
          (hcop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
      simp_rw [ZMod.stdAddChar_mul_intCast] at hlocal
      rw [← Int.cast_pow, moebius_sq_eq_one_of_squarefree hsq, Int.cast_one]
      calc
        _ = ((N : ℝ) + 3 / 2 * (q + 1 : ℕ) * Q)⁻¹ *
            (‖∑ m ∈ s, a m‖ ^ 2 / (Nat.totient (q + 1) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlocal (by positivity)
    · simp only [moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero,
        zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul]
      positivity
  · rw [zero_mul]
    positivity

/-- For any finite set of indices at which `|l + k m|` is prime and exceeds the cutoff,
the weighted sum over reduced fractions dominates the diagonal times the squared count.
No coprimality condition on `l` is needed. -/
theorem weightedSieveDiagonal_mul_card_sq_le {k Q : ℕ} (N : ℕ) (l : ℤ) (s : Finset ℤ)
    (hs : ∀ m ∈ s, (l + k * m).natAbs.Prime ∧ Q < (l + k * m).natAbs) :
    weightedSieveDiagonal k Q N * (#s : ℝ) ^ 2 ≤
      ∑ q ∈ range Q, ((N : ℝ) + 3 / 2 * (q + 1 : ℕ) * Q)⁻¹ *
        ∑ u : (ZMod (q + 1))ˣ, ‖∑ m ∈ s,
          (Real.fourierChar ((m : ℝ) *
            (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 := by
  let r : (p : ℕ) → ZMod p := fun p ↦ (k : ZMod p)⁻¹ * (-l : ℤ)
  have avoid (p : ℕ) (hp : p.Prime) (hpQ : p ≤ Q) (hpk : p.Coprime k)
      (m : ℤ) (hm : m ∈ s) : (m : ZMod p) ≠ r p := by
    intro he
    have hd : (p : ℤ) ∣ l + k * m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, he, r, ← mul_assoc,
        ZMod.coe_mul_inv_eq_one k hpk.symm, one_mul, Int.cast_neg, add_neg_cancel]
    obtain ⟨hprime, hgt⟩ := hs m hm
    have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).mp
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
    exact (hpQ.trans_lt hgt).ne heq
  simpa using weightedSieveDiagonal_mul_norm_sum_sq_le N (fun _ ↦ 1) s r
    fun p hp hpQ hpk m hm he ↦ (avoid p hp hpQ hpk m hm he).elim

end TauCeti
