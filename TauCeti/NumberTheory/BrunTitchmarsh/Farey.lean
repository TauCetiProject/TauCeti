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
import TauCeti.Data.Nat.Totient

/-!
# A lower bound for weighted exponential sums over reduced fractions

For a sequence missing one residue class modulo each prime up to `Q` not dividing `k`,
Montgomery's local inequality gives a contribution at every squarefree denominator coprime
to `k`. Summing with Montgomery and Vaughan's weights gives the lower bound
`weightedSieveDiagonal_mul_norm_sum_sq_le`. The right side includes *all* reduced fractions,
indexed as in `TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le`, so it can be
compared directly to an upper large sieve bound with the same weights.

For indices `m` where no such prime divides `l + k m`, the forbidden class is the root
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
  let Ω : (p : ℕ) → Finset (ZMod p) := fun p ↦ if p.Coprime k then {r p} else ∅
  have hΩ : ∀ p : ℕ, p.Prime → p ≤ Q → ∀ m ∈ s, (m : ZMod p) ∈ Ω p → a m = 0 := by
    intro p hp hpQ m hm h
    by_cases hpk : p.Coprime k
    · exact ha p hp hpQ hpk m hm (by simpa only [Ω, ite_eq_left hpk, mem_singleton] using h)
    · simp [Ω, hpk] at h
  refine le_of_eq_of_le ?_ (sum_mul_prod_card_div_mul_norm_sum_sq_le_sum_range
    (Q := Q) (fun q ↦ ((N : ℝ) + 3 / 2 * q * Q)⁻¹) (by intros; positivity) a s Ω hΩ)
  congr 1
  rw [weightedSieveDiagonal_def, sum_filter, sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hsq : Squarefree q
  · rw [ite_eq_left hsq]
    by_cases hcop : q.Coprime k
    · have hcard (p : ℕ) (hp : p ∈ q.primeFactors) : #(Ω p) = 1 := by
        simp only [Ω, ite_eq_left (hcop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)),
          card_singleton]
      have hφ : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
        rw [Nat.totient_eq_prod_primeFactors_sub_one hsq, Nat.cast_prod]
        exact prod_congr rfl fun p hp ↦ Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)
      rw [ite_eq_left hcop, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree hsq, Int.cast_one,
        mul_comm, hφ]
      congr 1
      simp +contextual only [hcard, Nat.cast_one, prod_div_distrib, prod_const_one]
    · obtain ⟨p, hp, hpq, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      have hpq' := Nat.mem_primeFactors.mpr ⟨hp, hpq, hsq.ne_zero⟩
      rw [ite_eq_right hcop, prod_eq_zero hpq', mul_zero]
      simp [Ω, hp.dvd_iff_not_coprime.mp hpk]
  · simp [hsq, moebius_eq_zero_of_not_squarefree hsq]

/-- For a sifted set of indices, the weighted sum over reduced fractions dominates the
diagonal times the squared count. This applies in particular when `|l + k m|` is prime
and exceeds the cutoff. No coprimality condition on `l` is needed. -/
theorem weightedSieveDiagonal_mul_card_sq_le {k Q : ℕ} (N : ℕ) (l : ℤ) (s : Finset ℤ)
    (hs : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ≤ Q → p.Coprime k → ¬ (p : ℤ) ∣ l + k * m) :
    weightedSieveDiagonal k Q N * (#s : ℝ) ^ 2 ≤
      ∑ q ∈ range Q, ((N : ℝ) + 3 / 2 * (q + 1 : ℕ) * Q)⁻¹ *
        ∑ u : (ZMod (q + 1))ˣ, ‖∑ m ∈ s,
          (Real.fourierChar ((m : ℝ) *
            (((u : ZMod (q + 1)).val : ℝ) / (q + 1 : ℕ))) : ℂ)‖ ^ 2 := by
  let r : (p : ℕ) → ZMod p := fun p ↦ (k : ZMod p)⁻¹ * (-l : ℤ)
  have avoid (p : ℕ) (hp : p.Prime) (hpQ : p ≤ Q) (hpk : p.Coprime k)
      (m : ℤ) (hm : m ∈ s) : (m : ZMod p) ≠ r p := by
    intro he
    apply hs m hm p hp hpQ hpk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, he, r, ← mul_assoc,
      ZMod.coe_mul_inv_eq_one k hpk.symm, one_mul, Int.cast_neg, add_neg_cancel]
  simpa using weightedSieveDiagonal_mul_norm_sum_sq_le N (fun _ ↦ 1) s r
    fun p hp hpQ hpk m hm he ↦ (avoid p hp hpQ hpk m hm he).elim

end TauCeti
