/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Gamma1Dimension
public import TauCeti.NumberTheory.ModularForms.Newforms.Dimension
import Mathlib.Tactic.Simproc.Divisors
import Mathlib.Tactic.Simproc.Factors
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Arithmetic dimension of the full newspace on Γ₁(N)

The old/new decomposition (Diamond and Shurman, *A First Course in Modular Forms*,
Theorem 5.8.3) gives a divisor sum with coefficients from the convolution square of
the Möbius function. Substituting `CongruenceSubgroup.gamma1CuspDim` removes all
lower-level vector spaces from that sum, including at the small divisors of N.
This follows the trivial-character calculation in
`TauCeti.NumberTheory.ModularForms.Newforms.Gamma0Dimension`.
-/

public section

namespace TauCeti

open CongruenceSubgroup
open scoped ArithmeticFunction.Moebius

/-- The dimension of the newspace across all nebentypes at level N and weight other than one,
as a divisor sum of arithmetic functions of the weight and level. -/
theorem natCast_finrank_cuspFormsNew_eq_sum_gamma1CuspDim {N : ℕ} [NeZero N] {k : ℤ}
    (hk : k ≠ 1) :
    (Module.finrank ℂ (cuspFormsNew N k) : ℚ) =
      ∑ M ∈ N.divisors, ((μ * μ) (N / M) : ℚ) * gamma1CuspDim k M := by
  have h := congrArg (Int.cast : ℤ → ℚ)
    (natCast_finrank_cuspFormsNew_eq_sum_divisors (N := N) k)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have : NeZero M := ⟨(Nat.pos_of_mem_divisors hM).ne'⟩
  rw [finrank_cuspForm_eq_gamma1CuspDim M hk]

open HeckeRing.GL2 in
/-- Among levels through twelve, only level eleven has a weight-two newform,
and its normalized newform is unique across all characters. -/
theorem card_newform_two_of_le_twelve {N : ℕ} [NeZero N] (hN : N ≤ 12) :
    Nat.card (Newform N 2) = if N = 11 then 1 else 0 := by
  rw [← Newform.finrank_cuspFormsNew]
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_finrank_cuspFormsNew_eq_sum_gamma1CuspDim (by decide)]
  have hdim (M : ℕ) (hM : M ∈ N.divisors) :
      gamma1CuspDim 2 M = if M = 11 then 1 else 0 := by
    have := Nat.pos_of_mem_divisors hM
    have := (Nat.le_of_dvd (NeZero.pos N) (Nat.dvd_of_mem_divisors hM)).trans hN
    by_cases h : M ≤ 2
    · have : NeZero M := ⟨(Nat.pos_of_mem_divisors hM).ne'⟩
      rw [← finrank_cuspForm_eq_gamma1CuspDim M (by decide),
        CuspForm.finrank_eq_zero_of_mul_index_lt_twelve, Nat.cast_zero, ite_eq_right (by omega)]
      interval_cases M <;> simp [Gamma1_index, Gamma0_prime_index 2 Nat.prime_two]
    by_cases h₄ : M ≤ 4
    · have : 3 ≤ M := by omega
      interval_cases M <;> norm_num
    rw [gamma1CuspDim_of_five_le 2 (by omega)]
    have : 5 ≤ M := by omega
    interval_cases M <;>
      norm_num [Nat.divisors_ofNat, Nat.totient_eq_mul_prod_factors, Nat.primeFactors,
        -Nat.toFinset_factors]
  rw [Finset.sum_eq_single N]
  · rw [hdim N (Nat.mem_divisors_self N (NeZero.ne N)), Nat.div_self (NeZero.pos N)]
    simp
  · intro M hM hne
    have hd := Nat.dvd_of_mem_divisors hM
    have hm : M ≠ 11 := by
      rintro rfl
      have := NeZero.pos N
      omega
    rw [hdim M hM, ite_eq_right hm, mul_zero]
  · exact fun h ↦ (h (Nat.mem_divisors_self N (NeZero.ne N))).elim

end TauCeti
