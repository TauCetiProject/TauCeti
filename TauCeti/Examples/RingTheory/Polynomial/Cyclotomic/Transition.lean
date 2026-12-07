/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Transition
public import TauCeti.RingTheory.RootsOfUnity.Complex.CompatibleRoots

/-!
# Compatible roots and cyclotomic transitions: reference values

The compatible complex roots of order `2` and `6` are `ζ_2 = -1` and
`ζ_6 = ζ_2 ζ_3 = exp(5πi / 3)`, which is not `exp(2πi / 6)`; so `ζ_6 ^ 2 = ζ_3 ^ 2` differs from
`ζ_3`: the root of order `3` is not the square of the root of order `6`. The transition exponent
of the prime edge `5 → 10` is the residue `6`, congruent to `2` modulo `2` and to `1` modulo `5`,
and `ζ_5 = ζ_10 ^ 6`; the root difference of that edge is `ζ_10 - ζ_5 = -2 ζ_5`, of valuation one
at `2`. For the edges `4 → 12` and `3 → 9` at the prime `3` the root differences have second and
sixth powers associated to `3`.
-/

public section

open Polynomial AdjoinRoot Real

namespace TauCeti.Examples

/-- The compatible root of order `2` is `-1`. -/
example : complexCompatibleRoot 2 = -1 :=
  (isPrimitiveRoot_complexCompatibleRoot two_ne_zero).eq_neg_one_of_two_right

/-- `ζ_6 = ζ_2 ζ_3 = exp(5πi / 3)`. -/
theorem complexCompatibleRoot_six :
    complexCompatibleRoot 6 = Complex.exp (5 * π * Complex.I / 3) := by
  have h2 : complexCompatibleRoot 2 = Complex.exp (2 * π * Complex.I / 2) := by
    simpa using complexCompatibleRoot_prime_pow Nat.prime_two 1
  have h3 : complexCompatibleRoot 3 = Complex.exp (2 * π * Complex.I / 3) := by
    simpa using complexCompatibleRoot_prime_pow Nat.prime_three 1
  rw [(by norm_num : (6 : ℕ) = 2 * 3), complexCompatibleRoot_mul_of_coprime (by norm_num), h2, h3,
    ← Complex.exp_add]
  ring_nf

/-- `ζ_6` is not `exp(2πi / 6)`. -/
example : complexCompatibleRoot 6 ≠ Complex.exp (2 * π * Complex.I / 6) := by
  rw [complexCompatibleRoot_six]
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hπI : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have hk3 : (k : ℂ) * 3 = 2 :=
    mul_left_cancel₀ hπI (by linear_combination (-3 / 2 : ℂ) * hk)
  have : k * 3 = 2 := by exact_mod_cast hk3
  omega

/-- `ζ_6 = ζ_2 ζ_3`, so `ζ_6 ^ 2 = ζ_3 ^ 2` is not `ζ_3`. -/
example : complexCompatibleRoot 6 ^ (6 / 3) ≠ complexCompatibleRoot 3 := by
  have h3 := isPrimitiveRoot_complexCompatibleRoot (by norm_num : (3 : ℕ) ≠ 0)
  rw [(by norm_num : (6 : ℕ) = 2 * 3), complexCompatibleRoot_mul_of_coprime (by norm_num),
    (isPrimitiveRoot_complexCompatibleRoot two_ne_zero).eq_neg_one_of_two_right,
    (by norm_num : 2 * 3 / 3 = 2), neg_one_mul, neg_sq, sq]
  intro h
  refine h3.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num) ?_
  rw [pow_one]
  exact (mul_eq_left₀ (h3.ne_zero (by norm_num))).mp h

/-- The transition exponent of the prime edge `5 → 10` is `6`: the residue congruent to `2`
modulo `2` and to `1` modulo `5`. -/
theorem cyclotomicTransitionExponent_five_two_mul_five :
    cyclotomicTransitionExponent 5 (2 * 5) = 6 := by
  refine ((eq_cyclotomicTransitionExponent_prime_mul_iff Nat.prime_two (by norm_num)).mpr ?_).symm
  have h5 : (5 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  simp only [h5]
  decide

/-- `ζ_5 = ζ_10 ^ 6`. -/
example : complexCompatibleRoot 10 ^ 6 = complexCompatibleRoot 5 := by
  have h := isCompatiblePrimitiveRoots_complexCompatibleRoot.pow_cyclotomicTransitionExponent
    (dvd_mul_left 5 2) (by norm_num)
  rw [cyclotomicTransitionExponent_five_two_mul_five] at h
  exact h

/-- The root difference of the edge `5 → 10` is `ζ_10 - ζ_5 = -2 ζ_5`. -/
example : complexCompatibleRoot 10 - complexCompatibleRoot 5 = -2 * complexCompatibleRoot 5 := by
  rw [(by norm_num : (10 : ℕ) = 2 * 5), complexCompatibleRoot_mul_of_coprime (by norm_num),
    (isPrimitiveRoot_complexCompatibleRoot two_ne_zero).eq_neg_one_of_two_right]
  ring

/-- For the edge `4 → 12` at the prime `3`, the square of the root difference is associated to
`3`. -/
example : Associated ((root (cyclotomic (3 * 4) ℤ) -
    cyclotomicTransition ℤ (dvd_mul_left 4 3) (root (cyclotomic 4 ℤ))) ^ 2)
      (3 : AdjoinRoot (cyclotomic (3 * 4) ℤ)) := by
  have h := associated_root_sub_cyclotomicTransition_root_pow_totient ℤ Nat.prime_three 4
  rwa [Nat.factorization_eq_zero_of_not_dvd (by norm_num), zero_add, pow_one,
    Nat.totient_prime Nat.prime_three] at h

/-- For the edge `3 → 9` at the prime `3`, the sixth power of the root difference is associated
to `3`. -/
example : Associated ((root (cyclotomic (3 * 3) ℤ) -
    cyclotomicTransition ℤ (dvd_mul_left 3 3) (root (cyclotomic 3 ℤ))) ^ 6)
      (3 : AdjoinRoot (cyclotomic (3 * 3) ℤ)) := by
  have h := associated_root_sub_cyclotomicTransition_root_pow_totient ℤ Nat.prime_three 3
  rwa [Nat.Prime.factorization_self Nat.prime_three, Nat.totient_prime_pow Nat.prime_three
    (by norm_num)] at h

end TauCeti.Examples
