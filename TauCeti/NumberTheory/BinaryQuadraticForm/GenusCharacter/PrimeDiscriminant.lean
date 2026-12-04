/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.GenusCharacter.Basic
public import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Dirichlet.Character
import TauCeti.Data.ZMod.Units

/-!
# Prime-discriminant genus characters of binary quadratic forms

An even prime-discriminant character is a genus character of discriminant `P * e` when
`e` is divisible by four (`IsEvenPrimeDiscriminant.isGenusChar_mul`). This specializes the
dyadic genus characters to the characters attached to the prime discriminants `-4`, `8`, and
`-8`.

## Main results

* `TauCeti.Multiquadratic.IsEvenPrimeDiscriminant.isGenusChar_mul`: an even
  prime-discriminant character is a genus character when its cofactor is divisible by four.
* `TauCeti.Multiquadratic.primeDiscriminantCharFun_principalForm_eq_one`: a
  prime-discriminant character is trivial on coprime values of the principal form when the
  complementary factor satisfies the dyadic congruence.
-/

public section

namespace TauCeti.Multiquadratic

open BinaryQuadraticForm

/-- An even prime-discriminant character is a genus character of discriminant `P * e`
when the complementary factor `e` is divisible by four. -/
theorem IsEvenPrimeDiscriminant.isGenusChar_mul {P e : ℤ}
    (hP : IsEvenPrimeDiscriminant P) (he : e % 4 = 0) :
    IsGenusChar (P * e) (primeDiscriminantChar P hP.isPrimeDiscriminant) := by
  have h₈ (s : ℤ) (χ : MulChar (ZMod 8) ℤ) : IsGenusChar (8 * (s * e)) χ := by
    have hdiscr : 8 * (s * e) = 4 * (s * (2 * e)) := by ring
    have hmod : (2 * e) % 8 = 0 := by omega
    rw [hdiscr]
    apply isGenusChar_of_emod_eight_eq_zero
    rw [Int.mul_emod, hmod]
    simp
  rw [isGenusChar_iff]
  intro x y hunit
  rw [primeDiscriminantChar_apply_int]
  rcases hP with hP | hP | hP
  · have hmod : P.natAbs = 4 := by norm_num [hP]
    rw [hmod, hP] at hunit
    rw [hP, primeDiscriminantCharFun_neg_four]
    have h : (-4 : ℤ) * e = 4 * (-e) := by ring
    rw [h] at hunit ⊢
    exact isGenusChar_iff.mp (isGenusChar_χ₄ (Or.inl (by omega))) x y hunit
  · have hmod : P.natAbs = 8 := by norm_num [hP]
    rw [hmod, hP] at hunit
    rw [hP, primeDiscriminantCharFun_eight]
    have hχ := h₈ 1 ZMod.χ₈
    simp only [one_mul] at hχ
    exact isGenusChar_iff.mp hχ x y hunit
  · have hmod : P.natAbs = 8 := by norm_num [hP]
    rw [hmod, hP] at hunit
    rw [hP, primeDiscriminantCharFun_neg_eight]
    have h : (-8 : ℤ) * e = 8 * (-1 * e) := by ring
    rw [h] at hunit ⊢
    exact isGenusChar_iff.mp (h₈ (-1) ZMod.χ₈') x y hunit

/-- A prime-discriminant character is trivial on coprime values of the principal form
when its complementary factor satisfies the dyadic congruence. -/
theorem primeDiscriminantCharFun_principalForm_eq_one {P e : ℤ}
    (hP : IsPrimeDiscriminant P) (he : IsEvenPrimeDiscriminant P → e % 4 = 0 ∨ e % 4 = 1)
    (hD : (P * e) % 4 = 0 ∨ (P * e) % 4 = 1) (x y : ℤ)
    (hcop : IsCoprime ((principalForm (P * e)).eval x y) P) :
    primeDiscriminantCharFun P ((principalForm (P * e)).eval x y) = 1 := by
  by_cases hzero : IsEvenPrimeDiscriminant P ∧ e % 4 = 0
  · obtain ⟨hPe, he₀⟩ := hzero
    rw [← primeDiscriminantChar_apply_int P hPe.isPrimeDiscriminant]
    exact isGenusChar_iff.mp (hPe.isGenusChar_mul he₀) x y
      ((ZMod.isUnit_intCast_natAbs_iff_isCoprime _ _).mpr hcop)
  · exact primeDiscriminantCharFun_eq_one_of_four_mul_eq_sq_sub_mul_sq hP
      (fun hPe => (he hPe).resolve_left (fun h => hzero ⟨hPe, h⟩)) hcop
      (four_mul_eval_principalForm hD x y)

end TauCeti.Multiquadratic
