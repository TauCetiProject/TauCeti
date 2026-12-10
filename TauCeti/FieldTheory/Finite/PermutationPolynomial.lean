/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.PermutationPolynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.CharP.Defs
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Permutation polynomials of a finite field

Let `K` be a finite field with `q` elements. The polynomial `X ^ q - X` vanishes on `K`, so a
polynomial `f` and its remainder modulo `X ^ q - X` define the same map `K → K`. In particular `f`
is a permutation polynomial of `K` exactly when its remainder is.

## Main statements

* `Polynomial.eval_modByMonic_X_pow_card_sub_X`: `f %ₘ (X ^ q - X)` and `f` take the same values
  on `K`.
* `Polynomial.isPermutationPolynomial_modByMonic_iff`: `f` is a permutation polynomial of `K`
  exactly when `f %ₘ (X ^ q - X)` is.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Lemma 7.2, p. 348.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

section Finite

variable [Finite K]

/-- Over a finite field `K` with `q` elements, the remainder of `f` modulo `X ^ q - X` takes the
same values as `f`. -/
@[simp]
theorem eval_modByMonic_X_pow_card_sub_X (f : K[X]) (c : K) :
    (f %ₘ (X ^ Nat.card K - X)).eval c = f.eval c := by
  have := Fintype.ofFinite K
  have hc : (X ^ Nat.card K - X : K[X]).eval c = 0 := by
    rw [eval_sub, eval_pow, eval_X, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hc, zero_mul, sub_zero]

/-- Over a finite field `K` with `q` elements, `f` is a permutation polynomial exactly when its
remainder modulo `X ^ q - X` is. -/
theorem isPermutationPolynomial_modByMonic_iff {f : K[X]} :
    IsPermutationPolynomial (f %ₘ (X ^ Nat.card K - X)) ↔ IsPermutationPolynomial f := by
  simp only [isPermutationPolynomial_iff, eval_modByMonic_X_pow_card_sub_X]

end Finite

section Fintype

variable [Fintype K]

/-- Over a finite field `K` with `q` elements, a remainder modulo `X ^ q - X` has degree below
`q`. -/
theorem natDegree_modByMonic_X_pow_card_sub_X_lt (f : K[X]) :
    (f %ₘ (X ^ Fintype.card K - X)).natDegree < Fintype.card K := by
  have hq := Fintype.one_lt_card (α := K)
  have hm : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have h1 : (X ^ Fintype.card K - X : K[X]) ≠ 1 := by
    intro h1
    have := natDegree_X_pow_sub_X (R := K) hq
    rw [h1, natDegree_one] at this
    omega
  simpa only [natDegree_X_pow_sub_X hq] using natDegree_modByMonic_lt f hm h1

/-- Over a finite field `K` with `q` elements, the power sum `∑ c, f(c) ^ t` is minus the
coefficient of `X ^ (q - 1)` in the remainder of `f ^ t` modulo `X ^ q - X`. -/
theorem sum_eval_pow_eq_neg_coeff_modByMonic (f : K[X]) (t : ℕ) :
    ∑ c, f.eval c ^ t =
      -((f ^ t) %ₘ (X ^ Fintype.card K - X)).coeff (Fintype.card K - 1) := by
  have hq := Fintype.one_lt_card (α := K)
  have h : ∀ c, ((f ^ t) %ₘ (X ^ Fintype.card K - X)).eval c = f.eval c ^ t := by
    intro c
    rw [← eval_pow]
    simpa only [Nat.card_eq_fintype_card] using eval_modByMonic_X_pow_card_sub_X (f ^ t) c
  simp_rw [← h]
  have := natDegree_modByMonic_X_pow_card_sub_X_lt (f ^ t)
  exact TauCeti.FiniteField.sum_eval_of_natDegree_lt (by omega)

end Fintype

variable [Finite K] in
/-- **Hermite's criterion, second form**: over a finite field `K` with `q` elements and
characteristic `p`, `f` is a permutation polynomial exactly when the remainder of `f ^ (q - 1)`
modulo `X ^ q - X` has degree `q - 1`, and for `1 ≤ t ≤ q - 2` with `p ∤ t` the remainder of
`f ^ t` modulo `X ^ q - X` has degree at most `q - 2`. -/
theorem isPermutationPolynomial_iff_natDegree_pow_modByMonic {f : K[X]} :
    IsPermutationPolynomial f ↔
      ((f ^ (Nat.card K - 1)) %ₘ (X ^ Nat.card K - X)).natDegree = Nat.card K - 1 ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Nat.card K - 2 → ¬ ringChar K ∣ t →
          ((f ^ t) %ₘ (X ^ Nat.card K - X)).degree ≤ (Nat.card K - 2 : ℕ) := by
  have := Fintype.ofFinite K
  have hq := Fintype.one_lt_card (α := K)
  simp only [Nat.card_eq_fintype_card]
  have hlt := fun t ↦ natDegree_modByMonic_X_pow_card_sub_X_lt (f ^ t)
  have hdeg : ∀ t, ((f ^ t) %ₘ (X ^ Fintype.card K - X)).degree ≤ (Fintype.card K - 2 : ℕ) ↔
      ∑ c, f.eval c ^ t = 0 := by
    intro t
    rw [sum_eval_pow_eq_neg_coeff_modByMonic, neg_eq_zero, degree_le_iff_coeff_zero]
    refine ⟨fun h ↦ h _ (by exact_mod_cast (by omega : Fintype.card K - 2 < Fintype.card K - 1)),
      fun h m hm ↦ ?_⟩
    have hm' : Fintype.card K - 2 < m := by exact_mod_cast hm
    by_cases hm1 : m = Fintype.card K - 1
    · rwa [hm1]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hlt t; omega)
  have hnat : ((f ^ (Fintype.card K - 1)) %ₘ (X ^ Fintype.card K - X)).natDegree =
      Fintype.card K - 1 ↔ ∑ c, f.eval c ^ (Fintype.card K - 1) ≠ 0 := by
    rw [sum_eval_pow_eq_neg_coeff_modByMonic, neg_ne_zero]
    refine ⟨fun h hc ↦ ?_, fun h ↦ natDegree_eq_of_le_of_coeff_ne_zero
      (by have := hlt (Fintype.card K - 1); omega) h⟩
    have hr : (f ^ (Fintype.card K - 1)) %ₘ (X ^ Fintype.card K - X) ≠ 0 := by
      intro hr
      rw [hr, natDegree_zero] at h
      omega
    exact hr (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h]; exact hc))
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective,
    TauCeti.FiniteField.injective_iff_sum_pow, hnat]
  simp only [hdeg]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, fun t _ ht _ ↦ h0 t (by omega)⟩,
    fun ⟨h1, h0⟩ ↦ ⟨TauCeti.FiniteField.sum_pow_eq_zero_of_not_dvd h0, h1⟩⟩

end Polynomial
