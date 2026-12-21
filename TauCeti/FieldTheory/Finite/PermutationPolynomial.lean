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
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.PowerSums
import TauCeti.Algebra.CharP.PowerSum
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Analysis.Fourier.FiniteAbelian.UniformDistance

/-!
# Permutation polynomials of a finite field

Let `K` be a finite field with `q` elements and characteristic `p`. The polynomial `X ^ q - X`
vanishes on `K`, so a polynomial `f` and its remainder modulo `X ^ q - X` define the same map
`K → K`. The sum `∑ c, g(c)` is minus the coefficient of `X ^ (q - 1)` in the remainder of `g`.
With the power sum criterion `TauCeti.FiniteField.injective_iff_sum_pow` for injectivity, this
gives Hermite's criterion for permutation polynomials. Fourier analysis on the additive group gives
a second criterion, by the sums `∑ c, ψ (f(c))` over the nontrivial additive characters `ψ`; it
holds over every finite ring.

## Main statements

* `Polynomial.isPermutationPolynomial_modByMonic_iff`: `f` is a permutation polynomial of `K`
  exactly when `f %ₘ (X ^ q - X)` is.
* `Polynomial.eval_modByMonic_X_pow_fintypeCard_sub_X`: `f %ₘ (X ^ q - X)` and `f` agree on `K`.
* `Polynomial.isPermutationPolynomial_modByMonic_fintypeCard_iff`: the reduction with
  `Fintype.card K`.
* `Polynomial.sum_eval_eq_neg_coeff_modByMonic`: `∑ c, g(c)` is minus the coefficient of
  `X ^ (q - 1)` in `g %ₘ (X ^ q - X)`.
* `Polynomial.isPermutationPolynomial_iff_hermite`: Hermite's criterion. `f` is a permutation
  polynomial exactly when it has exactly one root in `K`, and for `1 ≤ t ≤ q - 2` with `p ∤ t`
  the remainder of `f ^ t` modulo `X ^ q - X` has degree at most `q - 2`.
* `Polynomial.isPermutationPolynomial_iff_natDegree_pow_modByMonic`: the second form, with the
  root condition replaced by the condition that the remainder of `f ^ (q - 1)` has degree
  `q - 1`.
* `Polynomial.not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one`: a polynomial whose
  degree `d > 1` divides `q - 1` is not a permutation polynomial.
* `Polynomial.isPermutationPolynomial_iff_sum_addChar`: over a finite ring, `f` is a permutation
  polynomial exactly when `∑ c, ψ (f(c)) = 0` for every nontrivial additive character
  `ψ : R → ℂ`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997: Lemma 7.2, p. 348; Theorem 7.4 and
  Corollary 7.5, p. 349; Theorems 7.6 and 7.7, p. 350.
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
  simpa only [eval₂_id] using
    eval₂_modByMonic_eq_self_of_root (f := RingHom.id K) (p := f) (by rwa [eval₂_id])

/-- Over a finite field `K` with `q` elements, `f` is a permutation polynomial exactly when its
remainder modulo `X ^ q - X` is. -/
@[simp]
theorem isPermutationPolynomial_modByMonic_iff {f : K[X]} :
    IsPermutationPolynomial (f %ₘ (X ^ Nat.card K - X)) ↔ IsPermutationPolynomial f := by
  simp only [isPermutationPolynomial_iff, eval_modByMonic_X_pow_card_sub_X]

end Finite

section Fintype

variable [Fintype K]

/-- The form of `Polynomial.eval_modByMonic_X_pow_card_sub_X` with `Fintype.card K`, the simp
normal form of `Nat.card K` when `K` has a `Fintype` instance. -/
@[simp]
theorem eval_modByMonic_X_pow_fintypeCard_sub_X (f : K[X]) (c : K) :
    (f %ₘ (X ^ Fintype.card K - X)).eval c = f.eval c := by
  simpa only [Nat.card_eq_fintype_card] using eval_modByMonic_X_pow_card_sub_X f c

/-- The form of `Polynomial.isPermutationPolynomial_modByMonic_iff` with `Fintype.card K`, the
simp normal form of `Nat.card K` when `K` has a `Fintype` instance. -/
@[simp]
theorem isPermutationPolynomial_modByMonic_fintypeCard_iff {f : K[X]} :
    IsPermutationPolynomial (f %ₘ (X ^ Fintype.card K - X)) ↔ IsPermutationPolynomial f := by
  simpa only [Nat.card_eq_fintype_card] using isPermutationPolynomial_modByMonic_iff (f := f)

/-- Over a finite field `K` with `q` elements, the sum `∑ c, g(c)` is minus the coefficient of
`X ^ (q - 1)` in the remainder of `g` modulo `X ^ q - X`. -/
theorem sum_eval_eq_neg_coeff_modByMonic (g : K[X]) :
    ∑ c, g.eval c = -(g %ₘ (X ^ Fintype.card K - X)).coeff (Fintype.card K - 1) := by
  have hq := Fintype.one_lt_card (α := K)
  simp_rw [← eval_modByMonic_X_pow_fintypeCard_sub_X g]
  have := natDegree_modByMonic_X_pow_sub_X_lt g (Fintype.one_lt_card (α := K))
  exact TauCeti.FiniteField.sum_eval_of_natDegree_lt (by omega)

/-- Over a finite field `K` with `q` elements, the remainder of `g` modulo `X ^ q - X` has degree
at most `q - 2` exactly when `∑ c, g(c) = 0`. -/
theorem degree_modByMonic_X_pow_card_sub_X_le_iff (g : K[X]) :
    (g %ₘ (X ^ Fintype.card K - X)).degree ≤ (Fintype.card K - 2 : ℕ) ↔ ∑ c, g.eval c = 0 := by
  have hq := Fintype.one_lt_card (α := K)
  have hlt := natDegree_modByMonic_X_pow_sub_X_lt g (Fintype.one_lt_card (α := K))
  rw [sum_eval_eq_neg_coeff_modByMonic, neg_eq_zero, degree_le_iff_coeff_zero]
  refine ⟨fun h ↦ h _ (by exact_mod_cast (by omega : Fintype.card K - 2 < Fintype.card K - 1)),
    fun h m hm ↦ ?_⟩
  have hm' : Fintype.card K - 2 < m := by exact_mod_cast hm
  by_cases hm1 : m = Fintype.card K - 1
  · rwa [hm1]
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Over a finite field `K` with `q` elements, the remainder of `g` modulo `X ^ q - X` has degree
`q - 1` exactly when `∑ c, g(c) ≠ 0`. -/
theorem natDegree_modByMonic_X_pow_card_sub_X_eq_iff (g : K[X]) :
    (g %ₘ (X ^ Fintype.card K - X)).natDegree = Fintype.card K - 1 ↔ ∑ c, g.eval c ≠ 0 := by
  have hq := Fintype.one_lt_card (α := K)
  have hlt := natDegree_modByMonic_X_pow_sub_X_lt g (Fintype.one_lt_card (α := K))
  rw [sum_eval_eq_neg_coeff_modByMonic, neg_ne_zero]
  refine ⟨fun h hc ↦ ?_, fun h ↦ natDegree_eq_of_le_of_coeff_ne_zero (by omega) h⟩
  have hr : g %ₘ (X ^ Fintype.card K - X) ≠ 0 := by
    intro hr
    rw [hr, natDegree_zero] at h
    omega
  exact hr (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h]; exact hc))

end Fintype

section Finite

variable [Finite K]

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
  simp only [Nat.card_eq_fintype_card, natDegree_modByMonic_X_pow_card_sub_X_eq_iff,
    degree_modByMonic_X_pow_card_sub_X_le_iff, eval_pow]
  have : ExpChar K (ringChar K) := ExpChar.prime (CharP.char_is_prime K _)
  rw [isPermutationPolynomial_iff, ← Finite.injective_iff_bijective,
    TauCeti.FiniteField.injective_iff_sum_pow]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, fun t _ ht _ ↦ h0 t (by omega)⟩,
    fun ⟨h1, h0⟩ ↦ ⟨TauCeti.sum_pow_eq_zero_of_not_dvd (ringChar K) h0, h1⟩⟩

/-- **Hermite's criterion**: over a finite field `K` with `q` elements and characteristic `p`,
`f` is a permutation polynomial exactly when `f` has exactly one root in `K`, and for
`1 ≤ t ≤ q - 2` with `p ∤ t` the remainder of `f ^ t` modulo `X ^ q - X` has degree at most
`q - 2`. -/
theorem isPermutationPolynomial_iff_hermite {f : K[X]} :
    IsPermutationPolynomial f ↔
      (∃! c : K, f.eval c = 0) ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ Nat.card K - 2 → ¬ ringChar K ∣ t →
          ((f ^ t) %ₘ (X ^ Nat.card K - X)).degree ≤ (Nat.card K - 2 : ℕ) := by
  refine ⟨fun hf ↦ ⟨(isPermutationPolynomial_iff.1 hf).existsUnique 0,
    (isPermutationPolynomial_iff_natDegree_pow_modByMonic.1 hf).2⟩,
    fun ⟨⟨c₀, hc₀, huniq⟩, hD⟩ ↦ isPermutationPolynomial_iff_natDegree_pow_modByMonic.2 ⟨?_, hD⟩⟩
  classical
  have := Fintype.ofFinite K
  have hq := Fintype.one_lt_card (α := K)
  have h : ∀ c, f.eval c ^ (Fintype.card K - 1) = 1 - if c = c₀ then 1 else 0 := by
    intro c
    split_ifs with hc
    · rw [hc, hc₀, zero_pow (by omega), sub_self]
    · rw [FiniteField.pow_card_sub_one_eq_one _ fun h' ↦ hc (huniq c h'), sub_zero]
  simp only [Nat.card_eq_fintype_card, natDegree_modByMonic_X_pow_card_sub_X_eq_iff, eval_pow, h]
  simp [Finset.sum_sub_distrib]

/-- Over a finite field `K` with `q` elements, a polynomial `f` whose degree `d > 1` divides
`q - 1` is not a permutation polynomial (Lidl and Niederreiter, Corollary 7.5). -/
theorem not_isPermutationPolynomial_of_natDegree_dvd_card_sub_one {f : K[X]}
    (hd : 1 < f.natDegree) (hdvd : f.natDegree ∣ Nat.card K - 1) :
    ¬ IsPermutationPolynomial f := by
  have := Fintype.ofFinite K
  have hq := Fintype.one_lt_card (α := K)
  obtain ⟨t, ht⟩ := hdvd
  rw [Nat.card_eq_fintype_card] at ht
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have htlt : t < f.natDegree * t := lt_mul_left ht0 hd
  have hdeg : (f ^ t).natDegree = Fintype.card K - 1 := by rw [natDegree_pow, ht, mul_comm]
  intro hf
  have hS : ∑ c, f.eval c ^ t = 0 :=
    (TauCeti.FiniteField.injective_iff_sum_pow.1 (isPermutationPolynomial_iff.1 hf).injective).1
      t (by omega)
  simp_rw [← eval_pow] at hS
  rw [TauCeti.FiniteField.sum_eval_of_natDegree_lt (by omega), neg_eq_zero, ← hdeg,
    coeff_natDegree, leadingCoeff_eq_zero] at hS
  exact pow_ne_zero t (ne_zero_of_natDegree_gt hd) hS

end Finite

/-- **The criterion by additive characters**: over a finite ring `R`, in particular over a finite
field, `f` is a permutation polynomial exactly when `∑ c, ψ (f(c)) = 0` for every nontrivial
additive character `ψ : R → ℂ` (Lidl and Niederreiter, Theorem 7.7). -/
theorem isPermutationPolynomial_iff_sum_addChar {R : Type*} [Ring R] [Finite R] {f : R[X]} :
    IsPermutationPolynomial f ↔ ∀ ψ : AddChar R ℂ, ψ ≠ 1 → ∑ᶠ c, ψ (f.eval c) = 0 := by
  have := Fintype.ofFinite R
  simp only [isPermutationPolynomial_iff, finsum_eq_sum_of_fintype]
  exact TauCeti.bijective_iff_forall_sum_addChar_eq_zero _

end Polynomial
