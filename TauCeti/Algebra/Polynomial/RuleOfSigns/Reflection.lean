/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Algebra.Polynomial.CompNegX
public import TauCeti.Basic.Sign.Basic

/-!
# Sign variations of `f(x)` and `f(-x)`

For a polynomial `f` over an ordered ring, the sign variations `Var(f)` of its coefficients and
the sign variations `Var(f(-x))` of the coefficients of `f(-x)` together with the multiplicity
`ord₀ f` of the root `0` never exceed the degree:
`Var(f(x)) + Var(f(-x)) + ord₀ f ≤ deg f`
(`Polynomial.signVariations_add_signVariations_comp_neg_X_add_natTrailingDegree_le`).
Two consecutive nonzero coefficients `aᵢ`, `aⱼ` with `i < j` carry a variation in exactly one of
`f(x)`, `f(-x)` when `j - i` is odd, and in both or neither when `j - i` is even, so they
contribute at most `j - i`; the gaps sum to `deg f - ord₀ f`.

Over an ordered domain, Descartes' inequality (`Polynomial.roots_countP_pos_le_signVariations`)
applied to `f(x)` and `f(-x)` meets this bound when `f` has `deg f` roots counted with
multiplicity, so for such `f` the sign variations count the positive roots exactly
(`Polynomial.signVariations_eq_countP_pos_of_card_roots_eq_natDegree`).

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, Chapter 5, §4,
  pp. 198–199, and Proposition 5.7.
* Prior formalization: B. J. Braams, [lean-POLY](https://github.com/bjbraams/lean-POLY),
  commit `41d413c`, `POLY/RealRoots/Descartes.lean` (the reflection bound and its equality case).
-/

public section

namespace Polynomial

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Two nonzero coefficients in degrees `m < n` carry at most `n - m` sign variations in `f(x)` and
`f(-x)` together. -/
private lemma ite_add_ite_le_sub {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hmn : m < n) :
    ((if SignType.sign a = -SignType.sign b then 1 else 0) +
      if SignType.sign ((-1) ^ n * a) = -SignType.sign ((-1) ^ m * b) then 1 else 0) ≤ n - m := by
  rw [sign_neg_one_pow_mul, sign_neg_one_pow_mul]
  have ha' : SignType.sign a ≠ 0 := sign_ne_zero.mpr ha
  have hb' : SignType.sign b ≠ 0 := sign_ne_zero.mpr hb
  generalize SignType.sign a = s at ha'
  generalize SignType.sign b = t at hb'
  rcases n.even_or_odd with hn | hn <;> rcases m.even_or_odd with hm | hm <;>
    simp only [hn.neg_one_pow, hm.neg_one_pow, one_mul, neg_one_mul] <;>
    simp only [Nat.even_iff, Nat.odd_iff] at hn hm <;>
    cases s <;> cases t <;> simp_all <;> omega

/-- **Reflection bound** for sign variations: `Var(f(x)) + Var(f(-x)) + ord₀ f ≤ deg f`, where the
multiplicity `ord₀ f` of the root `0` is `f.natTrailingDegree`.

This is Mignotte, *Mathematics for Computer Algebra*, Chapter 5, §4, pp. 198–199, there for
`f(0) ≠ 0`. -/
theorem signVariations_add_signVariations_comp_neg_X_add_natTrailingDegree_le (f : R[X]) :
    f.signVariations + (f.comp (-X)).signVariations + f.natTrailingDegree ≤ f.natDegree := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  subst hn
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [signVariations_eq_eraseLead_add_ite hf,
    signVariations_eq_eraseLead_add_ite (comp_neg_X_eq_zero_iff.not.mpr hf),
    eraseLead_comp_neg_X, comp_neg_X_leadingCoeff_eq, comp_neg_X_leadingCoeff_eq]
  rcases eq_or_ne f.eraseLead 0 with hg | hg
  · simpa [hf, hg, sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)] using
      f.natTrailingDegree_le_natDegree
  have hlt : f.eraseLead.natDegree < f.natDegree :=
    f.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right hg
  -- The trailing coefficient of `f.eraseLead` sits below the degree of `f`, so it is a
  -- coefficient of `f` as well.
  have htd : f.natTrailingDegree ≤ f.eraseLead.natTrailingDegree := by
    refine natTrailingDegree_le_of_ne_zero ?_
    rw [← eraseLead_coeff_of_ne _ (f.eraseLead.natTrailingDegree_le_natDegree.trans_lt hlt).ne]
    exact mt trailingCoeff_eq_zero.mp hg
  have := ih _ hlt f.eraseLead rfl
  have := ite_add_ite_le_sub (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg) hlt
  omega

end OrderedRing

section StrictOrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Descartes' rule is exact for split polynomials**: if `f` has `deg f` roots counted with
multiplicity, then its sign variations count its positive roots.

This is Mignotte, *Mathematics for Computer Algebra*, Proposition 5.7, there for real polynomials
all of whose roots are real and nonzero. -/
theorem signVariations_eq_countP_pos_of_card_roots_eq_natDegree {f : R[X]}
    (h : f.roots.card = f.natDegree) : f.signVariations = f.roots.countP (0 < ·) := by
  classical
  -- Split the roots into positive, negative and zero ones.
  have hsplit :
      f.roots.card = f.roots.countP (0 < ·) + f.roots.countP (· < 0) + f.roots.count 0 := by
    rw [Multiset.card_eq_countP_add_countP (0 < ·), add_assoc,
      Multiset.countP_eq_countP_filter_add _ (fun x ↦ ¬0 < x) (· < 0), Multiset.countP_filter,
      Multiset.countP_filter, Multiset.count_eq_card_filter_eq, ← Multiset.countP_eq_card_filter]
    congr 2 <;> exact Multiset.countP_congr rfl fun x _ ↦ by grind
  have hneg : f.roots.countP (· < 0) ≤ (f.comp (-X)).signVariations := by
    refine le_of_eq_of_le ?_ (roots_countP_pos_le_signVariations _)
    rw [roots_comp_neg_X, Multiset.countP_map]
    simp [Multiset.countP_eq_card_filter]
  have hzero : f.roots.count 0 = f.natTrailingDegree := by
    rw [count_roots, rootMultiplicity_eq_natTrailingDegree']
  have := roots_countP_pos_le_signVariations f
  have := signVariations_add_signVariations_comp_neg_X_add_natTrailingDegree_le f
  omega

end StrictOrderedCommRing

end Polynomial
