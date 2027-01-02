/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Finite
public import TauCeti.FieldTheory.FunctionField.Automorphism.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.Differential.Weierstrass.Count

/-!
# Automorphism groups of non-hyperelliptic function fields of genus at least two

Let `k` be an algebraically closed field and `F / k` a function field of genus `g ≥ 2` with exact
constants, such that the Weierstrass gaps at every place are pairwise distinct in `k`; in
characteristic zero the last condition always holds, as `fun _ ↦ Nat.cast_injective.injOn`. If `F`
is not hyperelliptic, it has at least `2g + 3` Weierstrass points
(`TauCeti.two_mul_genus_add_three_le_ncard_setOf_weierstrassWeight_ne_zero`). Automorphisms
preserve Weierstrass weights, so they permute this finite set of rational places, and an
automorphism fixing all of them is the identity by rigidity. Hence `Aut(F / k)` embeds in the
symmetric group of the Weierstrass points, of order at most `(g³ - g)!`.

Finiteness of `Aut(F / k)` in genus at least two, without the hypotheses on the gaps and on
hyperellipticity, is Rosenlicht's theorem `TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`.

## Main results

* `TauCeti.finite_algEquiv_of_not_isHyperellipticFunctionField` and
  `TauCeti.card_algEquiv_le_factorial_of_not_isHyperellipticFunctionField`: the automorphism group
  of a non-hyperelliptic function field of genus `g ≥ 2` is finite, of order at most `(g³ - g)!`.

## References

* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  Chapter 9.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section V.1, for
  the Weierstrass-point proof of finiteness.
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]

/-- **The automorphism group of a non-hyperelliptic function field of genus `g ≥ 2` is finite**,
over an algebraically closed field, if the gaps at every place are pairwise distinct in `k`: it
permutes the at least `2g + 3` Weierstrass points, and an automorphism fixing them all is the
identity. -/
theorem finite_algEquiv_of_not_isHyperellipticFunctionField (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hgaps : ∀ P : Place k F, Set.InjOn (Nat.cast : ℕ → k) P.weierstrassGaps)
    (hg : 2 ≤ genus k F) (hhyp : ¬ IsHyperellipticFunctionField k F) :
    Finite (F ≃ₐ[k] F) := by
  have hfin := Place.finite_setOf_weierstrassWeight_ne_zero hF hex hgaps
  refine finite_algEquiv_of_invariant_rational_places hF hex hfin.toFinset
    (fun σ P hP ↦ by simpa using hP)
    (fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ?_
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact two_mul_genus_add_three_le_ncard_setOf_weierstrassWeight_ne_zero hF hex hgaps hg hhyp

/-- **The automorphism group of a non-hyperelliptic function field of genus `g ≥ 2` has order at
most `(g³ - g)!`**, over an algebraically closed field, if the gaps at every place are pairwise
distinct in `k`: it embeds in the symmetric group of the at most `g³ - g` Weierstrass points. -/
theorem card_algEquiv_le_factorial_of_not_isHyperellipticFunctionField (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F)
    (hgaps : ∀ P : Place k F, Set.InjOn (Nat.cast : ℕ → k) P.weierstrassGaps)
    (hg : 2 ≤ genus k F) (hhyp : ¬ IsHyperellipticFunctionField k F) :
    Nat.card (F ≃ₐ[k] F) ≤ (genus k F ^ 3 - genus k F).factorial := by
  have hfin := Place.finite_setOf_weierstrassWeight_ne_zero hF hex hgaps
  have hcard := two_mul_genus_add_three_le_ncard_setOf_weierstrassWeight_ne_zero hF hex hgaps hg
    hhyp
  have hle := ncard_setOf_weierstrassWeight_ne_zero_le_genus_pow_three_sub_genus hF hex hgaps
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard hle
  exact (card_algEquiv_le_factorial_of_invariant_rational_places hF hex hfin.toFinset
    (fun σ P hP ↦ by simpa using hP)
    (fun P _ ↦ P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hcard).trans
    (Nat.factorial_le hle)

end TauCeti
