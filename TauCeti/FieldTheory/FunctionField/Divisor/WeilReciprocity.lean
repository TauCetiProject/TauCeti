/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Eval
public import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.Disjoint

/-!
# Weil reciprocity for functions with disjoint divisors

For nonzero functions `f` and `g` on an algebraic function field `K / k` whose divisors have
disjoint supports, **Weil reciprocity** is the identity

`f(div g) = g(div f)`,

where `f(D) = ∏_P N_{k(P)/k}(f(P)) ^ (coeff D P)` is the evaluation of a function on a divisor
(`TauCeti.Divisor.eval`).

It is the disjoint case of Weil reciprocity for the tame symbol,
`TauCeti.Place.finprod_normUnits_tameValue_eq_one_of_disjoint`: where `f` is a unit the tame value
of `f` and `g` is `f(P) ^ ord_P g`, and where `g` is a unit it is `g(P) ^ (-ord_P f)`, so that the
product of the normed tame values over all places is `f(div g) / g(div f)`.

## Main results

* `TauCeti.Divisor.normResidueOrOne_div_eq_eval_inv` expresses a ratio of residue norms
  as the inverse evaluation of a coordinate on a divisor.
* `TauCeti.Divisor.eval_principal_comm`: **Weil reciprocity**, `f(div g) = g(div f)` whenever
  `div f` and `div g` have disjoint supports.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Exercise 2.11.
* C. Weibel, *The K-book*, Weil Reciprocity Formula III.6.5.3.
-/

public section

namespace TauCeti

open AlgebraicGeometry

namespace Divisor

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Weil reciprocity** (Silverman, Exercise 2.11): on an algebraic function field `K / k`, if
`f` and `g` are nonzero functions whose divisors have disjoint supports, then
`f(div g) = g(div f)`.

At each place one of `f` and `g` is a unit, and the normed tame value there is the quotient of
the local factors of `f(div g)` and `g(div f)`; their product over all places is `1` by
`TauCeti.Place.finprod_normUnits_tameValue_eq_one_of_disjoint`. -/
theorem eval_principal_comm (hK : IsFunctionField k K) {f g : Kˣ}
    (h : Disjoint (principal hK f).support (principal hK g).support) :
    eval (principal hK g) f = eval (principal hK f) g := by
  have h' (P : Place k K) : P.ord (f : K) = 0 ∨ P.ord (g : K) = 0 := by
    by_contra! hP
    exact Finset.disjoint_left.1 h ((mem_support_principal_iff hK).2 hP.1)
      ((mem_support_principal_iff hK).2 hP.2)
  -- the normed tame value at `P` is the quotient of the two local factors
  have hloc (P : Place k K) : Algebra.normUnits k (P.tameValue f g) =
      P.normResidueOrOne f ^ (principal hK g).coeff P /
        P.normResidueOrOne g ^ (principal hK f).coeff P := by
    rw [coeff_principal, coeff_principal]
    rcases h' P with hf | hg
    · rw [P.tameValue_of_ord_eq_zero_left hf, map_zpow,
        Place.normUnits_residueUnit_eq_normResidueOrOne, hf, zpow_zero, div_one]
    · rw [P.tameValue_of_ord_eq_zero_right _ hg, map_zpow,
        Place.normUnits_residueUnit_eq_normResidueOrOne, hg, zpow_zero, one_div, zpow_neg]
  have hfin (D : Divisor k K) (u : Kˣ) :
      (Function.mulSupport fun P : Place k K ↦ P.normResidueOrOne u ^ D.coeff P).Finite :=
    D.support.finite_toSet.subset (mulSupport_normResidueOrOne_zpow_coeff_subset D u)
  have := Place.finprod_normUnits_tameValue_eq_one_of_disjoint hK h'
  rw [finprod_congr hloc, finprod_div_distrib (hfin _ _) (hfin _ _), div_eq_one] at this
  rwa [eval_eq_finprod, eval_eq_finprod]

variable {F : Type*} [Field F] [Algebra k F] (hF : IsFunctionField k F)
  {D : Divisor k F} {P Q : Place k F}

/-- The ratio of endpoint values of a trivialization with divisor `-D` is the inverse
evaluation of the coordinate on `D`. The two places may have higher degree, in which
case their values are taken with residue norms. -/
theorem normResidueOrOne_div_eq_eval_inv {t f : Fˣ}
    (ht : principal hF t = WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
    (hf : principal hF f = -D) (hu : IsUnitAtSupport D t) :
    P.normResidueOrOne f / Q.normResidueOrOne f = (eval D t)⁻¹ := by
  have hd : Disjoint (principal hF t).support (principal hF f).support := by
    rw [hf]
    exact ((isUnitAtSupport_iff_disjoint hF _ t).mp (isUnitAtSupport_neg_iff.mpr hu)).symm
  have he := eval_principal_comm hF hd
  rw [ht, hf, eval_neg, eval_sub, eval_ofPoint, eval_ofPoint] at he
  exact he.symm

end Divisor

end TauCeti
