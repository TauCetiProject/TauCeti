/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.TameReciprocity.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Norm
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Weil reciprocity for the tame symbol: functions with disjoint divisors

Let `K / k` be an algebraic function field and `f, g ∈ Kˣ` such that at every place one of `f`
and `g` is a unit. This file proves **Weil reciprocity for the tame symbol** for such `f` and `g`,

`∏_P N_{k(P)/k} (tameValue P f g) = 1`.

For `g` transcendental over `k`, `K` is a finite extension of the rational function field
`k(g) = k(X)`, with `X ↦ g` (`TauCeti.ratFuncAlgebraOfTranscendental`). Grouping the places of
`K` by the place `Q` of `k(X)` below them, the projection formula for tame values
`TauCeti.Place.normUnits_tameValue_normUnits` collapses each group to the single factor
`N_{k(Q)/k} (tameValue Q (N_{K/k(X)} f) X)`: this is where disjointness is used, since above each
`Q` one of `f` and `g` must be a unit. The product of these factors over the places of `k(X)` is
`1` by Weil reciprocity on the rational function field
(`TauCeti.Place.finprod_normUnits_tameValue_ratFunc`). If `g` is algebraic over `k` and `f` is
not, the same argument applies to `g` and `f`, swapped; if both are algebraic, every factor is `1`.

The classical form of the theorem, `f(div g) = g(div f)`, is
`TauCeti.Divisor.eval_principal_comm`.

## Main results

* `TauCeti.Place.finprod_normUnits_tameValue_eq_one_of_disjoint`: Weil reciprocity for the tame
  symbol when one of the two functions is a unit at each place.

## References

* C. Weibel, *The K-book*, Weil Reciprocity Formula III.6.5.3.
* J. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Exercise 2.11.
-/

public section

namespace TauCeti.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Weil reciprocity for disjoint divisors when the second function is transcendental: the
product is taken through the norm to `k(X)`, `X ↦ g`, place by place of `k(X)`. -/
private theorem finprod_normUnits_tameValue_eq_one_of_transcendental (hK : IsFunctionField k K)
    {f g : Kˣ} (hg : Transcendental k (g : K))
    (h : ∀ P : Place k K, P.ord (f : K) = 0 ∨ P.ord (g : K) = 0) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g) = 1 := by
  let _ := ratFuncAlgebraOfTranscendental hg
  have := isScalarTower_ratFuncAlgebraOfTranscendental hg
  have := hK.finiteDimensional_adjoin hg
  have : FiniteDimensional (RatFunc k) K := finiteDimensional_ratFuncAlgebraOfTranscendental hg
  let X : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hX : Units.map (algebraMap (RatFunc k) K : RatFunc k →* K) X = g := Units.ext (by simp [X])
  -- group the places of `K` by the place of `k(X)` below them
  rw [← finprod_fiberwise (fun P : Place k K ↦ P.restrict k (RatFunc k)) _
      (finite_mulSupport_normUnits_tameValue hK f g),
    ← finprod_normUnits_tameValue_ratFunc (Algebra.normUnits (RatFunc k) f) X]
  refine finprod_congr fun Q ↦ ?_
  have hfin := finite_setOf_restrict_eq (k' := k) (F' := K) k (RatFunc k) Q
  rw [normUnits_tameValue_normUnits (IsFunctionField.ratFunc k) Q (s := hfin.toFinset)
      (fun P ↦ hfin.mem_toFinset) f X (fun P _ ↦ hX ▸ h P), hX]
  exact (finprod_set_coe_eq_finprod_mem
    (f := fun P : Place k K ↦ Algebra.normUnits k (P.tameValue f g)) _).trans
    (finprod_mem_eq_finite_toFinset_prod _ hfin)

/-- **Weil reciprocity for the tame symbol, disjoint case** (Weibel, *K-book*, III.6.5.3): on an
algebraic function field `K / k`, if `f, g ∈ Kˣ` are such that at every place one of them is a
unit, then `∏_P N_{k(P)/k} (tameValue P f g) = 1`. Only finitely many factors differ from `1`
(`TauCeti.Place.finite_mulSupport_normUnits_tameValue`). -/
theorem finprod_normUnits_tameValue_eq_one_of_disjoint (hK : IsFunctionField k K) {f g : Kˣ}
    (h : ∀ P : Place k K, P.ord (f : K) = 0 ∨ P.ord (g : K) = 0) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g) = 1 := by
  by_cases hg : Transcendental k (g : K)
  · exact finprod_normUnits_tameValue_eq_one_of_transcendental hK hg h
  by_cases hf : Transcendental k (f : K)
  · rw [← inv_inj, ← finprod_normUnits_tameValue_swap, inv_one,
      finprod_normUnits_tameValue_eq_one_of_transcendental hK hf fun P ↦ (h P).symm]
  -- two constants: every tame value is `1`
  refine finprod_eq_one_of_forall_eq_one fun P ↦ ?_
  rw [tameValue_of_ord_eq_zero P (P.ord_eq_zero_of_isAlgebraic (not_not.1 hf))
    (P.ord_eq_zero_of_isAlgebraic (not_not.1 hg)), map_one]

end TauCeti.Place
