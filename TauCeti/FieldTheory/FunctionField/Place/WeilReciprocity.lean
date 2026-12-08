/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.TameValue
public import TauCeti.RingTheory.Norm.Units

/-!
# The product of the normed tame values of two functions

Let `K / k` be an algebraic function field and `f, g ∈ Kˣ`. **Weil reciprocity for the tame
symbol** is the identity

`∏_P N_{k(P)/k} (tameValue P f g) = 1`,

the product running over all places `P` of `K / k`, with `N_{k(P)/k}` the field norm of the
residue field (`TauCeti.Algebra.normUnits`). This file proves the properties of the left-hand side
that hold on every algebraic function field: only finitely many factors differ from `1`, it is
multiplicative in each of `f` and `g`, and it inverts when they are swapped. It also proves the
identity in two cases.
Against a constant `c ∈ kˣ` the local factor at `P` is `c ^ (deg P · ord_P g)`, so the product
is `c ^ deg (div g)`, which is `1` by the product formula `TauCeti.Divisor.degree_principal`. For
`f = g` the tame value `(-1) ^ ord_P f` is the tame value of `-1` and `f`, a case of the first.

On the rational function field `k(x)` these reduce the identity to the constants and the monic
irreducible polynomials, which generate `k(x)ˣ`; it is proved there as
`TauCeti.Place.finprod_normUnits_tameValue_ratFunc`.

## Main results

* `TauCeti.Place.normResidueOrOne_tameUnit`: the local factor written with the tame unit
  `Valuation.tameUnit` of the valuation of `P` and `TauCeti.Place.normResidueOrOne` is the norm of
  the tame value.
* `TauCeti.Place.finite_mulSupport_normUnits_tameValue`: only finitely many factors differ from
  `1`.
* `TauCeti.Place.finprod_normUnits_tameValue_mul_left`,
  `TauCeti.Place.finprod_normUnits_tameValue_mul_right` and
  `TauCeti.Place.finprod_normUnits_tameValue_swap`: the product is bimultiplicative and inverts
  when the two functions are swapped.
* `TauCeti.Place.finprod_normUnits_tameValue_algebraMap_left`: reciprocity against a constant.
* `TauCeti.Place.finprod_normUnits_tameValue_self`: reciprocity for `f = g`.

## References

* C. Weibel, *The K-book*, Weil Reciprocity Formula III.6.5.3 and V.6.12.1.
-/

public section

namespace TauCeti.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The norm of the tame value of `f` and `g` at `P` is the local factor of the tame unit
`Valuation.tameUnit` of the valuation of `P`, a function of order zero at `P`. -/
theorem normResidueOrOne_tameUnit (P : Place k K) (f g : Kˣ) :
    P.normResidueOrOne (P.valuation.tameUnit f g) = Algebra.normUnits k (P.tameValue f g) := by
  rw [normResidueOrOne_of_ord_eq_zero
    (by rw [← ord_valuation]; exact Valuation.ord_tameUnit _ f g)]
  ext
  rw [coe_normResidue, Algebra.coe_normUnits, residueUnit_eq_map_unitGroupToResidueFieldUnits,
    tameValue_def, Valuation.tameSymbol_def]

/-- **The normed tame values have finite support**: at every place where `f` and `g` both have
order zero the tame value is `1`, and on an algebraic function field there are only finitely many
other places. -/
theorem finite_mulSupport_normUnits_tameValue (hK : IsFunctionField k K) (f g : Kˣ) :
    (Function.mulSupport fun P : Place k K ↦ Algebra.normUnits k (P.tameValue f g)).Finite := by
  refine ((finite_setOf_ord_ne_zero hK (f : K)).union
    (finite_setOf_ord_ne_zero hK (g : K))).subset fun P hP ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact Function.mem_mulSupport.1 hP (by rw [tameValue_of_ord_eq_zero P h.1 h.2, map_one])

/-- The product of the normed tame values is multiplicative in the first function. -/
theorem finprod_normUnits_tameValue_mul_left (hK : IsFunctionField k K) (f₁ f₂ g : Kˣ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue (f₁ * f₂) g) =
      (∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f₁ g)) *
        ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f₂ g) := by
  simp only [tameValue_mul_left, map_mul]
  exact finprod_mul_distrib (finite_mulSupport_normUnits_tameValue hK f₁ g)
    (finite_mulSupport_normUnits_tameValue hK f₂ g)

/-- The product of the normed tame values is multiplicative in the second function. -/
theorem finprod_normUnits_tameValue_mul_right (hK : IsFunctionField k K) (f g₁ g₂ : Kˣ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f (g₁ * g₂)) =
      (∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g₁)) *
        ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g₂) := by
  simp only [tameValue_mul_right, map_mul]
  exact finprod_mul_distrib (finite_mulSupport_normUnits_tameValue hK f g₁)
    (finite_mulSupport_normUnits_tameValue hK f g₂)

/-- Swapping the two functions inverts the product of the normed tame values. -/
theorem finprod_normUnits_tameValue_swap (f g : Kˣ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue g f) =
      (∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f g))⁻¹ := by
  rw [← finprod_inv_distrib]
  exact finprod_congr fun P ↦ by rw [P.tameValue_swap f g, map_inv]

/-- **Weil reciprocity against a constant.** For `c ∈ kˣ` the tame value of `c` and `g` at `P` is
`c ^ ord_P g`, whose norm is `c ^ (deg P · ord_P g)`, so the product of the normed tame values is
`c ^ deg (div g) = 1` by the product formula. -/
theorem finprod_normUnits_tameValue_algebraMap_left (hK : IsFunctionField k K) (c : kˣ)
    (g : Kˣ) :
    ∏ᶠ P : Place k K,
      Algebra.normUnits k (P.tameValue (Units.map (algebraMap k K : k →* K) c) g) = 1 := by
  set D := Divisor.principal hK g
  have hfactor (P : Place k K) :
      Algebra.normUnits k (P.tameValue (Units.map (algebraMap k K : k →* K) c) g) =
        c ^ (D P * P.degree) := by
    rw [tameValue_map_algebraMap_left, map_zpow, Algebra.normUnits_unitsMap_algebraMap,
      ← degree_eq_finrank, ← zpow_natCast, ← zpow_mul, mul_comm]
    congr 2
    exact (Divisor.coeff_principal hK g P).symm
  have hsum (s : Finset (Place k K)) (a : Place k K → ℤ) :
      c ^ (∑ P ∈ s, a P) = ∏ P ∈ s, c ^ a P := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons P s hP ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
  rw [finprod_congr hfactor, finprod_eq_prod_of_mulSupport_subset _ (s := D.support)
      fun P hP ↦ Finsupp.mem_support_iff.2 fun h ↦ Function.mem_mulSupport.1 hP (by simp [h]),
    ← hsum, ← Divisor.degree_eq_sum_support, Divisor.degree_principal, zpow_zero]

/-- **Weil reciprocity for a function and itself.** The tame value of `f` and `f` at `P` is
`(-1) ^ ord_P f`, the tame value of the constant `-1` and `f`. -/
theorem finprod_normUnits_tameValue_self (hK : IsFunctionField k K) (f : Kˣ) :
    ∏ᶠ P : Place k K, Algebra.normUnits k (P.tameValue f f) = 1 := by
  have h (P : Place k K) :
      P.tameValue f f = P.tameValue (Units.map (algebraMap k K : k →* K) (-1)) f := by
    rw [tameValue_self, Units.map_neg_one, tameValue_neg_one_left]
  simp_rw [h]
  exact finprod_normUnits_tameValue_algebraMap_left hK (-1) f

end TauCeti.Place
