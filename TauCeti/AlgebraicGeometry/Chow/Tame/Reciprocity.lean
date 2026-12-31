/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Tame.Divisor
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Center
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.Reciprocity

/-!
# Tame reciprocity on a normal scheme

Let `X` be a normal integral scheme locally of finite type over a field and `x`, `y` nonzero
rational functions on `X`. At a point `w` of codimension one, the function
`y ^ ord_w(x) / x ^ ord_w(y)` has order zero, so it restricts to a nonzero rational function on the
closure `W` of `w`; up to a sign this is the inverse of the tame symbol of `x` and `y` at `w`. The
divisors of these restrictions, pushed forward to `X`, add up to zero.

The statement is local. At a point `z` of codimension two, the points of codimension one
specializing to `z` are the height-one primes of the normal local ring `𝒪_{X,z}`, and the
coefficients at `z` of the divisors are the negatives of the orders at the closed point of the tame
symbols, whose sum is zero by tame reciprocity for two-dimensional local domains.

## Main declarations

* `Chow.coheight_eq_one_and_coheight_eq_two_of_tameDivisor_apply_ne_zero`: the tame divisors are
  supported in codimension two;
* `Chow.finsum_tameDivisor_apply_eq_zero`: tame reciprocity, `Σ_w tameDivisor x y w = 0`, for the
  tame divisors `TauCeti.AlgebraicGeometry.Chow.tameDivisor`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., §2.4.
* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011.
* [The Stacks Project, Tag 0EAX](https://stacks.math.columbia.edu/tag/0EAX).
-/

public section

open AlgebraicGeometry Order Topology TopologicalSpace CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped WithZero

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

namespace Chow

variable (x y : X.functionFieldˣ)

section Field

variable (κ : Type u) [Field κ] [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

variable {x y} in
include κ in
/-- The tame divisor at `w` vanishes unless `w` has codimension one, and it is supported in
codimension two. -/
theorem coheight_eq_one_and_coheight_eq_two_of_tameDivisor_apply_ne_zero {w z : X}
    (h : tameDivisor x y w z ≠ 0) :
    coheight w = 1 ∧ coheight z = 2 := by
  have hw : coheight w = 1 := by
    by_contra hw
    exact h (by rw [tameDivisor_eq_zero_of_coheight_ne_one x y hw,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply])
  obtain ⟨z, rfl⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff w z).mpr
    (specializes_iff_mem_closure.mpr (support_tameDivisor_subset x y w h))
  rw [tameDivisor_def, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    AlgebraicCycle.div_apply] at h
  rw [← coheight_add_coheight_eq_coheight_subschemeι_vanishingIdeal_closure_singleton κ,
    Scheme.coheight_eq_one_of_ord_ne_zero h, hw]
  exact ⟨rfl, one_add_one_eq_two⟩

include κ in
/-- At a point `w` of codimension one specializing to a point `z` of codimension two, the tame unit
and the tame quotient are fractions of germs at `z`, and the coefficient at `z` of the tame divisor
is computed by these fractions. The minus sign is there because the tame quotient is the inverse of
the tame unit, up to a sign. -/
private lemma exists_tameUnit_eq_div {w z : X} (h : w ⤳ z)
    (hw : coheight w = 1) (hz : coheight z = 2) [IsDiscreteValuationRing (X.presheaf.stalk w)]
    {P : Ideal (X.presheaf.stalk z)} (hP : (IsLocalRing.maximalIdeal (X.presheaf.stalk w)).comap
      (X.presheaf.stalkSpecializes h).hom = P) :
    ∃ a b : X.presheaf.stalk z, a ∉ P ∧ b ∉ P ∧
      (((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk w)).valuation
        X.functionField).tameUnit x y : X.functionField) =
          algebraMap _ X.functionField a / algebraMap _ _ b ∧
      tameDivisor x y w z =
        -(((Ring.ord (X.presheaf.stalk z ⧸ P) (Ideal.Quotient.mk P a)).toNat : ℤ) -
          (Ring.ord (X.presheaf.stalk z ⧸ P) (Ideal.Quotient.mk P b)).toNat) := by
  obtain ⟨b, a, hb, ha, hab⟩ :=
    Scheme.exists_eq_div_of_ord_eq_zero h hP (Scheme.ord_tameQuotient x y w)
  obtain ⟨w', hw'⟩ := (mem_range_subschemeι_vanishingIdeal_closure_singleton_iff w z).mpr h
  have hw1 : coheight w' = 1 :=
    coheight_eq_of_coheight_subschemeι_vanishingIdeal_closure_singleton_eq_add_one κ hw
      (by rw [hw', hz, one_add_one_eq_two])
  have hdiv := Scheme.Hom.ord_restrictFunction_eq_sub
    (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι h
    (subschemeι_genericPoint_vanishingIdeal_closure_singleton w) hw'
    (Scheme.Hom.stalkMap_surjective _ w') hw1 hP hb ha hab
  rw [← AlgebraicCycle.div_apply, ← AlgebraicCycle.map_height_apply_of_isClosedImmersion
    (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι, hw', ← tameDivisor_def] at hdiv
  have hunit : (((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk w)).valuation
        X.functionField).tameUnit x y : X.functionField) =
      (-1) ^ (X.ord (x : X.functionField) w * X.ord (y : X.functionField) w) *
        (algebraMap _ X.functionField a / algebraMap _ _ b) := by
    have hq : algebraMap _ X.functionField a / algebraMap _ _ b =
        ((Scheme.tameQuotient x y w)⁻¹ : X.functionFieldˣ) := by
      rw [Units.val_inv_eq_inv_val, hab, inv_div]
    rw [hq, Scheme.tameQuotient_def, Valuation.tameUnit_def]
    simp only [Scheme.ord_valuation_maximalIdeal_stalk]
    simp [div_eq_mul_inv, mul_assoc]
  rcases Int.even_or_odd (X.ord (x : X.functionField) w * X.ord (y : X.functionField) w)
    with hs | hs
  · rw [hs.neg_one_zpow, one_mul] at hunit
    exact ⟨a, b, ha, hb, hunit, by rw [hdiv, neg_sub]⟩
  · rw [hs.neg_one_zpow, neg_one_mul, ← neg_div, ← map_neg] at hunit
    exact ⟨-a, b, mt neg_mem_iff.mp ha, hb, hunit, by rw [hdiv, map_neg, Ring.ord_neg, neg_sub]⟩

include κ in
/-- **Tame reciprocity on a normal scheme.** Let `x` and `y` be nonzero rational functions on a
normal integral scheme locally of finite type over a field. The divisors of the restrictions of
`y ^ ord_w(x) / x ^ ord_w(y)` to the closures of the points `w` of codimension one add up to
zero. -/
theorem finsum_tameDivisor_apply_eq_zero [IsNormalScheme X] (z : X) :
    ∑ᶠ w, tameDivisor x y w z = 0 := by
  by_cases hz : coheight z = 2
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
    by_contra h
    exact hz (coheight_eq_one_and_coheight_eq_two_of_tameDivisor_apply_ne_zero κ h).2
  have : Ring.KrullDimLE 2 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  let p (q : {q : PrimeSpectrum (X.presheaf.stalk z) // q.asIdeal.height = 1}) : X :=
    X.fromSpecStalk z q.val
  have hp (q) : p q ⤳ z := Scheme.range_fromSpecStalk.subset ⟨q.val, rfl⟩
  have hp1 (q) : coheight (p q) = 1 := (X.coheight_fromSpecStalk z q.val).trans q.property
  have hq (q) : (IsLocalRing.maximalIdeal (X.presheaf.stalk (p q))).comap
      (X.presheaf.stalkSpecializes (hp q)).hom = q.val.asIdeal :=
    Scheme.comap_stalkSpecializes_maximalIdeal_fromSpecStalk q.val (hp q)
  have hdvr (q) : IsDiscreteValuationRing (X.presheaf.stalk (p q)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ (hp1 q)
  let v (q) : Valuation X.functionField ℤᵐ⁰ :=
    (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk (p q))).valuation X.functionField
  have hv (q) : (v q).valuationSubring.IsCenteredAt q.val.asIdeal :=
    Scheme.isCenteredAt_valuationSubring_stalk_fromSpecStalk q.val
  have hsurj (q) : Function.Surjective (v q) :=
    IsDedekindDomain.HeightOneSpectrum.valuation_surjective _ _
  have H (q) := exists_tameUnit_eq_div x y κ (hp q) (hp1 q) hz (hq q)
  choose a b ha hb hab hdiv using H
  have key := finsum_ord_sub_ord_eq_zero_of_tameUnit_eq_div hv hsurj x y ha hb hab
  calc ∑ᶠ w, tameDivisor x y w z
      = ∑ᶠ w ∈ {w | coheight w = 1 ∧ w ⤳ z}, tameDivisor x y w z := by
        rw [← finsum_mem_univ]
        refine finsum_mem_inter_support_eq' _ _ _ fun w hw ↦ iff_of_true trivial
          ⟨(coheight_eq_one_and_coheight_eq_two_of_tameDivisor_apply_ne_zero κ hw).1, ?_⟩
        exact specializes_iff_mem_closure.mpr (support_tameDivisor_subset x y w hw)
    _ = ∑ᶠ q ∈ {q : PrimeSpectrum (X.presheaf.stalk z) | q.asIdeal.height = 1},
          tameDivisor x y (X.fromSpecStalk z q) z :=
        (finsum_mem_eq_of_bijOn _ (X.bijOn_fromSpecStalk z 1) fun _ _ ↦ rfl).symm
    _ = ∑ᶠ q, tameDivisor x y (p q) z := (finsum_set_coe_eq_finsum_mem _).symm
    _ = 0 := by rw [finsum_congr hdiv, finsum_neg_distrib, key, neg_zero]

end Field

end Chow

end TauCeti.AlgebraicGeometry
