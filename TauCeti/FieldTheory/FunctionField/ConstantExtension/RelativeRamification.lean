/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import Mathlib.FieldTheory.SeparableDegree
import TauCeti.FieldTheory.FunctionField.Different.Derivative

/-!
# Ramification of a finite map of curves after extending constants

Let `F / E` be a finite extension of function fields over `k`, a finite map between the
corresponding curves, and let `K / k` be an arbitrary field extension, algebraic or not. Let
`E' = E · K` and `F' = F · K` be compatible composita, with `E' → F'`. This file compares
ramification of `F' / E'` with ramification of `F / E`.

If `F` and `K` are linearly disjoint over `k` in `F'`, then `F' / E'` is the base change of the map
to `K`. The results do not assume this, and for other composita there can be nothing to compare: if
`K = E = F = k(t)`, with `E' = F' = K` and identity maps, then `F'` is algebraic over `K` and has no
places over `K`.

A place `Q'` of `F' / K` is either trivial on `F` or contracts to a unique place `Q` of `F / k`
(`TauCeti.Place.isTrivialOn_or_existsUnique_integers_comap_eq`).

* *No new branch values.* If `F / E` is separable, every place of `F'` trivial on `F` is
  unramified over `E'`. This holds for any compositum `F' = F · E'` of a finite separable
  extension `F / E` with an extension `E' / E`: a primitive element of `F / E` generates `F' / E'`,
  and at such a place its minimal polynomial has integral coefficients and a unit derivative.
* *Ramification indices are kept.* If `k` is perfect and exact in `F`, a place `Q'` contracting to
  `Q` has the same ramification index over `E'` as `Q` has over `E`. Indeed `Q'` restricted to `F`
  and to `E` gives back the normalized orders of `Q` and of the place of `E` below `Q`
  (`TauCeti.Place.ord_algebraMap_eq_of_integers_comap_eq`), so comparing the order of a
  uniformizer of `E` computed through `E'` and through `F` gives `e(Q' ∣ E') = e(Q ∣ E)`.

Together, under the hypotheses of both statements: every place of `F'` ramified over `E'` contracts
to a place of `F` ramified over `E`, with the same ramification index. For an extension `K / k` of
algebraically closed fields of characteristic zero, these hypotheses hold automatically: passing to
`F' / E'` keeps the ramification index at every place lying over a place of `F`, and creates no new
branch values.
When `E = k(t)` this recovers
`TauCeti.Place.ramificationIdx_ratFunc_eq_of_integers_comap_eq` and
`TauCeti.Place.ramificationIdx_ratFunc_eq_one_of_isTrivialOn`.

## Main results

* `TauCeti.Place.ramificationIdx_eq_one_of_isTrivialOn`: in a compositum `F' = F · E'` with `F / E`
  finite separable, a place of `F'` trivial on `F` is unramified over `E'`.
* `TauCeti.Place.integers_comap_restrict_eq_of_integers_comap_eq`: for algebraic `F / E` and
  `F' / E'`, if `Q'` contracts to `Q`, the place of `E'` below `Q'` contracts to the place of `E`
  below `Q`.
* `TauCeti.Place.ramificationIdx_eq_of_integers_comap_eq`: over a perfect exact constant field,
  `e(Q' ∣ E') = e(Q ∣ E)` whenever `Q'` contracts to `Q`.
* `TauCeti.Place.exists_integers_comap_eq_and_ramificationIdx_eq_of_one_lt`: for finite separable
  `F / E` over a perfect exact constant field, a place of `F'` ramified over `E'` contracts to a
  place of `F` with the same ramification index over `E`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.1.6, Theorem 3.5.10 and Theorem 3.6.3.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti

namespace Place

section Compositum

variable {K E F E' F' : Type*} [Field K] [Field E] [Field F] [Field E'] [Field F']
  [Algebra E F] [Algebra E E'] [Algebra E F'] [Algebra F F'] [Algebra E' F']
  [IsScalarTower E F F'] [IsScalarTower E E' F']

variable [Algebra K F']

variable (E) in
/-- **Places trivial on `F` are unramified in a compositum `F' = F · E'`**: if `F / E` is finite
separable and `E'` is an extension of `E` with `F' = F · E'`, then every place of `F'` whose
valuation is trivial on `F` is unramified over `E'`. -/
theorem ramificationIdx_eq_one_of_isTrivialOn [Algebra K E'] [IsScalarTower K E' F']
    [FiniteDimensional E F] [Algebra.IsSeparable E F] (hcomp : constantCompositum F E' F' = ⊤)
    {Q' : Place K F'} (hQ' : Q'.valuation.IsTrivialOn F) : ramificationIdx E' Q' = 1 := by
  have := finiteDimensional_of_finiteDimensional_of_constantCompositum_eq_top E hcomp
  -- A primitive element `y` of `F / E` generates `F' / E'`.
  obtain ⟨y, hy⟩ := Field.exists_primitive_element E F
  set y' : F' := algebraMap F F' y
  have hgen : E'⟮y'⟯ = ⊤ := by
    simpa [y'] using adjoin_image_eq_top_of_constantCompositum_eq_top (k := E) (k' := E')
      (S := {y}) hy hcomp
  -- The minimal polynomial `p` of `y`, mapped to `E'`, vanishes at `y'`.
  set p := minpoly E y
  set p' := p.map (algebraMap E E')
  have hmap_eval (q : E[X]) :
      aeval y' (q.map (algebraMap E E')) = algebraMap F F' (aeval y q) := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply]
  have hroot : aeval y' p' = 0 := by rw [hmap_eval, minpoly.aeval, map_zero]
  have hsep : (minpoly E y).Separable := Algebra.IsSeparable.isSeparable E y
  have : Algebra.IsSeparable E' F' := by
    have hy' : IsSeparable E' y' :=
      (hsep.map (f := algebraMap E E')).of_dvd (minpoly.dvd E' y' hroot)
    have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E' F').mpr hy'
    rw [hgen] at this
    exact Algebra.IsSeparable.of_algHom E' (⊤ : IntermediateField E' F')
      (IntermediateField.topEquiv (F := E') (E := F')).symm.toAlgHom
  -- The coefficients of `p'` are integral at the place below, and `p'(y')` is a unit at `Q'`.
  have hint (f : F) : algebraMap F F' f ∈ Q'.integers :=
    ValuationSubring.mem_comap.mp
      ((Q'.isTrivialOn_iff_integers_comap_eq_top.mp hQ').symm ▸ ValuationSubring.mem_top f)
  have hcoeff (i : ℕ) : p'.coeff i ∈ (Q'.restrict K E').integers := by
    rw [coeff_map, mem_integers_restrict_iff, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply E F F']
    exact hint _
  have hderiv : Q'.valuation (aeval y' (derivative p')) = 1 := by
    rw [derivative_map, hmap_eval]
    exact hQ'.eq_one _ (hsep.aeval_derivative_ne_zero (minpoly.aeval E y))
  have hunram : Algebra.IsUnramifiedAt (Q'.restrict K E').integers
      (centerIntegralClosure K E' Q').asIdeal :=
    (differentExponent_eq_zero_iff K E' Q').mp
      (differentExponent_eq_zero_of_valuation_aeval_derivative_eq_one K E' hgen
        ((minpoly.monic (Algebra.IsSeparable.isIntegral E y)).map _) hcoeff hroot hderiv)
  rw [ramificationIdx_eq_ramificationIdx_center (R := (Q'.restrict K E').integers)
    K E' Q' (algebraMap_mem_integers_of_mem_integralClosure K E' Q'),
    ← centerIntegralClosure_def]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

end Compositum

section ConstantExtension

variable {k K E F E' F' : Type*} [Field k] [Field K] [Field E] [Field F] [Field E'] [Field F']
  [Algebra k K] [Algebra k E] [Algebra k F] [Algebra k E'] [Algebra k F']
  [Algebra K E'] [Algebra K F'] [Algebra E F] [Algebra E E'] [Algebra E F'] [Algebra F F']
  [Algebra E' F']
  [IsScalarTower k K E'] [IsScalarTower k K F'] [IsScalarTower k E F] [IsScalarTower k E E']
  [IsScalarTower k F F'] [IsScalarTower K E' F'] [IsScalarTower E F F'] [IsScalarTower E E' F']

omit [Algebra k K] [Algebra k E'] [Algebra k F'] [IsScalarTower k K E'] [IsScalarTower k K F']
  [IsScalarTower k E E'] [IsScalarTower k F F'] in
/-- **The places below are linked too**: let `F / E` and `F' / E'` be algebraic. If the valuation
ring of a place `Q'` of `F' / K` contracts to that of a place `Q` of `F / k`, then the place of `E'`
below `Q'` contracts to the place of `E` below `Q`. -/
theorem integers_comap_restrict_eq_of_integers_comap_eq [Algebra.IsIntegral E F]
    [Algebra.IsIntegral E' F'] {Q : Place k F} {Q' : Place K F'}
    (hQ' : Q'.integers.comap (algebraMap F F') = Q.integers) :
    (Q'.restrict K E').integers.comap (algebraMap E E') = (Q.restrict k E).integers := by
  rw [← integers_comap_restrict K E' Q', ValuationSubring.comap_comap,
    ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq E F F',
    ← ValuationSubring.comap_comap, hQ', integers_comap_restrict k E Q]

/-- **Extending constants keeps ramification indices of a finite map**: let `F / E` be a finite
extension of function fields over a perfect field `k` that is exact in `F`, and let `E' = E · K`
and `F' = F · K` for an arbitrary extension `K / k`. If the valuation ring of a place `Q'` of
`F' / K` contracts to that of a place `Q` of `F / k`, then `e(Q' ∣ E') = e(Q ∣ E)`. -/
theorem ramificationIdx_eq_of_integers_comap_eq [PerfectField k] [FiniteDimensional E F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hE : constantCompositum E K E' = ⊤) (hcomp : constantCompositum F K F' = ⊤)
    {Q : Place k F} {Q' : Place K F'} (hQ' : Q'.integers.comap (algebraMap F F') = Q.integers) :
    ramificationIdx E' Q' = ramificationIdx E Q := by
  have := finiteDimensional_of_finiteDimensional_of_constantCompositum_eq_top E
    (constantCompositum_eq_top_of_isScalarTower (E' := E') hcomp)
  -- The places of `E` and `E'` below `Q` and `Q'` are linked, and both pairs preserve orders.
  have hE' : IsFunctionField k E := hF.of_isAlgebraic_top
  have hexE : IsIntegrallyClosedIn k E :=
    (IsScalarTower.toAlgHom k E F).isIntegrallyClosedIn (algebraMap E F).injective hex
  have hordE := ord_algebraMap_eq_of_integers_comap_eq hE' hexE hE
    (integers_comap_restrict_eq_of_integers_comap_eq hQ')
  have hordF := ord_algebraMap_eq_of_integers_comap_eq hF hex hcomp hQ'
  -- Compute the order at `Q'` of a uniformizer `t` of the place of `E` below `Q` in two ways.
  obtain ⟨t, ht⟩ := (Q.restrict k E).ord_surjective 1
  have h := ord_algebraMap_restrict K E' Q' (algebraMap E E' t)
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply E F F', hordF,
    ord_algebraMap_restrict k E Q, hordE, ht, mul_one, mul_one] at h
  exact_mod_cast h.symm

/-- **Extending constants creates no new branch values and keeps ramification indices**: let
`F / E` be a finite separable extension of function fields over a perfect field `k` that is exact
in `F`, and let `E' = E · K` and `F' = F · K` for an arbitrary extension `K / k`. Every place `Q'`
of `F' / K` ramified over `E'` contracts to a place `Q` of `F / k` with
`e(Q ∣ E) = e(Q' ∣ E')`; in particular `Q` is ramified over `E`. -/
theorem exists_integers_comap_eq_and_ramificationIdx_eq_of_one_lt [PerfectField k]
    [FiniteDimensional E F] [Algebra.IsSeparable E F] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hE : constantCompositum E K E' = ⊤)
    (hcomp : constantCompositum F K F' = ⊤) {Q' : Place K F'}
    (hQ' : 1 < ramificationIdx E' Q') :
    ∃ Q : Place k F, Q'.integers.comap (algebraMap F F') = Q.integers ∧
      ramificationIdx E Q = ramificationIdx E' Q' := by
  rcases isTrivialOn_or_existsUnique_integers_comap_eq hF Q' with htriv | ⟨Q, hQ, -⟩
  · exact absurd (ramificationIdx_eq_one_of_isTrivialOn E
      (constantCompositum_eq_top_of_isScalarTower (E' := E') hcomp) htriv) hQ'.ne'
  · exact ⟨Q, hQ, (ramificationIdx_eq_of_integers_comap_eq hF hex hE hcomp hQ).symm⟩

end ConstantExtension

end Place

end TauCeti
