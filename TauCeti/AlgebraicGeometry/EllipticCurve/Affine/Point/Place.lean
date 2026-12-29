/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Solutions of a Weierstrass equation are its degree-one affine places

For an affine Weierstrass curve `W` over a field whose coordinate ring is a Dedekind domain, the
ideal `⟨X - x, Y - y⟩ = XYIdeal W x (C y)` of a solution `(x, y)` of `W.Equation` is maximal and
nonzero. It is therefore a point of `IsDedekindDomain.HeightOneSpectrum W.CoordinateRing`, which
is Mathlib's type of nonzero primes and carries the adic valuation on the function field.

This file builds that place and identifies which places arise: exactly those of **degree one**, the
degree of a place being the rank of its residue field over the base field. A point has degree one
because the quotient by its ideal is the base field, by Mathlib's `quotientXYIdealEquiv`; the
converse ideal-level classification is in `XYIdealMaximal.lean`. The Dedekind hypothesis enters
only in the packaging, where the places are named.

The degree hypothesis is part of the statement, not a convenience: a place of degree `d > 1` has
a residue field of degree `d` over `F` and is the place of no rational point at all. It is only
over an algebraically closed base that every place has degree one, so that points correspond to
*all* nonzero primes.

When `W` is elliptic, Mathlib's `Affine.equation_iff_nonsingular` identifies the solutions of
`W.Equation` with the affine points in `W.toAffine.Point`, namely the points other than `0`. This
file is thus the affine half of the point–place dictionary; `Affine/FunctionField/PointPlace.lean`
packages the valuation at infinity and these affine primes as one type of normalized places, and
`WeierstrassCurve.Affine.pointEquivDegreeOnePlace` there extends the affine equivalence to the
whole point group.

## Main definitions

* `WeierstrassCurve.Affine.CoordinateRing.pointPlace`: the place — the height-one prime of
  the coordinate ring — attached to a point of the curve, built with Mathlib's
  `IsDedekindDomain.HeightOneSpectrum.ofPrime`.
* `WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace`: **the affine
  point–place dictionary** — `pointPlace` as an equivalence between solutions of `W.Equation`
  and the degree-one places.

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal`: a `@[simp]` lemma
  identifying the ideal underlying `pointPlace` as `XYIdeal W x (C y)`. Membership is then read
  off `CoordinateRing.mk_mem_XYIdeal_iff`: a class lies in it exactly when its representative
  vanishes at the point.
* `WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff`: `pointPlace` is injective —
  two points have the same place exactly when they have the same coordinates.
* `WeierstrassCurve.Affine.CoordinateRing.eq_pointPlace_of_mem_asIdeal`: a height-one prime
  containing both generators of the ideal of a point is that point's place.
* `WeierstrassCurve.Affine.CoordinateRing.valuation_pointPlace_div_le_one` and
  `WeierstrassCurve.Affine.CoordinateRing.valuation_pointPlace_div_lt_one` and
  `WeierstrassCurve.Affine.CoordinateRing.one_lt_valuation_pointPlace_div`: the value at a point
  of a quotient of coordinate-ring classes, read off from where its numerator and denominator
  vanish.
* `WeierstrassCurve.Affine.CoordinateRing.valuation_pointPlace_div_sub_lt_one`: where the
  denominator does not vanish, such a quotient takes the quotient of the two values.
* `WeierstrassCurve.Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one`: the
  place of a point has degree one.
* `WeierstrassCurve.Affine.CoordinateRing.exists_pointPlace_eq`: conversely, every
  degree-one place is the place of a point.

`(pointPlace h).valuation W.FunctionField` is then the associated multiplicative adic valuation on
the function field, taking values in `ℤᵐ⁰` and normalised so that a uniformiser has value
`WithZero.exp (-1)`; the order of vanishing is its negative logarithm. Mathlib's `Valuation` API —
multiplicativity, the ultrametric inequality, vanishing exactly at `0`, and the existence of a
uniformiser — comes with it.

## Provenance

The degree-one result corresponds to AINTLIB's `HasseWeil/Curves/ResidueFieldAtSmoothPoint.lean`
(`SmoothPlaneCurve.quotientAlgEquivBase`, `SmoothPlaneCurve.residueFieldsAlgEquiv`,
`CurveMap.CoordHom.inertiaDeg_eq_one_of_isAlgClosed`). There it is reached through the
`SmoothPlaneCurve`/`SmoothPoint` wrappers with the residue field built by hand, and the residue
degree additionally assumes an algebraically closed base; here the wrappers are dropped, the
hypothesis is the curve equation, no closure is needed, and the content is Mathlib's
`quotientXYIdealEquiv` rather than a fresh construction.

The place itself is not a port. AINTLIB's `HasseWeil/Curves/Valuation.lean` builds an `ord_P` for
its own
`SmoothPlaneCurve` wrapper with about twenty lemmas — multiplicativity, the ultrametric bound,
inverses, powers, uniformisers. None of that is reproduced: once the point is presented as a
`HeightOneSpectrum`, those are Mathlib's `Valuation.map_mul`, `Valuation.map_add`,
`Valuation.zero_iff`, `Valuation.map_inv`, `Valuation.map_add_of_distinct_val` and
`IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer`.

The packaged equivalence corresponds to AINTLIB's `smoothPointEquivHeightOneSpectrum` in
`projects/HasseWeil/HasseWeil/Foundation/Curves/Valuation/SmoothPointPrime.lean`
(`github.com/CBirkbeck/AINTLIB @ 1c1c74664e40`, Apache-2.0; Authors: Chris Birkbeck). That version
uses `SmoothPlaneCurve` and `SmoothPoint` wrappers, assumes a maximal-ideal hypothesis and
`[IsAlgClosed F]`, and reaches all height-one primes. Here the domain is the equation-solution
subtype and the codomain is the degree-one places over an arbitrary field. The preceding
"not a port" statement concerns only the `ord_P` valuation API.
-/

public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain

open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine.CoordinateRing

section

variable {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Affine F} {x : F}

variable [IsDedekindDomain W.CoordinateRing]

/-- **The place of a solution of a Weierstrass equation**: the ideal `⟨X - x, Y - y⟩` as a nonzero
prime of the coordinate ring, for a solution `(x, y)` of `W.Equation`. The Dedekind hypothesis is an
instance argument, discharged by
`WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed` once the coordinate
ring is known integrally closed — which for an elliptic curve is
`WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing`. -/
noncomputable def pointPlace
    {y : F} (h : W.Equation x y) :
    HeightOneSpectrum W.CoordinateRing :=
  HeightOneSpectrum.ofPrime
    (Ideal.prime_of_isPrime (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot x (C y))
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation h).isPrime)

/-- The ideal underlying the place of a point is `⟨X - x, Y - y⟩`. -/
@[simp]
theorem pointPlace_asIdeal
    {y : F} (h : W.Equation x y) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).asIdeal = CoordinateRing.XYIdeal W x (C
        y) := by
  simp [WeierstrassCurve.Affine.CoordinateRing.pointPlace]

/-- **`pointPlace` is injective**: two points of the curve have the same place exactly when they
have the same coordinates. -/
@[simp]
theorem pointPlace_eq_iff
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂) :
    WeierstrassCurve.Affine.CoordinateRing.pointPlace h₁ =
        WeierstrassCurve.Affine.CoordinateRing.pointPlace h₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  -- both directions go through the underlying ideals, `HeightOneSpectrum` being determined by them
  rw [HeightOneSpectrum.ext_iff, WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal]
  simpa only [eval_C] using
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_eq_iff (x₂ := x₂) (y₂ := C y₂) h₁)

/-- **A height-one prime containing both generators of the ideal of a point is that point's
place**: the ideal of a point is maximal, so the containment cannot be strict. -/
theorem eq_pointPlace_of_mem_asIdeal {y : F}
    (h : W.Equation x y) {Q : HeightOneSpectrum W.CoordinateRing}
    (hX : CoordinateRing.XClass W x ∈ Q.asIdeal) (hY : CoordinateRing.YClass W (C y) ∈ Q.asIdeal) :
    Q = WeierstrassCurve.Affine.CoordinateRing.pointPlace h := by
  have hle : CoordinateRing.XYIdeal W x (C y) ≤ Q.asIdeal := by
    rw [CoordinateRing.XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hX, hY⟩
  refine HeightOneSpectrum.ext ?_
  rw [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation h).eq_of_le
      Q.isPrime.ne_top hle]

section Valuation

variable (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]

/-- **A quotient of coordinate-ring classes has no pole at a point where its denominator does not
vanish.** -/
theorem valuation_pointPlace_div_le_one {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) ≤ 1 := by
  have hq1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W q) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hq1, div_one]
  exact HeightOneSpectrum.intValuation_le_one _ _

/-- **A quotient of coordinate-ring classes vanishes at a point where its numerator does and its
denominator does not.** -/
theorem valuation_pointPlace_div_lt_one {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) (hp : p.evalEval x y = 0) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) < 1 := by
  have hq1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W q) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hq1, div_one]
  refine (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr ?_
  rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    CoordinateRing.mk_mem_XYIdeal_iff h]

/-- **The value of a quotient of coordinate-ring classes at a point** where its denominator does not
vanish is the quotient of the values: `p / q - p(x, y) / q(x, y)` vanishes there. -/
theorem valuation_pointPlace_div_sub_lt_one [Algebra F K] [IsScalarTower F W.CoordinateRing K]
    {y : F} (h : W.Equation x y) {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) :
    (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
          algebraMap W.CoordinateRing K (CoordinateRing.mk W q) -
        algebraMap F K (p.evalEval x y / q.evalEval x y)) < 1 := by
  have hq0 : algebraMap W.CoordinateRing K (CoordinateRing.mk W q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing K)).2 fun h0 ↦
      hq ((CoordinateRing.mk_mem_XYIdeal_iff h q).1 (h0 ▸ zero_mem _))
  have hc (c : F) : algebraMap F K c =
      algebraMap W.CoordinateRing K (CoordinateRing.mk W (C (C c))) := by
    rw [IsScalarTower.algebraMap_apply F W.CoordinateRing K, CoordinateRing.mk_C_eq_algebraMap,
      IsScalarTower.algebraMap_apply F F[X] W.CoordinateRing, Polynomial.algebraMap_eq]
  rw [hc, div_sub' hq0, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
  exact valuation_pointPlace_div_lt_one K h hq (by simp [mul_div_cancel₀ _ hq])

/-- **A quotient of coordinate-ring classes has a pole at a point where its denominator vanishes
and its numerator does not.** -/
theorem one_lt_valuation_pointPlace_div {y : F}
    (h : W.Equation x y) {p q : F[X][Y]} (hp : p.evalEval x y ≠ 0) (hq : q.evalEval x y = 0)
    (hq0 : CoordinateRing.mk W q ≠ 0) :
    1 < (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).valuation K
      (algebraMap W.CoordinateRing K (CoordinateRing.mk W p) /
        algebraMap W.CoordinateRing K (CoordinateRing.mk W q)) := by
  have hp1 : (WeierstrassCurve.Affine.CoordinateRing.pointPlace h).intValuation
      (CoordinateRing.mk W p) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.mpr (by
    rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
      CoordinateRing.mk_mem_XYIdeal_iff h])
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hp1, one_div,
    one_lt_inv₀ (pos_iff_ne_zero.mpr (HeightOneSpectrum.intValuation_ne_zero _ _ hq0))]
  refine (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr ?_
  rwa [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal,
    CoordinateRing.mk_mem_XYIdeal_iff h]

end Valuation

/-- **The place of a point has degree one.** The degree of a place is the rank of its residue field
over the base, and here that rank is one — which is the sense in which the point–place dictionary
lands in the *degree-one* places. -/
@[simp]
theorem pointPlace.finrank_residueField_eq_one
    {y : F} (h : W.Equation x y) :
    Module.finrank F (W.CoordinateRing ⧸ (WeierstrassCurve.Affine.CoordinateRing.pointPlace
        h).asIdeal) = 1 := by
  rw [WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal]
  rw [(CoordinateRing.quotientXYIdealEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- **Every degree-one place is the place of a point**, the converse of
`pointPlace.finrank_residueField_eq_one`. -/
theorem exists_pointPlace_eq
    {v : HeightOneSpectrum W.CoordinateRing}
    (hv : Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1) :
    ∃ (x y : F) (h : W.Equation x y), WeierstrassCurve.Affine.CoordinateRing.pointPlace h = v := by
  obtain ⟨x, y, h, hI⟩ := WeierstrassCurve.Affine.CoordinateRing.finrank_quotient_eq_one_iff.mp hv
  exact ⟨x, y, h, by rw [HeightOneSpectrum.ext_iff,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace_asIdeal, hI]⟩

variable (W) in
/-- Send a solution of `W.Equation` to its degree-one place. -/
private noncomputable def equationToDegreeOnePlace
    (p : {xy : F × F // W.Equation xy.1 xy.2}) :
    {v : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1} :=
  ⟨WeierstrassCurve.Affine.CoordinateRing.pointPlace p.property,
      WeierstrassCurve.Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one p.property⟩

variable (W) in
/-- Sending an equation solution to its degree-one place is bijective. -/
private theorem equationToDegreeOnePlace_bijective :
    Function.Bijective (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace W) :=
  ⟨fun p q h ↦ Subtype.ext <| Prod.ext_iff.mpr <|
      (WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff p.property q.property).mp
          (Subtype.ext_iff.mp h),
    fun v ↦ by
      obtain ⟨x, y, h, hv⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_pointPlace_eq v.property
      exact ⟨⟨(x, y), h⟩, Subtype.ext hv⟩⟩

variable (W) in
/-- **The affine point–place dictionary**: the solutions of `W.Equation` correspond to the
degree-one places of its coordinate ring, a solution going to the prime `⟨X - x, Y - y⟩`.
For elliptic `W`, these solutions are the nonzero affine points by `equation_iff_nonsingular`.
Injectivity is `pointPlace_eq_iff` and surjectivity is `exists_pointPlace_eq`. -/
noncomputable def equationEquivDegreeOnePlace :
    {xy : F × F // W.Equation xy.1 xy.2} ≃
      {v : HeightOneSpectrum W.CoordinateRing //
        Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1} :=
  Equiv.ofBijective (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace W)
      (WeierstrassCurve.Affine.CoordinateRing.equationToDegreeOnePlace_bijective W)

/-- The dictionary sends a point to its place. -/
@[simp]
theorem equationEquivDegreeOnePlace_apply_coe
    (p : {xy : F × F // W.Equation xy.1 xy.2}) :
    (WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace W p : HeightOneSpectrum
        W.CoordinateRing) = WeierstrassCurve.Affine.CoordinateRing.pointPlace p.property := by
  rw [WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace, Equiv.ofBijective_apply]
  rfl

/-- Reading the dictionary backwards and then taking the place recovers the original place. -/
@[simp]
theorem
    pointPlace_equationEquivDegreeOnePlace_symm_apply
    (v : {v : HeightOneSpectrum W.CoordinateRing //
      Module.finrank F (W.CoordinateRing ⧸ v.asIdeal) = 1}) :
    WeierstrassCurve.Affine.CoordinateRing.pointPlace
        ((WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace W).symm v).property =
            v.val :=
            by
  rw [← WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace_apply_coe]
  exact congrArg Subtype.val ((WeierstrassCurve.Affine.CoordinateRing.equationEquivDegreeOnePlace
      W).apply_symm_apply v)

end

end WeierstrassCurve.Affine.CoordinateRing

end
