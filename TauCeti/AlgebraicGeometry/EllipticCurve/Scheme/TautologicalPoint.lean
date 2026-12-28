/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.LaurentExpansion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Affine
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Chart
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FormalPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField

/-!
# The tautological point of the projective Weierstrass model

Let `W` be a Weierstrass curve over a commutative ring `R`. This file defines the
**tautological point** `[x : y : 1]` of the projective Weierstrass model `projModel W`, with values
in the affine coordinate ring `R[W] = R[x, y] ⧸ (W(x, y))` (`WeierstrassCurve.tautologicalPoint`).
The chart `D₊(Z)` of the projective model factors through it, and through the Laurent expansion
`R[W] → R⸨z⸩` at the point at infinity (`WeierstrassCurve.laurentExpansion`) it becomes the formal
point `[z : -1 : w(z)]` along the zero section, with values in the power series ring `R⟦z⟧`.
Every point `[x : y : 1]` with values in `R` factors through it, by evaluation of `R[W]` at
`(x, y)`, and over a domain so does the generic point, through the fraction field of `R[W]`.

## Main definitions

* `WeierstrassCurve.tautologicalPoint W`: the point `[x : y : 1]` of `projModel W` with values in
  the affine coordinate ring `R[W]`.

## Main results

* `WeierstrassCurve.tautologicalPoint_eq_SpecMap_chartι`: the tautological point is the chart
  `D₊(Z)` after the canonical affine coordinate-ring comparison.
* `WeierstrassCurve.opensRange_tautologicalPoint`: its image is exactly `D₊(Z)`.
* `WeierstrassCurve.tautologicalPoint_projModelBaseChange`: the tautological point commutes with
  base change.
* `WeierstrassCurve.SpecMap_evalAlgHom_tautologicalPoint`: the point `[x : y : 1]` with values in
  `R` is the tautological point composed with evaluation at `(x, y)`.
* `WeierstrassCurve.SpecMap_algebraMap_tautologicalPoint`: over a domain, the tautological point
  composed with the inclusion of `R[W]` in its fraction field is the generic point. It commutes
  with base change (`WeierstrassCurve.SpecMap_algebraMap_tautologicalPoint_projModelBaseChange`).
* `WeierstrassCurve.SpecMap_laurentExpansion_tautologicalPoint`: expanded at the point at
  infinity, the tautological point is the formal point.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], IV.1.
-/

public section

open CategoryTheory AlgebraicGeometry PowerSeries LaurentSeries

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {W : WeierstrassCurve R}

/-- The coordinate functions `(x, y, 1)` over the affine coordinate ring `R[W]` solve the
homogeneous Weierstrass equation of `W`. -/
theorem equation_tautologicalPoint :
    (W.toProjective.map (algebraMap R W.toAffine.CoordinateRing)).Equation
      ![AdjoinRoot.of W.toAffine.polynomial Polynomial.X, AdjoinRoot.root W.toAffine.polynomial,
        1] :=
  (Projective.equation_some _ _).mpr (Affine.CoordinateRing.equation_X_root W.toAffine)

variable (W)

/-- The **tautological point** `[x : y : 1]` of the projective Weierstrass model, with values in
the affine coordinate ring `R[W] = R[x, y] ⧸ (W(x, y))`. Rewrite with `tautologicalPoint_def`
rather than unfolding this definition. -/
noncomputable def tautologicalPoint : Spec (.of W.toAffine.CoordinateRing) ⟶ W.projModel :=
  W.projModelPoint (algebraMap R _) equation_tautologicalPoint (i := 2) (by simp)

/-- The tautological point is the point of the projective model with homogeneous coordinates
`(x, y, 1)`, along `algebraMap R R[W]`. -/
theorem tautologicalPoint_def : W.tautologicalPoint =
    W.projModelPoint (algebraMap R _) equation_tautologicalPoint (i := 2) (by simp) := (rfl)

/-- The tautological point lies over the morphism `Spec R[W] ⟶ Spec R` induced by
`algebraMap R R[W]`. -/
@[reassoc (attr := simp)]
theorem tautologicalPoint_projModelOver : W.tautologicalPoint ≫ W.projModelOver =
    Spec.map (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing)) := by
  rw [tautologicalPoint_def, projModelPoint_projModelOver]

/-- The canonical inverse coordinate-ring comparison sends the tautological point to the
universal point of the third projective chart. -/
theorem SpecMap_chartRingTwoEquivCoordinateRing_symm_tautologicalPoint :
    Spec.map W.toProjective.chartRingTwoEquivCoordinateRing.toRingEquiv.toCommRingCatIso.inv ≫
        W.tautologicalPoint =
      W.chartι 2 := by
  rw [RingEquiv.toCommRingCatIso_inv, tautologicalPoint_def, SpecMap_projModelPoint,
    chartι_eq_projModelPoint, projModelPoint_eq_projModelPoint_iff]
  refine ⟨RingHom.ext W.toProjective.chartRingTwoEquivCoordinateRing.symm.commutes,
    1, funext fun k ↦ ?_⟩
  fin_cases k <;> simp [Projective.chartRingTwoEquivCoordinateRing_symm_of_X,
    Projective.chartRingTwoEquivCoordinateRing_symm_root]

/-- The tautological point is the standard affine chart `D₊(Z)` transported along the canonical
comparison of the chart ring with the affine Weierstrass coordinate ring. -/
theorem tautologicalPoint_eq_SpecMap_chartι : W.tautologicalPoint =
    Spec.map W.toProjective.chartRingTwoEquivCoordinateRing.toRingEquiv.toCommRingCatIso.hom ≫
      W.chartι 2 := by
  apply (cancel_epi (Spec.map
    W.toProjective.chartRingTwoEquivCoordinateRing.toRingEquiv.toCommRingCatIso.inv)).mp
  rw [SpecMap_chartRingTwoEquivCoordinateRing_symm_tautologicalPoint,
    ← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- The tautological point identifies the affine Weierstrass scheme with an open subscheme of
the projective model. -/
instance isOpenImmersion_tautologicalPoint : IsOpenImmersion W.tautologicalPoint := by
  rw [W.tautologicalPoint_eq_SpecMap_chartι]
  infer_instance

/-- The image of the tautological point is the standard affine open `D₊(Z)`. -/
@[simp]
theorem opensRange_tautologicalPoint : W.tautologicalPoint.opensRange =
    Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
  simpa only [← W.tautologicalPoint_eq_SpecMap_chartι] using
    (Scheme.Hom.opensRange_comp_of_isIso
      (Spec.map W.toProjective.chartRingTwoEquivCoordinateRing.toRingEquiv.toCommRingCatIso.hom)
      (W.chartι 2)).trans (W.opensRange_chartι 2)

/-- **The tautological point commutes with base change**: for a ring homomorphism `f : R →+* R'`,
the tautological point of `W.map f` lies over that of `W`, along the map of coordinate rings
`R[W] → R'[W]`. -/
@[reassoc (attr := simp)]
theorem tautologicalPoint_projModelBaseChange {R' : Type u} [CommRing R'] (f : R →+* R') :
    (W.map f).tautologicalPoint ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom (Affine.CoordinateRing.map W.toAffine f)) ≫
        W.tautologicalPoint := by
  rw [tautologicalPoint_def, tautologicalPoint_def, projModelPoint_projModelBaseChange,
    SpecMap_projModelPoint, projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)]
  refine ⟨RingHom.ext fun r ↦ ?_, funext fun k ↦ ?_⟩
  · simp
  · fin_cases k <;> simp

/-- **A point of the chart `D₊(Z)` factors through the tautological point.** For a solution
`(x, y)` of the affine Weierstrass equation over `R`, the point `[x : y : 1]` with values in `R` is
`Spec` of evaluation `R[W] → R` at `(x, y)`, followed by the tautological point. -/
theorem SpecMap_evalAlgHom_tautologicalPoint {x y : R} (h : W.toAffine.Equation x y) :
    Spec.map (CommRingCat.ofHom (Affine.CoordinateRing.evalAlgHom (W := W.toAffine) (A := R)
        (x := x) (y := y)
        (by rw [Affine.baseChange_self]; exact h) :
          W.toAffine.CoordinateRing →+* R)) ≫ W.tautologicalPoint =
      W.projModelAffinePoint h := by
  rw [tautologicalPoint_def, SpecMap_projModelPoint, projModelAffinePoint_def,
    projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)]
  refine ⟨RingHom.ext fun r ↦ ?_, funext fun k ↦ ?_⟩
  · simp
  · fin_cases k <;> simp

/-- **The tautological point at the generic point.** Over a domain, the tautological
point composed with `Spec` of the inclusion of `R[W]` in its fraction field `R(W)` is the generic
point of the projective model, read through `projModelFunctionFieldEquiv`. -/
theorem SpecMap_algebraMap_tautologicalPoint [IsDomain R] :
    Spec.map (CommRingCat.ofHom
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫ W.tautologicalPoint =
      Spec.map (CommRingCat.ofHom (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
        W.toAffine.FunctionField)) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel) := by
  rw [SpecMap_projModelFunctionFieldEquiv_fromSpecStalk, tautologicalPoint_def,
    SpecMap_projModelPoint, projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp)]
  refine ⟨(IsScalarTower.algebraMap_eq _ _ _).symm, funext fun k ↦ ?_⟩
  fin_cases k <;> simp [Affine.genericX_def, Affine.genericY_def, Affine.CoordinateRing.mk]

/-- **The generic point commutes with base change**: for a homomorphism of fields `f : K →+* L`,
the generic point of the projective model of `W.map f` lies over that of `W`, along the map of
function fields `K(W) → L(W)`. -/
@[reassoc]
theorem SpecMap_algebraMap_tautologicalPoint_projModelBaseChange {K L : Type u} [Field K] [Field L]
    (W : WeierstrassCurve K) (f : K →+* L) :
    Spec.map (CommRingCat.ofHom (algebraMap (W.map f).toAffine.CoordinateRing
        (W.map f).toAffine.FunctionField)) ≫ (W.map f).tautologicalPoint ≫ W.projModelBaseChange f =
      Spec.map (CommRingCat.ofHom (Affine.FunctionField.map W.toAffine f)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)) ≫
          W.tautologicalPoint := by
  simp only [tautologicalPoint_projModelBaseChange, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 3
  exact RingHom.ext fun z ↦
    (Affine.FunctionField.map_algebraMap_coordinateRing W.toAffine f z).symm

/-- **The tautological point at infinity.** Expanded in Laurent series at the point at infinity,
the tautological point `[x : y : 1]` is the formal point `[z : -1 : w(z)]`: its coordinates are
`-y` times those of the formal point. -/
theorem SpecMap_laurentExpansion_tautologicalPoint :
    Spec.map (CommRingCat.ofHom (W.laurentExpansion : W.toAffine.CoordinateRing →+* R⸨X⸩)) ≫
        W.tautologicalPoint =
      Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ R)) ≫ W.projModelFormalPoint := by
  have hy := W.laurentExpansion_root_mul_formalW
  have hx := W.laurentExpansion_of_X_eq_neg_X_mul_laurentExpansion_root
  rw [tautologicalPoint_def, projModelFormalPoint_def, SpecMap_projModelPoint,
    SpecMap_projModelPoint, projModelPoint_eq_projModelPoint_iff]
  refine ⟨(W.laurentExpansion.comp_algebraMap).trans rfl,
    (IsUnit.of_mul_eq_one (HahnSeries.ofPowerSeries ℤ R (formalW W))
      (by rw [neg_mul, hy, neg_neg])).unit, funext fun k ↦ ?_⟩
  fin_cases k
  · simp [-laurentExpansion_of_X, -laurentExpansion_root, Units.smul_def, hx]
    ring
  · simp [Units.smul_def]
  · simp [-laurentExpansion_root, Units.smul_def, hy]

end WeierstrassCurve
