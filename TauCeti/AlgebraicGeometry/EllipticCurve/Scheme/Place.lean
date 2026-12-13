/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Residue
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Points of the projective model and places of the function field

Let `W` be an elliptic Weierstrass curve over a field `K` and let `E = projModel W` be its
projective model, a smooth proper curve over `K`. That the function field of `E` is an algebraic
function field of one variable over `K` is imported from `Scheme/FunctionField.lean`. This file
identifies the codimension-one points of `E` with the places of the function field `K(W)` of the
affine equation: a point goes to the place whose valuation ring is its local ring, transported
along `WeierstrassCurve.projModelFunctionFieldEquiv`. The point–place correspondence gives
`WeierstrassCurve.projModelDegreeOnePoint` on Weierstrass points.

Under this identification the zero section `O = [0 : 1 : 0]` is the place at infinity. The
coordinate `x` is regular at every point of the chart `D₊(Z)`, so no point of `D₊(Z)` gives the
place at infinity, where `x` has a pole; the complement of `D₊(Z)` is the single point `O`.

The correspondence carries the local data of a point to that of its place, which is what lets
statements about the scheme be computed with the function-field API of `K(W)`. The local ring
`𝒪_{E,y}` is the valuation ring of the place, the order of vanishing at `y` is the order at the
place, and the residue field `κ(y)` is the residue field of the place, compatibly with reduction
of germs, so that the residue unit of a function of order zero is the reduction of the
corresponding local unit. All of these are read through the `K`-algebra isomorphism
`projModelFunctionFieldEquiv` of function fields, not through an abstract field isomorphism. At a
rational point the place is the degree-one place `pointEquivDegreeOnePlace` of the affine theory.

## Main declarations

* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace`: the codimension-one points of
  `projModel W` are the places of `K(W)`;
* `WeierstrassCurve.mem_integers_projModelCodimensionOnePointEquivPlace_iff`: the valuation ring
  of the place of a point is its local ring;
* `WeierstrassCurve.degree_projModelCodimensionOnePointEquivPlace`: the degree of the place of a
  point is its residue degree.
* `WeierstrassCurve.ord_projModelCodimensionOnePointEquivPlace`: the order at the place of a point
  is the order of vanishing at the point.
* `WeierstrassCurve.projModelStalkAlgEquivIntegers` and
  `WeierstrassCurve.projModelResidueFieldAlgEquiv`: the local ring and the residue field of a point
  are the valuation ring and the residue field of its place, as `K`-algebras;
* `WeierstrassCurve.coe_residueUnit_projModelCodimensionOnePointEquivPlace`: residue units at the
  place of a point are reductions of local units.
* `WeierstrassCurve.projModelZeroPoint`: the zero section `O`, as a codimension-one point.
* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace_projModelZeroPoint`: the place of `O` is
  the place at infinity.
* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint`: the place of
  the point of a rational point `P` is `pointEquivDegreeOnePlace P`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Section 6, and Chapter II, Section 6.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] (W : WeierstrassCurve K)

-- The function field of the projective model carries two `K`-algebra structures: the one defined
-- by its structure morphism, `Scheme.functionFieldBaseAlgebra`, which the divisor theory of
-- schemes uses, and the one transported from the affine function field,
-- `projModelFunctionFieldAlgebra`. They agree
-- (`projModelFunctionFieldEquiv_baseRingToFunctionField`), but not definitionally; this file
-- works with the first one throughout.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- The function-field comparison `projModelFunctionFieldEquiv` respects the constants, for the
algebra structure on `K(E)` defined by the structure morphism. It is stated in the form of the
compatibility hypothesis of `Place.equivOfRingEquiv` for the identity of `K`. -/
theorem projModelFunctionFieldEquiv_algebraMap (c : K) :
    W.projModelFunctionFieldEquiv (algebraMap K W.projModel.functionField c) =
      algebraMap K W.toAffine.FunctionField (RingEquiv.refl K c) := by
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    projModelFunctionFieldEquiv_baseRingToFunctionField, RingEquiv.refl_apply]

variable [W.IsElliptic]

/-- **The codimension-one points of the projective model are the places of `K(W)`.** A
codimension-one point of `E = projModel W` goes to the place of `K(E)` whose valuation ring is its
local ring, transported to `K(W)` along `projModelFunctionFieldEquiv`. -/
noncomputable def projModelCodimensionOnePointEquivPlace :
    CodimensionOnePoint W.projModel ≃ Place K W.toAffine.FunctionField :=
  (CodimensionOnePoint.equivPlace (valuativeCriterionExistence_projModel W) Fact.out).trans
    (Place.equivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
      (projModelFunctionFieldEquiv_algebraMap W))

/-- The place attached to a codimension-one point `y` of `projModel W` is the transport along
`projModelFunctionFieldEquiv` of the place of `K(E)` at `y`. -/
theorem projModelCodimensionOnePointEquivPlace_apply (y : CodimensionOnePoint W.projModel) :
    projModelCodimensionOnePointEquivPlace W y =
      Place.equivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
        (projModelFunctionFieldEquiv_algebraMap W) (W.projModel.toPlace (k := K) (y : W.projModel))
    := by
  rw [projModelCodimensionOnePointEquivPlace, Equiv.trans_apply,
    CodimensionOnePoint.equivPlace_apply]

/-- **The valuation ring of the place of a point is its local ring**: a function of `K(W)` is
integral at the place attached to a codimension-one point `y` of `projModel W` exactly when it
comes from the local ring of `projModel W` at `y`. -/
theorem mem_integers_projModelCodimensionOnePointEquivPlace_iff
    (y : CodimensionOnePoint W.projModel) (z : W.toAffine.FunctionField) :
    z ∈ (projModelCodimensionOnePointEquivPlace W y).integers ↔
      ∃ a : W.projModel.presheaf.stalk (y : W.projModel),
        W.projModelFunctionFieldEquiv
          (algebraMap (W.projModel.presheaf.stalk (y : W.projModel)) W.projModel.functionField a) =
            z := by
  rw [projModelCodimensionOnePointEquivPlace_apply, Place.mem_integers_iff,
    Place.valuation_equivOfRingEquiv, ← Place.mem_integers_iff,
    Scheme.mem_toPlace_integers_iff_exists_stalk]
  exact exists_congr fun a ↦ W.projModelFunctionFieldEquiv.eq_symm_apply

/-- The degree of the place attached to a codimension-one point of `projModel W` is the residue
degree of the point over the base field. -/
@[simp]
theorem degree_projModelCodimensionOnePointEquivPlace (y : CodimensionOnePoint W.projModel) :
    (projModelCodimensionOnePointEquivPlace W y).degree =
      (W.projModel ↘ Spec (.of K)).residueDegree (y : W.projModel) := by
  rw [projModelCodimensionOnePointEquivPlace_apply, Place.degree_equivOfRingEquiv,
    Scheme.toPlace_degree_eq_residueDegree]

/-- **Orders at a point are orders at its place.** The order of `z ∈ K(W)` at the place attached
to a codimension-one point `y` of `projModel W` is the order of vanishing at `y` of the rational
function on `projModel W` that corresponds to `z` under `projModelFunctionFieldEquiv`. -/
theorem ord_projModelCodimensionOnePointEquivPlace (y : CodimensionOnePoint W.projModel)
    (z : W.toAffine.FunctionField) :
    (projModelCodimensionOnePointEquivPlace W y).ord z =
      W.projModel.ord (W.projModelFunctionFieldEquiv.symm z) (y : W.projModel) := by
  rw [projModelCodimensionOnePointEquivPlace_apply, Place.ord_equivOfRingEquiv,
    CodimensionOnePoint.toPlace_ord]

/-- The order at the place of a codimension-one point `y` of the image in `K(W)` of a rational
function `f` on `projModel W` is the order of vanishing of `f` at `y`. -/
@[simp]
theorem ord_projModelCodimensionOnePointEquivPlace_apply (y : CodimensionOnePoint W.projModel)
    (f : W.projModel.functionField) :
    (projModelCodimensionOnePointEquivPlace W y).ord (W.projModelFunctionFieldEquiv f) =
      W.projModel.ord f (y : W.projModel) := by
  rw [ord_projModelCodimensionOnePointEquivPlace, RingEquiv.symm_apply_apply]

/-- **The local ring of a point is the valuation ring of its place**, as `K`-algebras: a germ at a
codimension-one point `y` of `projModel W` goes to its rational function, read in `K(W)` through
`projModelFunctionFieldEquiv`. -/
noncomputable def projModelStalkAlgEquivIntegers (y : CodimensionOnePoint W.projModel) :
    W.projModel.presheaf.stalk (y : W.projModel) ≃ₐ[K]
      (projModelCodimensionOnePointEquivPlace W y).integers :=
  AlgEquiv.ofCommutes (e := (W.projModel.stalkToPlaceIntegersAlgEquiv (k := K)
      (y : W.projModel)).toRingEquiv.trans <|
    (Place.integersEquivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
      (projModelFunctionFieldEquiv_algebraMap W) _).trans <|
    RingEquiv.subringCongr <| congrArg (fun P : Place K W.toAffine.FunctionField ↦
      P.integers.toSubring) (projModelCodimensionOnePointEquivPlace_apply W y).symm)
    fun c ↦ Subtype.ext <| by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply]
      refine (RingEquiv.coe_subringCongr_apply _ _).trans ?_
      simp only [AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Place.coe_integersEquivOfRingEquiv,
        Place.coe_algebraMap_constants, projModelFunctionFieldEquiv_algebraMap,
        RingEquiv.refl_apply]

/-- The isomorphism `projModelStalkAlgEquivIntegers` sends a germ to the image of its rational
function under `projModelFunctionFieldEquiv`. -/
@[simp]
theorem coe_projModelStalkAlgEquivIntegers (y : CodimensionOnePoint W.projModel)
    (a : W.projModel.presheaf.stalk (y : W.projModel)) :
    (projModelStalkAlgEquivIntegers W y a : W.toAffine.FunctionField) =
      W.projModelFunctionFieldEquiv (algebraMap _ W.projModel.functionField a) := by
  simp only [projModelStalkAlgEquivIntegers, AlgEquiv.ofCommutes_apply, RingEquiv.trans_apply,
    AlgEquiv.coe_toRingEquiv]
  refine (RingEquiv.coe_subringCongr_apply _ _).trans ?_
  rw [Place.coe_integersEquivOfRingEquiv, Scheme.coe_stalkToPlaceIntegersAlgEquiv]

/-- **The residue field of a point is the residue field of its place**: the `K`-algebra
isomorphism `κ(y) ≃ K(W)_P` induced by `projModelStalkAlgEquivIntegers`, for the place `P` of
`K(W)` attached to a codimension-one point `y` of `projModel W`. -/
noncomputable def projModelResidueFieldAlgEquiv (y : CodimensionOnePoint W.projModel) :
    W.projModel.residueField (y : W.projModel) ≃ₐ[K]
      (projModelCodimensionOnePointEquivPlace W y).ResidueField :=
  (W.projModel.toPlaceResidueFieldAlgEquiv (k := K) (y : W.projModel)).trans
    (IsLocalRing.ResidueField.mapAlgEquiv
      ((W.projModel.stalkToPlaceIntegersAlgEquiv (k := K) (y : W.projModel)).symm.trans
        (projModelStalkAlgEquivIntegers W y)))

/-- **Reduction at a point is reduction at its place**: the residue-field isomorphism
`projModelResidueFieldAlgEquiv` sends the residue at `y` of a germ to the residue at the place of
`y` of its rational function. -/
@[simp]
theorem projModelResidueFieldAlgEquiv_residue (y : CodimensionOnePoint W.projModel)
    (a : W.projModel.presheaf.stalk (y : W.projModel)) :
    projModelResidueFieldAlgEquiv W y (W.projModel.residue (y : W.projModel) a) =
      IsLocalRing.residue _ (projModelStalkAlgEquivIntegers W y a) := by
  rw [projModelResidueFieldAlgEquiv, AlgEquiv.trans_apply,
    Scheme.toPlaceResidueFieldAlgEquiv_residue, IsLocalRing.ResidueField.mapAlgEquiv_residue,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- **Germs that are units are the functions of order zero.** A nonzero germ at a
codimension-one point `y` of `projModel W` is a unit of the local ring exactly when its rational
function has order zero at the place of `y`. -/
theorem ord_projModelCodimensionOnePointEquivPlace_eq_zero_iff_isUnit
    (y : CodimensionOnePoint W.projModel) {a : W.projModel.presheaf.stalk (y : W.projModel)}
    (ha : a ≠ 0) :
    (projModelCodimensionOnePointEquivPlace W y).ord
        (W.projModelFunctionFieldEquiv (algebraMap _ W.projModel.functionField a)) = 0 ↔
      IsUnit a := by
  have hne : (projModelStalkAlgEquivIntegers W y a : W.toAffine.FunctionField) ≠ 0 := by
    simpa using ha
  rw [← isUnit_map_iff (projModelStalkAlgEquivIntegers W y) a, Place.isUnit_iff_ord_eq_zero _ hne,
    coe_projModelStalkAlgEquivIntegers]

/-- **Residue units at a place are reductions of local units.** If a function `f ∈ K(W)ˣ` of
order zero at the place of a codimension-one point `y` of `projModel W` is the rational function
of a germ `a` at `y`, then its residue unit at that place is the image of the residue of `a` in
`κ(y)` under `projModelResidueFieldAlgEquiv`. -/
theorem coe_residueUnit_projModelCodimensionOnePointEquivPlace
    (y : CodimensionOnePoint W.projModel) {f : W.toAffine.FunctionFieldˣ}
    (hf : (projModelCodimensionOnePointEquivPlace W y).ord (f : W.toAffine.FunctionField) = 0)
    {a : W.projModel.presheaf.stalk (y : W.projModel)}
    (ha : W.projModelFunctionFieldEquiv (algebraMap _ W.projModel.functionField a) = f) :
    ((projModelCodimensionOnePointEquivPlace W y).residueUnit f hf :
        (projModelCodimensionOnePointEquivPlace W y).ResidueField) =
      projModelResidueFieldAlgEquiv W y (W.projModel.residue (y : W.projModel) a) := by
  rw [Place.coe_residueUnit, projModelResidueFieldAlgEquiv_residue]
  congr 1
  exact Subtype.ext (by rw [coe_projModelStalkAlgEquivIntegers, ha])

/-- The zero section `O` of the projective model of an elliptic curve, as a codimension-one point:
a rational point of a curve has codimension one. -/
noncomputable def projModelZeroPoint : CodimensionOnePoint W.projModel :=
  ⟨W.projModelZero (IsLocalRing.closedPoint K), Scheme.IsCurveOver.coheight_section_eq_one K
    (by rw [over_projModel, projModelZero_projModelOver])⟩

/-- The point `O` is the image of the zero section. -/
@[simp]
theorem coe_projModelZeroPoint :
    (W.projModelZeroPoint : W.projModel) = W.projModelZero (IsLocalRing.closedPoint K) :=
  (rfl)

/-- The origin `projModelZeroPoint` has residue degree one over the base field. -/
theorem residueDegree_projModelZeroPoint :
    (W.projModel ↘ Spec (.of K)).residueDegree W.projModelZeroPoint = 1 := by
  rw [over_projModel, coe_projModelZeroPoint]
  exact residueDegree_eq_one_of_section
    W.projModelZero_projModelOver (IsLocalRing.closedPoint K)

/-- A codimension-one point on the chart `D₊(Z)` does not give the place at infinity: the
coordinate `x` is regular there, while it has a pole at infinity. -/
private theorem projModelCodimensionOnePointEquivPlace_ne_infinity
    (y : CodimensionOnePoint W.projModel)
    (hy : (y : W.projModel) ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)) :
    projModelCodimensionOnePointEquivPlace W y ≠ Place.infinity W.toAffine := by
  intro h
  -- the rational function `X / Z` on the chart `D₊(Z)` is the coordinate `x`
  let s := Proj.awayToSection W.toProjective.grading (W.toProjective.coord 2)
    (HomogeneousLocalization.Away.mk _ (W.toProjective.coord_mem_grading 2) 1
      (W.toProjective.coord 0) (by simpa using W.toProjective.coord_mem_grading 0))
  have hx : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (algebraMap (Polynomial K) W.toAffine.CoordinateRing Polynomial.X) ∈
        (projModelCodimensionOnePointEquivPlace W y).integers := by
    refine (mem_integers_projModelCodimensionOnePointEquivPlace_iff W y _).mpr
      ⟨W.projModel.presheaf.germ _ _ hy s, ?_⟩
    rw [Scheme.algebraMap_germ_eq_germToFunctionField,
      projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk]
    simp
  rw [h, Place.mem_integers_iff, Place.valuation_infinity,
    ← IsScalarTower.algebraMap_apply] at hx
  exact absurd hx (not_le.mpr W.toAffine.one_lt_infinityPlace_X)

/-- **The point `O` of the projective model is the place at infinity**: the codimension-one point
`O = [0 : 1 : 0]` corresponds to the place at infinity of `K(W)`. -/
@[simp]
theorem projModelCodimensionOnePointEquivPlace_projModelZeroPoint :
    projModelCodimensionOnePointEquivPlace W W.projModelZeroPoint = Place.infinity W.toAffine := by
  -- the point of the place at infinity lies off the chart `D₊(Z)`, so on the zero section
  set y := (projModelCodimensionOnePointEquivPlace W).symm (Place.infinity W.toAffine)
  have hy : (y : W.projModel) ∉
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := fun hy ↦
    projModelCodimensionOnePointEquivPlace_ne_infinity W y hy (Equiv.apply_symm_apply _ _)
  obtain ⟨p, hp⟩ := (W.mem_range_projModelZero_iff _).mpr hy
  have : W.projModelZeroPoint = y := Subtype.ext <| by
    rw [coe_projModelZeroPoint, ← hp, Subsingleton.elim p (IsLocalRing.closedPoint K)]
  rw [this, Equiv.apply_symm_apply]

/-- The valuation of the place of the point `O` is the valuation at infinity, read through the
identification of function fields. -/
theorem valuation_toPlace_projModelZeroPoint :
    (W.projModel.toPlace (k := K) (W.projModelZeroPoint : W.projModel)).valuation =
      (Affine.infinityPlace W.toAffine).comap
        (W.projModelFunctionFieldEquiv : W.projModel.functionField →+* _) := by
  have h := projModelCodimensionOnePointEquivPlace_projModelZeroPoint W
  rw [projModelCodimensionOnePointEquivPlace_apply] at h
  ext z
  have hz := congrArg (fun P ↦ P.valuation (W.projModelFunctionFieldEquiv z)) h
  rw [Valuation.comap_apply, RingHom.coe_coe]
  simpa only [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply,
    Place.valuation_infinity] using hz

/-- A Weierstrass point as a codimension-one point of residue degree one on the projective
model, using the place at the given point (the place at infinity for the origin). -/
noncomputable def projModelDegreeOnePoint (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    {x : CodimensionOnePoint W.projModel //
      (W.projModel ↘ Spec (.of K)).residueDegree x = 1} :=
  match P with
  | .zero => ⟨W.projModelZeroPoint, W.residueDegree_projModelZeroPoint⟩
  | .some x y h =>
    ⟨(W.projModelCodimensionOnePointEquivPlace).symm
      (Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.left)), by
        rw [← W.degree_projModelCodimensionOnePointEquivPlace, Equiv.apply_symm_apply,
          Place.degree_ofPrime, Affine.CoordinateRing.pointPlace.finrank_residueField_eq_one]⟩

/-- The point at infinity corresponds to `projModelZeroPoint`. -/
@[simp]
theorem coe_projModelDegreeOnePoint_zero :
    (W.projModelDegreeOnePoint .zero).val = W.projModelZeroPoint := by
  rw [projModelDegreeOnePoint]

/-- An affine point corresponds to the codimension-one point of its affine place. -/
@[simp]
theorem coe_projModelDegreeOnePoint_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    (W.projModelDegreeOnePoint (.some x y h)).val =
      W.projModelCodimensionOnePointEquivPlace.symm
        (Place.ofPrime K W.toAffine.FunctionField (Affine.CoordinateRing.pointPlace h.left)) := by
  rw [projModelDegreeOnePoint]

/-- **At rational points the two dictionaries agree**: the place of the point
`projModelDegreeOnePoint P` of `projModel W` is the degree-one place `pointEquivDegreeOnePlace P`
of the affine function-field theory. -/
@[simp]
theorem projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint (P : W.toAffine.Point) :
    projModelCodimensionOnePointEquivPlace W (W.projModelDegreeOnePoint P).val =
      (W.toAffine.pointEquivDegreeOnePlace P).val := by
  cases P with
  | zero =>
    rw [coe_projModelDegreeOnePoint_zero, projModelCodimensionOnePointEquivPlace_projModelZeroPoint,
      Affine.coe_pointEquivDegreeOnePlace_zero]
  | some x y h =>
    rw [coe_projModelDegreeOnePoint_some, Equiv.apply_symm_apply,
      Affine.coe_pointEquivDegreeOnePlace_some]

end WeierstrassCurve
