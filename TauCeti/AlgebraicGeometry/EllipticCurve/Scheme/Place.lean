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
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.TautologicalPoint
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Residue
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv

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

On the chart `D₊(Z)`, the image of the tautological point `Spec K[W] ⟶ projModel W`, the
correspondence is the one between height-one primes of the coordinate ring `K[W]` and the places
finite on `K[W]`: a lift of the generic point to the valuation ring of the place of a prime `𝔭`
factors through `Spec K[W]`, and sends the closed point to `𝔭`. Consequently the sections of the
structure morphism, which `projModelPointsEquiv` identifies with the points of `W`, pass through
the points `projModelDegreeOnePoint` defined by places: the section of `P` meets
`projModelDegreeOnePoint P`.

## Main declarations

* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace`: the codimension-one points of
  `projModel W` are the places of `K(W)`;
* `WeierstrassCurve.mem_integers_projModelCodimensionOnePointEquivPlace_iff`: the valuation ring
  of the place of a point is its local ring;
* `WeierstrassCurve.degree_projModelCodimensionOnePointEquivPlace`: the degree of the place of a
  point is its residue degree.
* `WeierstrassCurve.ord_projModelCodimensionOnePointEquivPlace`: the order at the place of a point
  is the order of vanishing at the point.
* `WeierstrassCurve.domCongr_projModelCodimensionOnePointEquivPlace_principal`: principal divisors
  on `projModel W` are the principal divisors of `K(W)`.
* `WeierstrassCurve.projModelStalkAlgEquivIntegers` and
  `WeierstrassCurve.projModelResidueFieldAlgEquiv`: the local ring and the residue field of a point
  are the valuation ring and the residue field of its place, as `K`-algebras;
* `WeierstrassCurve.coe_residueUnit_projModelCodimensionOnePointEquivPlace`: residue units at the
  place of a point are reductions of local units.
* `WeierstrassCurve.projModelZeroPoint`: the zero section `O`, as a codimension-one point. This
  point and its residue degree (`WeierstrassCurve.residueDegree_projModelZeroPoint`) need no
  ellipticity.
* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace_projModelZeroPoint`: the place of `O` is
  the place at infinity.
* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint`: the place of
  the point of a rational point `P` is `pointEquivDegreeOnePlace P`.
* `WeierstrassCurve.valuation_toPlace_projModelDegreeOnePoint`: the same for valuations on the
  function field of `projModel W`.
* `WeierstrassCurve.coe_projModelCodimensionOnePointEquivPlace_symm_ofPrime`: the point of the
  place of a height-one prime `𝔭` of `K[W]` is the image of `𝔭` under the tautological point.
* `WeierstrassCurve.coe_projModelPointsEquiv_symm_apply`: the section of a point `P` of `W` passes
  through `projModelDegreeOnePoint P`.
* `WeierstrassCurve.projModelPoint_id_apply`: the same in projective coordinates, through
  `WeierstrassCurve.Projective.Point.toAffine`.
* `WeierstrassCurve.exists_principalDivisor_eq_sum_zsmul_iff`: on `projModel W`, the divisor
  `∑ nᵢ ([Pᵢ] - [O])` is principal exactly when `∑ nᵢ Pᵢ = O`.
* `WeierstrassCurve.exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff`: on `projModel W`, the
  divisor `[P] - [Q]` is principal exactly when `P = Q`.
* `WeierstrassCurve.exists_principalDivisor_eq_ofPoint_sub_ofPoint_projModelZeroPoint_iff`: on
  `projModel W`, the divisor `[P] - [O]` is principal exactly when `P = O`.
* `WeierstrassCurve.principalDivisor_eq_of_eq_genericX_sub_algebraMap`: the function `x - x₀`
  has divisor `[P] + [-P] - 2[O]` on `projModel W`.
* `WeierstrassCurve.principalDivisor_eq_two_zsmul_of_eq_genericX_sub_algebraMap`: for `P` of order
  two, the function `x - x₀` has divisor `2([P] - [O])` on `projModel W`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Section 6, and Chapter II, Section 6.
* [Stacks Project, Theorem 53.2.6](https://stacks.math.columbia.edu/tag/0BY1).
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

-- Transport rules run before `Finsupp.domCongr_apply` expands the divisor reindexing.
/-- **Principal divisors on the projective model are principal divisors of `K(W)`**: reindexing
along `projModelCodimensionOnePointEquivPlace` sends the divisor of a rational function `z` on
`projModel W` to the divisor of its image in `K(W)` under `projModelFunctionFieldEquiv`. -/
@[simp↓]
theorem domCongr_projModelCodimensionOnePointEquivPlace_principal
    (z : W.projModel.functionFieldˣ) :
    Finsupp.domCongr (projModelCodimensionOnePointEquivPlace W)
        ((AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
          (Additive.ofMul z)) =
      Divisor.principal W.toAffine.isFunctionField
        (Units.map W.projModelFunctionFieldEquiv z) := by
  rw [projModelCodimensionOnePointEquivPlace, ← Finsupp.domCongr_trans, AddEquiv.trans_apply,
    ← SchemeWeilDivisor.equivFunctionFieldDivisor_eq_domCongr,
    SchemeWeilDivisor.equivFunctionFieldDivisor_principal _ _
      (isFunctionField_functionField_projModel W),
    Divisor.domCongr_equivOfRingEquiv_principal _ _ _ _ W.toAffine.isFunctionField]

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

/-- The zero section `O` of the projective model of a Weierstrass cubic over a field, as a
codimension-one point: a rational point of a curve has codimension one. -/
noncomputable def projModelZeroPoint : CodimensionOnePoint W.projModel :=
  ⟨W.projModelZero (IsLocalRing.closedPoint K), Scheme.IsCurveOver.coheight_section_eq_one K
    (by rw [over_projModel, projModelZero_projModelOver])⟩

omit [W.IsElliptic] in
/-- The point `O` is the image of the zero section. -/
@[simp]
theorem coe_projModelZeroPoint :
    (W.projModelZeroPoint : W.projModel) = W.projModelZero (IsLocalRing.closedPoint K) :=
  (rfl)

omit [W.IsElliptic] in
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

/-- **The principal-divisor criterion on rational points of the projective model**
(Silverman III.3.5): the divisor `∑ nᵢ ([Pᵢ] - [O])` on `projModel W` is the divisor of a
function exactly when `∑ nᵢ Pᵢ = O`. -/
theorem exists_principalDivisor_eq_sum_zsmul_iff [DecidableEq K] {ι : Type*} (s : Finset ι)
    (n : ι → ℤ) (P : ι → W.toAffine.Point) :
    (∃ z : W.projModel.functionFieldˣ,
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
          (Additive.ofMul z) =
        ∑ i ∈ s, n i • (AlgebraicGeometry.WeilDivisor.ofPoint
            (W.projModelDegreeOnePoint (P i)).val -
          AlgebraicGeometry.WeilDivisor.ofPoint W.projModelZeroPoint)) ↔
      ∑ i ∈ s, n i • P i = 0 := by
  classical
  have key (z : W.projModel.functionFieldˣ) :
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
          (Additive.ofMul z) =
        ∑ i ∈ s, n i • (AlgebraicGeometry.WeilDivisor.ofPoint
            (W.projModelDegreeOnePoint (P i)).val -
          AlgebraicGeometry.WeilDivisor.ofPoint W.projModelZeroPoint) ↔
      Divisor.principal W.toAffine.isFunctionField (Units.map W.projModelFunctionFieldEquiv z) =
        ∑ i ∈ s, n i • (AlgebraicGeometry.WeilDivisor.ofPoint
            (W.toAffine.pointEquivDegreeOnePlace (P i)).val -
          AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W.toAffine)) := by
    rw [← (Finsupp.domCongr (projModelCodimensionOnePointEquivPlace W)).injective.eq_iff]
    simp only [domCongr_projModelCodimensionOnePointEquivPlace_principal, map_sum, map_zsmul,
      map_sub, AlgebraicGeometry.WeilDivisor.domCongr_ofPoint,
      projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
      projModelCodimensionOnePointEquivPlace_projModelZeroPoint]
  rw [← W.toAffine.exists_principal_eq_sum_zsmul_iff s n P]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨_, (key z).1 hz⟩, fun ⟨z, hz⟩ ↦ ⟨Units.map
    (W.projModelFunctionFieldEquiv.symm : W.toAffine.FunctionField →* W.projModel.functionField) z,
    (key _).2 ?_⟩⟩
  rw [← hz]
  exact congrArg _ (Units.ext (by simp))

/-- **Abel's criterion for two points on the projective model**: a rational function on
`projModel W` has divisor `[P] - [Q]`, for the codimension-one points of `P` and `Q`, exactly
when `P = Q`. -/
theorem exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff (P Q : W.toAffine.Point) :
    (∃ z : W.projModel.functionFieldˣ,
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
          (Additive.ofMul z) =
        AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint P).val -
          AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint Q).val) ↔ P = Q := by
  classical
  simpa [← sub_eq_add_neg, sub_sub_sub_cancel_right, sub_eq_zero] using
    W.exists_principalDivisor_eq_sum_zsmul_iff {true, false}
      (fun b : Bool ↦ if b then 1 else -1) (fun b ↦ if b then P else Q)

/-- **Abel's criterion for a single point on the projective model**: a rational function on
`projModel W` has divisor `[P] - [O]`, for the codimension-one points of `P` and of the zero section
`O`, exactly when `P = O`. -/
theorem exists_principalDivisor_eq_ofPoint_sub_ofPoint_projModelZeroPoint_iff
    (P : W.toAffine.Point) :
    (∃ z : W.projModel.functionFieldˣ,
      (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
          (Additive.ofMul z) =
        AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint P).val -
          AlgebraicGeometry.WeilDivisor.ofPoint W.projModelZeroPoint) ↔ P = 0 := by
  simpa only [Affine.Point.zero_def, coe_projModelDegreeOnePoint_zero] using
    W.exists_principalDivisor_eq_ofPoint_sub_ofPoint_iff P 0

/-- **The divisor of a vertical line on the projective model**: for a point `P = (x₀, y₀)`, the
rational function on `projModel W` corresponding to `x - x₀` has divisor `[P] + [-P] - 2[O]`, for
the codimension-one points of `P`, `-P` and the zero section `O`. -/
theorem principalDivisor_eq_of_eq_genericX_sub_algebraMap {x y : K}
    (h : W.toAffine.Nonsingular x y) {z : W.projModel.functionFieldˣ}
    (hz : W.projModelFunctionFieldEquiv z =
      W.toAffine.genericX - algebraMap K W.toAffine.FunctionField x) :
    (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
        (Additive.ofMul z) =
      AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint (.some x y h)).val +
        AlgebraicGeometry.WeilDivisor.ofPoint (W.projModelDegreeOnePoint (-.some x y h)).val -
        (2 : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint W.projModelZeroPoint := by
  apply (Finsupp.domCongr (projModelCodimensionOnePointEquivPlace W)).injective
  simp only [domCongr_projModelCodimensionOnePointEquivPlace_principal, map_sub, map_add,
    map_zsmul, AlgebraicGeometry.WeilDivisor.domCongr_ofPoint,
    projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint,
    projModelCodimensionOnePointEquivPlace_projModelZeroPoint]
  exact W.toAffine.principal_eq_of_eq_genericX_sub_algebraMap h
    (by rw [Units.coe_map, MonoidHom.coe_ofClass, hz])

/-- **The divisor of a vertical line through a point of order two, on the projective model**: for
a point `P = (x₀, y₀)` with `-P = P`, the rational function on `projModel W` corresponding to
`x - x₀` has divisor `2([P] - [O])`, for the codimension-one points of `P` and of the zero section
`O`. -/
theorem principalDivisor_eq_two_zsmul_of_eq_genericX_sub_algebraMap {x y : K}
    (h : W.toAffine.Nonsingular x y) (hP : -Affine.Point.some x y h = Affine.Point.some x y h)
    {z : W.projModel.functionFieldˣ}
    (hz : W.projModelFunctionFieldEquiv z =
      W.toAffine.genericX - algebraMap K W.toAffine.FunctionField x) :
    (AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme W.projModel).principalDivisor
        (Additive.ofMul z) =
      (2 : ℤ) • (AlgebraicGeometry.WeilDivisor.ofPoint
          (W.projModelDegreeOnePoint (.some x y h)).val -
        AlgebraicGeometry.WeilDivisor.ofPoint W.projModelZeroPoint) := by
  rw [W.principalDivisor_eq_of_eq_genericX_sub_algebraMap h hz, hP]
  abel

/-- The valuation of the place of the point `projModelDegreeOnePoint P` is the valuation of the
degree-one place `pointEquivDegreeOnePlace P`, read through the identification of function
fields. -/
theorem valuation_toPlace_projModelDegreeOnePoint (P : W.toAffine.Point) :
    (W.projModel.toPlace (k := K) ((W.projModelDegreeOnePoint P).val : W.projModel)).valuation =
      (W.toAffine.pointEquivDegreeOnePlace P).val.valuation.comap
        (W.projModelFunctionFieldEquiv : W.projModel.functionField →+* _) := by
  have h := W.projModelCodimensionOnePointEquivPlace_projModelDegreeOnePoint P
  rw [projModelCodimensionOnePointEquivPlace_apply] at h
  ext z
  have hz := congrArg (fun v ↦ v.valuation (W.projModelFunctionFieldEquiv z)) h
  simpa only [Place.valuation_equivOfRingEquiv, RingEquiv.symm_apply_apply, Valuation.comap_apply,
    RingHom.coe_coe] using hz

/-- The valuation of the place of the point `O` is the valuation at infinity, read through the
identification of function fields. -/
theorem valuation_toPlace_projModelZeroPoint :
    (W.projModel.toPlace (k := K) (W.projModelZeroPoint : W.projModel)).valuation =
      (Affine.infinityPlace W.toAffine).comap
        (W.projModelFunctionFieldEquiv : W.projModel.functionField →+* _) := by
  simpa only [coe_projModelDegreeOnePoint_zero, Affine.coe_pointEquivDegreeOnePlace_zero,
    Place.valuation_infinity] using W.valuation_toPlace_projModelDegreeOnePoint .zero

/-- **On the chart `D₊(Z)`, the point of a prime is the point of its place.** For a height-one
prime `𝔭` of the affine coordinate ring `K[W]`, the codimension-one point of `projModel W` whose
place is `Place.ofPrime 𝔭` is the image of `𝔭` under the tautological point `Spec K[W] ⟶ E`. -/
theorem coe_projModelCodimensionOnePointEquivPlace_symm_ofPrime
    (𝔭 : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing) :
    (W.projModelCodimensionOnePointEquivPlace.symm
        (Place.ofPrime K W.toAffine.FunctionField 𝔭) : W.projModel) =
      W.tautologicalPoint ⟨𝔭.asIdeal, 𝔭.isPrime⟩ := by
  -- the place of `𝔭`, read on the function field of `E`
  set v : Place K W.projModel.functionField :=
    (Place.equivOfRingEquiv (RingEquiv.refl K) W.projModelFunctionFieldEquiv
      (projModelFunctionFieldEquiv_algebraMap W)).symm
      (Place.ofPrime K W.toAffine.FunctionField 𝔭) with hv
  -- the coordinate ring lies in its valuation ring
  let φ : W.toAffine.CoordinateRing →+* v.integers :=
    ((W.projModelFunctionFieldEquiv.symm : W.toAffine.FunctionField →+*
      W.projModel.functionField).comp
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField)).codRestrict
      v.integers fun r ↦ by
        rw [Place.mem_integers_iff, hv, Place.valuation_equivOfRingEquiv_symm]
        simpa using Place.algebraMap_mem_integers_ofPrime K W.toAffine.FunctionField 𝔭 r
  have hφ : (algebraMap v.integers W.projModel.functionField).comp φ =
      (W.projModelFunctionFieldEquiv.symm : W.toAffine.FunctionField →+*
        W.projModel.functionField).comp
          (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    RingHom.ext fun _ ↦ rfl
  have hEE : (W.projModelFunctionFieldEquiv.symm : W.toAffine.FunctionField →+*
      W.projModel.functionField).comp (W.projModelFunctionFieldEquiv :
        W.projModel.functionField →+* W.toAffine.FunctionField) = RingHom.id _ :=
    RingHom.ext W.projModelFunctionFieldEquiv.symm_apply_apply
  -- so `Spec 𝒪_v ⟶ Spec K[W] ⟶ E` lifts the generic point, and its closed point is that of `v`
  have hlK : Spec.map (CommRingCat.ofHom (algebraMap v.integers W.projModel.functionField)) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ W.tautologicalPoint =
        W.projModel.fromSpecStalk (genericPoint W.projModel) := by
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hφ, CommRingCat.ofHom_comp,
      Spec.map_comp, Category.assoc, SpecMap_algebraMap_tautologicalPoint,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hEE, CommRingCat.ofHom_id, Spec.map_id,
      Category.id_comp]
  obtain ⟨y, hy, hyv⟩ := CodimensionOnePoint.exists_toPlace_eq_of_lift Fact.out v _
    (hlK.trans (_root_.AlgebraicGeometry.Scheme.fromSpecFunctionField_def _).symm)
  have hy' : W.projModelCodimensionOnePointEquivPlace.symm
      (Place.ofPrime K W.toAffine.FunctionField 𝔭) = y := by
    rw [Equiv.symm_apply_eq, projModelCodimensionOnePointEquivPlace_apply, hyv, hv,
      Equiv.apply_symm_apply]
  -- the closed point of `Spec 𝒪_v` goes to the prime of the functions vanishing at `v`, that is `𝔭`
  have hmem (r : W.toAffine.CoordinateRing) :
      φ r ∈ IsLocalRing.maximalIdeal v.integers ↔ r ∈ 𝔭.asIdeal := by
    have hval : v.valuation (φ r : W.projModel.functionField) =
        (Place.ofPrime K W.toAffine.FunctionField 𝔭).valuation
          (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r) := by
      simp [hv, φ]
    rw [Place.mem_maximalIdeal_iff_valuation_lt_one, hval,
      Place.valuation_ofPrime_algebraMap_lt_one_iff]
  rw [hy', hy]
  -- a point of `Spec` is its prime ideal, and `Spec.map φ` acts by `Ideal.comap φ`
  exact (Scheme.Hom.comp_apply _ _ _).trans
    (congrArg _ (PrimeSpectrum.ext (Ideal.ext fun r ↦ hmem r)))

/-- **The section of a point passes through the point of its place.** The section of the
structure morphism of `projModel W` corresponding to `P : W.toAffine.Point` under
`projModelPointsEquiv` sends the point of `Spec K` to `projModelDegreeOnePoint P`, the
codimension-one point of the place of `P`. -/
@[simp]
theorem coe_projModelPointsEquiv_symm_apply (P : W.toAffine.Point) (s : Spec (.of K)) :
    (W.projModelPointsEquiv.symm P).val s = (W.projModelDegreeOnePoint P).val := by
  cases P with
  | zero =>
    rw [coe_projModelDegreeOnePoint_zero, coe_projModelZeroPoint, ← Affine.Point.zero_def,
      projModelPointsEquiv_symm_zero]
    exact congrArg (fun t ↦ W.projModelZero t) (Subsingleton.elim _ _)
  | some x y h =>
    have h' : (Affine.baseChange W.toAffine K).toAffine.Equation x y := by
      rw [Affine.baseChange_self]; exact h.1
    -- the section is `Spec` of evaluation at `(x, y)`, whose kernel is the ideal of the point
    have hker : Ideal.comap (Affine.CoordinateRing.evalAlgHom h' :
        W.toAffine.CoordinateRing →+* K) s.asIdeal =
          (Affine.CoordinateRing.pointPlace h.1).asIdeal := by
      have := s.isPrime
      rw [Ideal.eq_bot_of_prime s.asIdeal, ← RingHom.ker_eq_comap_bot,
        Affine.CoordinateRing.ker_evalAlgHom_eq_XYIdeal h',
        Affine.CoordinateRing.pointPlace_asIdeal]
    have hs : (W.projModelPointsEquiv.symm (.some x y h)).val = W.projModelAffinePoint h.1 :=
      congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr
        (W.projModelPointsEquiv_projModelAffinePoint h).symm)
    rw [hs, coe_projModelDegreeOnePoint_some,
      coe_projModelCodimensionOnePointEquivPlace_symm_ofPrime,
      ← SpecMap_evalAlgHom_tautologicalPoint W h.1, Scheme.Hom.comp_apply]
    exact congrArg _ (PrimeSpectrum.ext hker)

/-- **In projective coordinates**, the section `[P₀ : P₁ : P₂]` of the structure morphism of
`projModel W` sends the point of `Spec K` to `projModelDegreeOnePoint` of the point
`Projective.Point.toAffine W P` of `W`: the place at infinity if `P₂ = 0`, and the place of
`(P₀ / P₂, P₁ / P₂)` otherwise. -/
@[simp]
theorem projModelPoint_id_apply {P : Fin 3 → K}
    (hP : (W.toProjective.map (RingHom.id K)).Equation P) {i : Fin 3} (hi : IsUnit (P i))
    (s : Spec (.of K)) :
    W.projModelPoint (RingHom.id K) hP hi s =
      (W.projModelDegreeOnePoint (Projective.Point.toAffine W.toProjective P)).val := by
  have h := W.coe_projModelPointsEquiv_symm_apply
    (W.projModelPointsEquiv ⟨W.projModelPoint (RingHom.id K) hP hi, by simp⟩) s
  rwa [Equiv.symm_apply_apply, projModelPointsEquiv_projModelPoint] at h

end WeierstrassCurve
