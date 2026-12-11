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
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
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
* `WeierstrassCurve.projModelZeroPoint`: the zero section `O`, as a codimension-one point.
* `WeierstrassCurve.projModelCodimensionOnePointEquivPlace_projModelZeroPoint`: the place of `O` is
  the place at infinity.
* `WeierstrassCurve.coe_projModelCodimensionOnePointEquivPlace_symm_ofPrime`: the point of the
  place of a height-one prime `𝔭` of `K[W]` is the image of `𝔭` under the tautological point.
* `WeierstrassCurve.coe_projModelPointsEquiv_symm_apply`: the section of a point `P` of `W` passes
  through `projModelDegreeOnePoint P`.
* `WeierstrassCurve.projModelPoint_id_apply`: the same in projective coordinates, through
  `WeierstrassCurve.Projective.Point.toAffine`.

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
  rw [Valuation.comap_apply, RingEquiv.coe_toRingHom]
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
  obtain ⟨y, hy, hyv⟩ := CodimensionOnePoint.exists_toPlace_eq_of_lift Fact.out v _ hlK
  have hy' : W.projModelCodimensionOnePointEquivPlace.symm
      (Place.ofPrime K W.toAffine.FunctionField 𝔭) = y := by
    rw [Equiv.symm_apply_eq, projModelCodimensionOnePointEquivPlace_apply, hyv, hv,
      Equiv.apply_symm_apply]
  -- the closed point of `Spec 𝒪_v` goes to the prime of the functions vanishing at `v`, that is `𝔭`
  have hmem (r : W.toAffine.CoordinateRing) :
      φ r ∈ IsLocalRing.maximalIdeal v.integers ↔ r ∈ 𝔭.asIdeal := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Place.isUnit_iff_valuation_eq_one,
      ← Place.valuation_ofPrime_algebraMap_lt_one_iff K W.toAffine.FunctionField]
    have hval : v.valuation (φ r : W.projModel.functionField) =
        (Place.ofPrime K W.toAffine.FunctionField 𝔭).valuation
          (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r) := by
      simp [hv, φ]
    rw [hval]
    exact ⟨fun h ↦ lt_of_le_of_ne ((Place.mem_integers_iff _).mp
      (Place.algebraMap_mem_integers_ofPrime K _ 𝔭 r)) h, ne_of_lt⟩
  rw [hy', hy]
  -- a point of `Spec` is its prime ideal, and `Spec.map φ` acts by `Ideal.comap φ`
  exact (Scheme.Hom.comp_apply _ _ _).trans
    (congrArg _ (PrimeSpectrum.ext (Ideal.ext fun r ↦ hmem r)))

/-- **The section of a point passes through the point of its place.** The section of the
structure morphism of `projModel W` corresponding to `P : W.toAffine.Point` under
`projModelPointsEquiv` sends the point of `Spec K` to `projModelDegreeOnePoint P`, the
codimension-one point of the place of `P`. -/
theorem coe_projModelPointsEquiv_symm_apply (P : W.toAffine.Point) (s : Spec (.of K)) :
    (W.projModelPointsEquiv.symm P).val s = (W.projModelDegreeOnePoint P).val := by
  cases P with
  | zero =>
    have hs : (W.projModelPointsEquiv.symm 0).val = W.projModelZero :=
      congrArg Subtype.val (W.projModelPointsEquiv.symm_apply_eq.mpr
        W.projModelPointsEquiv_projModelZero.symm)
    rw [coe_projModelDegreeOnePoint_zero, coe_projModelZeroPoint,
      show (.zero : W.toAffine.Point) = 0 from rfl, hs]
    exact congrArg (fun t ↦ W.projModelZero t) (Subsingleton.elim _ _)
  | some x y h =>
    have h' : (Affine.baseChange W.toAffine K).toAffine.Equation x y := by
      rw [show Affine.baseChange W.toAffine K = W.toAffine from map_id _]; exact h.1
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
theorem projModelPoint_id_apply {P : Fin 3 → K}
    (hP : (W.toProjective.map (RingHom.id K)).Equation P) {i : Fin 3} (hi : IsUnit (P i))
    (s : Spec (.of K)) :
    W.projModelPoint (RingHom.id K) hP hi s =
      (W.projModelDegreeOnePoint (Projective.Point.toAffine W.toProjective P)).val := by
  have h := W.coe_projModelPointsEquiv_symm_apply
    (W.projModelPointsEquiv ⟨W.projModelPoint (RingHom.id K) hP hi, by simp⟩) s
  rwa [Equiv.symm_apply_apply, projModelPointsEquiv_projModelPoint] at h

end WeierstrassCurve
