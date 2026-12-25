/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.FieldTheory.FunctionField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Chart.Affine

/-!
# The function field of the projective Weierstrass model

For a Weierstrass curve `W` over an integral domain `R`, the projective Weierstrass model
`W.projModel` is an integral scheme. This file identifies its function field with the function
field `W.toAffine.FunctionField` of the affine Weierstrass equation, the fraction field of the
affine coordinate ring `R[x, y] ⧸ (W(x, y))`. No ellipticity hypothesis is needed.

## Main definitions

* `WeierstrassCurve.projModelFunctionFieldEquiv`: the isomorphism
  `W.projModel.functionField ≃+* W.toAffine.FunctionField`.
* `WeierstrassCurve.projModelFunctionFieldAlgebra`: the transported `R`-algebra structure on
  `W.projModel.functionField`.
* `WeierstrassCurve.projModelFunctionFieldAlgEquiv`: the comparison as an `R`-algebra equivalence.
* `WeierstrassCurve.projModelFunctionFieldBaseAlgEquiv`: the comparison as an `R`-algebra
  equivalence for the algebra structure `Scheme.functionFieldBaseAlgebra` defined by the structure
  morphism `projModel W ⟶ Spec R`.

## Main results

* `WeierstrassCurve.nonempty_basicOpen_coord_two`: over a nontrivial ring, the standard affine
  chart `D₊(Z)` of the projective model is nonempty.
* `WeierstrassCurve.projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk`: the
  isomorphism sends the rational function `p(X, Y, Z) / Zⁿ` on the chart `D₊(Z)` to `p(x, y, 1)`.
* `WeierstrassCurve.projModelFunctionFieldEquiv_baseRingToFunctionField`: the isomorphism respects
  the constants pulled back along the structure morphism `projModel W ⟶ Spec R`.
* `WeierstrassCurve.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk`: through the isomorphism,
  the generic point `Spec K(E) ⟶ E` of the projective model is the point with homogeneous
  coordinates `[x : y : 1]`, where `x` and `y` are the affine coordinates in
  `W.toAffine.FunctionField`.

* `WeierstrassCurve.functionFieldAlgHom_genericX_mul_of_genericPoint`: for a dominant morphism to
  the projective model that sends the generic point to `[P₀ : P₁ : P₂]` with `P₂` invertible, the
  pullback of `x` is `P₀ / P₂`.
* `WeierstrassCurve.isFunctionField_functionField_projModel`: over a field `K`, the function field
  `K(E)` of the projective model is an algebraic function field of one variable over `K`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], I.1 and I.2.

## Provenance

Adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
`c3415f32a313e19ace43e05479aeaa0d56ca287a`, file
`projects/ModularCurves/ModularCurves/EllipticCurve/MulByHomDegree.lean`, declaration
`ModularCurves.EllipticCurve.projModelFunctionFieldEquiv`, which treats elliptic curves over a
field and takes its `Z`-chart identification `coordRingToZSection` from `ModelVariableChange.lean`
in the same directory; here the base is any integral domain, no ellipticity is assumed, and the
chart identification is built on `WeierstrassCurve.Projective.awayEquivChartRing`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

private noncomputable def awayEquivCoordinateRing :
    Away W.toProjective.grading (W.toProjective.coord 2) ≃+* W.toAffine.CoordinateRing :=
  -- the degree-zero part `A_(Z)` is the chart ring `R[X, Y, Z] ⧸ (W(X, Y, Z), Z - 1)` of `D₊(Z)`,
  -- which is the affine coordinate ring
  (W.toProjective.awayEquivChartRing 2).trans
    W.toProjective.chartRingTwoEquivCoordinateRing.toRingEquiv

private noncomputable def chartSectionsEquivCoordinateRing :
    Γ(W.projModel, Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)) ≃+*
      W.toAffine.CoordinateRing :=
  -- the sections of the projective model over the chart `D₊(Z)` are the degree-zero part `A_(Z)`
  (Proj.basicOpenIsoAway _ _ (W.toProjective.coord_mem_grading 2) one_pos).commRingCatIsoToRingEquiv
    |>.symm.trans W.awayEquivCoordinateRing

private theorem chartSectionsEquivCoordinateRing_awayToSection
    (z : Away W.toProjective.grading (W.toProjective.coord 2)) :
    W.chartSectionsEquivCoordinateRing (Proj.awayToSection _ _ z) = W.awayEquivCoordinateRing z :=
  -- `Proj.awayToSection` is the forward map of `Proj.basicOpenIsoAway`, whose inverse cancels it
  congrArg W.awayEquivCoordinateRing ((Proj.basicOpenIsoAway _ _
    (W.toProjective.coord_mem_grading 2) one_pos).commRingCatIsoToRingEquiv.symm_apply_apply z)

/-- Over a nontrivial ring, the standard affine chart `D₊(Z)` of the projective Weierstrass model
is nonempty. -/
instance nonempty_basicOpen_coord_two [Nontrivial R] :
    Nonempty (Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)) :=
  -- the chart is the spectrum of `A_(Z)`, which is the nonzero affine coordinate ring
  .map (Proj.basicOpenIsoSpec _ _ (W.toProjective.coord_mem_grading 2) one_pos).inv.base <|
    PrimeSpectrum.nonempty_iff_nontrivial.mpr W.awayEquivCoordinateRing.toEquiv.nontrivial

private instance [IsDomain R] :
    IsFractionRing Γ(W.projModel, Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2))
      W.projModel.functionField :=
  -- the function field of the projective model is the fraction field of the sections over the
  -- affine chart `D₊(Z)`, a nonempty affine open of the integral scheme `W.projModel`
  functionField_isFractionRing_of_isAffineOpen _ _ <|
    Proj.isAffineOpen_basicOpen _ _ (W.toProjective.coord_mem_grading 2) one_pos

/-- Over an integral domain, the isomorphism between the function field of the projective
Weierstrass model and the function field `W.toAffine.FunctionField` of the affine Weierstrass
equation. On the chart `D₊(Z)` it sends `p(X, Y, Z) / Zⁿ` to `p(x, y, 1)`, where `x` and `y` are
the affine coordinates (`projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk`). -/
noncomputable def projModelFunctionFieldEquiv [IsDomain R] :
    W.projModel.functionField ≃+* W.toAffine.FunctionField :=
  -- the sections over the affine chart `D₊(Z)` form the degree-zero part `A_(Z)`, which is the
  -- chart ring `R[X, Y, Z] ⧸ (W, Z - 1)` and, setting `Z = 1`, the affine coordinate ring; the
  -- function field of an integral scheme is the fraction field of the sections over any nonempty
  -- affine open, so both sides are fraction fields of the same ring
  IsFractionRing.ringEquivOfRingEquiv W.chartSectionsEquivCoordinateRing

/-- The algebra structure on the projective function field transported from the affine
function field. -/
noncomputable instance projModelFunctionFieldAlgebra [IsDomain R] :
    Algebra R W.projModel.functionField := by
  let f : R →+* W.projModel.functionField :=
    W.projModelFunctionFieldEquiv.symm.toRingHom.comp (algebraMap R W.toAffine.FunctionField)
  exact f.toAlgebra

/-- The function-field comparison between the projective model and the affine equation, as an
equivalence of `R`-algebras. -/
noncomputable def projModelFunctionFieldAlgEquiv [IsDomain R] :
    W.projModel.functionField ≃ₐ[R] W.toAffine.FunctionField :=
  AlgEquiv.ofCommutes (e := W.projModelFunctionFieldEquiv) (by
    intro x
    -- The transported algebra map is the affine algebra map followed by the inverse comparison.
    -- Expose that composite so the ring equivalence and its inverse cancel by `simp`.
    change W.projModelFunctionFieldEquiv
      (W.projModelFunctionFieldEquiv.symm (algebraMap R W.toAffine.FunctionField x)) = _
    simp)

/-- The underlying ring equivalence of the algebra comparison is the original function-field
comparison. -/
@[simp]
theorem projModelFunctionFieldAlgEquiv_toRingEquiv [IsDomain R] :
    W.projModelFunctionFieldAlgEquiv.toRingEquiv = W.projModelFunctionFieldEquiv :=
  (rfl)

/-- On the standard affine chart `D₊(Z)`, `projModelFunctionFieldEquiv` sends the rational
function `p(X, Y, Z) / Zⁿ`, for `p` whose class in the homogeneous coordinate ring has degree `n`,
to `p(x, y, 1)`, where `x` and `y` are the classes of the affine coordinates in
`W.toAffine.CoordinateRing`. -/
@[simp]
theorem projModelFunctionFieldEquiv_germToFunctionField_awayToSection_mk [IsDomain R] {n : ℕ}
    {p : MvPolynomial (Fin 3) R} (hp : Ideal.Quotient.mk _ p ∈ W.toProjective.grading (n • 1)) :
    -- the section is not indexed: the type arguments of its coercion mention
    -- `↑(CommRingCat.of (Away _ _))`, which `simp` reduces to `Away _ _` before rewriting
    W.projModelFunctionFieldEquiv (W.projModel.germToFunctionField _ (no_index
      (Proj.awayToSection _ _ (Away.mk _ (W.toProjective.coord_mem_grading 2) n _ hp)))) =
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (aeval ![Affine.CoordinateRing.mk W.toAffine (Polynomial.C Polynomial.X),
        Affine.CoordinateRing.mk W.toAffine Polynomial.X, 1] p) :=
  -- the germ map is the algebra map of the fraction field structure
  (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans <| congrArg _ <|
    (W.chartSectionsEquivCoordinateRing_awayToSection _).trans <|
      (congrArg W.toProjective.chartRingTwoEquivCoordinateRing
        (W.toProjective.awayEquivChartRing_mk 2 hp)).trans
        (W.toProjective.chartRingTwoEquivCoordinateRing_mk p)

-- The inclusion `Spec Γ(E, D₊(Z)) ⟶ E` of the affine chart `D₊(Z)` is `Spec` of the identification
-- `A_(Z) ≅ Γ(E, D₊(Z))` followed by the chart `Spec A_(Z) ⟶ E`.
private theorem fromSpec_basicOpen_coord_two
    (hU : IsAffineOpen (Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2))) :
    hU.fromSpec = Spec.map (Proj.awayToSection _ _) ≫ Proj.awayι W.toProjective.grading
      (W.toProjective.coord 2) (W.toProjective.coord_mem_grading 2) one_pos := by
  have : IsIso (Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)).toSpecΓ := by
    rw [← hU.isoSpec_hom]
    infer_instance
  -- both sides precomposed with the isomorphism `D₊(Z) ⟶ Spec Γ(E, D₊(Z))` are the inclusion
  rw [← cancel_epi (Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)).toSpecΓ,
    hU.toSpecΓ_fromSpec,
    ← Proj.basicOpenIsoSpec_inv_ι _ _ (W.toProjective.coord_mem_grading 2) one_pos,
    ← Category.assoc, ← Category.assoc, ← Proj.basicOpenToSpec,
    ← Proj.basicOpenIsoSpec_hom _ _ (W.toProjective.coord_mem_grading 2) one_pos, Iso.hom_inv_id,
    Category.id_comp]

/-- **The generic point of the projective Weierstrass model.** Over an integral domain `R`, the
canonical morphism `Spec K(E) ⟶ E` from the spectrum of the function field of `E = projModel W`,
read through `projModelFunctionFieldEquiv` as a morphism out of `Spec` of the function field of
the affine equation, is the point with homogeneous coordinates `[x : y : 1]`, where `x` and `y` are
the affine coordinates `genericX` and `genericY`. -/
theorem SpecMap_projModelFunctionFieldEquiv_fromSpecStalk [IsDomain R] :
    Spec.map (CommRingCat.ofHom (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
        W.toAffine.FunctionField)) ≫ W.projModel.fromSpecStalk (genericPoint W.projModel) =
      W.projModelPoint (algebraMap R W.toAffine.FunctionField)
        (P := ![Affine.genericX W.toAffine, Affine.genericY W.toAffine, 1])
        ((Projective.equation_some _ _).mpr (Affine.equation_genericX_genericY W.toAffine)) (i := 2)
        (by simpa only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
          isUnit_one) := by
  have hU := Proj.isAffineOpen_basicOpen W.toProjective.grading _
    (W.toProjective.coord_mem_grading 2) one_pos
  have hη : genericPoint W.projModel ∈
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) :=
    ((genericPoint_spec W.projModel).mem_open_set_iff (Proj.basicOpen _ _).isOpen).mpr
      (by simpa using W.nonempty_basicOpen_coord_two)
  have hι : Proj.awayι W.toProjective.grading (W.toProjective.coord 2)
      (W.toProjective.coord_mem_grading 2) one_pos =
        Spec.map (CommRingCat.ofHom ((W.toProjective.awayEquivChartRing 2).symm : _ →+* _)) ≫
          W.chartι 2 := by
    rw [chartι_def, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    simp
  -- the generic point lies on the chart `D₊(Z)`, so the morphism is `Spec` of a homomorphism out of
  -- the chart ring followed by the chart, which is the point whose homogeneous coordinates are the
  -- images of the classes of `X`, `Y` and `Z`
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk,
    fromSpec_basicOpen_coord_two, hι, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc, SpecMap_chartι]
  refine projModelPoint_eq_projModelPoint_iff.mpr ⟨?_, 1, ?_⟩
  · -- on constants, read as fractions `r / Z⁰`
    ext r
    have hp : Ideal.Quotient.mk _ (C r) ∈ W.toProjective.grading (0 • 1) :=
      W.toProjective.mem_grading_iff.mpr ⟨C r, by simpa using isHomogeneous_C _ r, rfl⟩
    have hr : (W.toProjective.awayEquivChartRing 2).symm (algebraMap R _ r) =
        Away.mk _ (W.toProjective.coord_mem_grading 2) 0 _ hp := by
      rw [RingEquiv.symm_apply_eq, Projective.awayEquivChartRing_mk]
      rfl
    simp [hr, ← IsScalarTower.algebraMap_apply]
  · -- on the fractions `X / Z`, `Y / Z` and `Z / Z`
    ext k
    fin_cases k <;> simp [Affine.genericX_def, Affine.genericY_def, Affine.CoordinateRing.mk]

/-- **The function-field comparison respects constants.** The rational function on the projective
model pulled back from `r : R` along the structure morphism `projModel W ⟶ Spec R` goes to `r` in
the function field of the affine equation. Thus `projModelFunctionFieldEquiv` is also compatible
with the `R`-algebra structure `Scheme.functionFieldBaseAlgebra` defined by the structure morphism,
not only with the transported structure `projModelFunctionFieldAlgebra`. -/
theorem projModelFunctionFieldEquiv_baseRingToFunctionField [IsDomain R] (r : R) :
    W.projModelFunctionFieldEquiv (Scheme.baseRingToFunctionField R W.projModel r) =
      algebraMap R W.toAffine.FunctionField r := by
  -- Both sides are the ring maps under `Spec` of the composite `Spec K(W) ⟶ E ⟶ Spec R` through
  -- the generic point: one computed through the base algebra of `E`, the other through the point
  -- `[x : y : 1]` of `E` with values in `K(W)`.
  have h := congrArg (· ≫ (W.projModel ↘ Spec (.of R)))
    W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk
  rw [Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over, over_projModel,
    projModelPoint_projModelOver, ← Spec.map_comp, Spec.map_inj] at h
  rw [← Scheme.algebraMap_functionField_eq_baseRingToFunctionField]
  exact congr($h r)

section BaseAlgebra

-- Within this section the function field of the projective model carries the `R`-algebra structure
-- `Scheme.functionFieldBaseAlgebra` defined by the structure morphism, not the transported one.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

/-- The identification of function fields `projModelFunctionFieldEquiv`, as an equivalence of
`R`-algebras for the algebra structure `Scheme.functionFieldBaseAlgebra` defined by the structure
morphism. This is the structure for which pullbacks of rational functions along morphisms over
`Spec R` are `R`-algebra maps; `projModelFunctionFieldAlgEquiv` uses the transported structure
`projModelFunctionFieldAlgebra` instead. -/
noncomputable def projModelFunctionFieldBaseAlgEquiv [IsDomain R] :
    W.projModel.functionField ≃ₐ[R] W.toAffine.FunctionField :=
  AlgEquiv.ofCommutes (e := W.projModelFunctionFieldEquiv) fun r ↦ by
    rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      projModelFunctionFieldEquiv_baseRingToFunctionField]

/-- The underlying function of `projModelFunctionFieldBaseAlgEquiv` is
`projModelFunctionFieldEquiv`. -/
@[simp]
theorem projModelFunctionFieldBaseAlgEquiv_apply [IsDomain R] (z : W.projModel.functionField) :
    W.projModelFunctionFieldBaseAlgEquiv z = W.projModelFunctionFieldEquiv z :=
  (rfl)

/-- The inverse of `projModelFunctionFieldBaseAlgEquiv` is the inverse of
`projModelFunctionFieldEquiv`. -/
@[simp]
theorem projModelFunctionFieldBaseAlgEquiv_symm_apply [IsDomain R]
    (z : W.toAffine.FunctionField) :
    W.projModelFunctionFieldBaseAlgEquiv.symm z = W.projModelFunctionFieldEquiv.symm z :=
  (rfl)

/-- Let `f : X ⟶ projModel W` be a dominant morphism over `Spec R` that sends the generic point of
`X` to the point with homogeneous coordinates `P`, where `P 2` is invertible. Then the pullback of
the affine coordinate `x` along `f` is `P 0 / P 2`. -/
theorem functionFieldAlgHom_genericX_mul_of_genericPoint [IsDomain R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsIntegral X]
    (f : X ⟶ W.projModel) [IsDominant f] [f.IsOver (Spec (.of R))]
    (g : R →+* X.functionField) {P : Fin 3 → X.functionField}
    (hP : (W.toProjective.map g).Equation P) (hi : IsUnit (P 2))
    (h : X.fromSpecStalk (genericPoint X) ≫ f = W.projModelPoint g hP hi) :
    f.functionFieldAlgHom R (W.projModelFunctionFieldBaseAlgEquiv.symm W.toAffine.genericX) *
      P 2 = P 0 := by
  let φ := (f.functionFieldAlgHom R).comp W.projModelFunctionFieldBaseAlgEquiv.symm.toAlgHom
  have hφ : f.functionFieldAlgHom R (W.projModelFunctionFieldBaseAlgEquiv.symm
      W.toAffine.genericX) = φ W.toAffine.genericX := by
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  -- Through the identification of `K(E)` with the affine function field, `φ` is the pullback.
  have hρ : CommRingCat.ofHom (W.projModelFunctionFieldEquiv : W.projModel.functionField →+*
      W.toAffine.FunctionField) ≫ CommRingCat.ofHom φ.toRingHom = f.functionFieldMap := by
    ext z
    simp [φ]
  have hh := congrArg (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ·)
    W.SpecMap_projModelFunctionFieldEquiv_fromSpecStalk
  rw [← Category.assoc, ← Spec.map_comp, hρ, f.SpecMap_functionFieldMap_fromSpecStalk, h,
    W.SpecMap_projModelPoint] at hh
  obtain ⟨_, u, hu⟩ := W.projModelPoint_eq_projModelPoint_iff.mp hh
  have h0 : P 0 = (u : X.functionField) * φ W.toAffine.genericX := by
    simpa [Function.comp_def, Units.smul_def] using congrFun hu 0
  have h2 : P 2 = (u : X.functionField) := by
    simpa [Function.comp_def, Units.smul_def] using congrFun hu 2
  rw [hφ, h0, h2, mul_comm]

/-- The function field of the projective model of a Weierstrass curve is an algebraic function
field of one variable over the base field. -/
theorem isFunctionField_functionField_projModel {K : Type u} [Field K] (W : WeierstrassCurve K) :
    TauCeti.IsFunctionField K W.projModel.functionField :=
  W.toAffine.isFunctionField.of_algEquiv W.projModelFunctionFieldBaseAlgEquiv.symm

end BaseAlgebra

end WeierstrassCurve
