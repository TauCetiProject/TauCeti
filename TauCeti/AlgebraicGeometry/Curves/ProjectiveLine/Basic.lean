/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Classification
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteMap
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

/-!
# The projective line as a regular proper curve

The projective line `ℙ¹_k = Proj k[X₀, X₁]` over a field `k`
(`TauCeti.AlgebraicGeometry.projectiveLine`) is a regular proper curve over `k` whose function
field is the rational function field `k(X)`, the function `X₁ / X₀` going to `X`
(`TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv`). By the classification of regular
proper curves (`AlgebraicGeometry.Scheme.isoTwoChartModel`), it is therefore isomorphic over `k` to
the two-chart model of `k(X)` built from `X`, the scheme glued from `Spec k[X]` and `Spec k[X⁻¹]`.

For a function field `F` finite over `k(X)`, the two-chart model of `F` built from the image `x` of
`X` maps finitely to the two-chart model of `k(X)`
(`TauCeti.AlgebraicGeometry.twoChartModel.isFinite_map`), and is the normalization of the latter in
`F` (`TauCeti.AlgebraicGeometry.twoChartModel.normalizationIso`). Composing with the inverse of
the isomorphism `TauCeti.AlgebraicGeometry.projectiveLine.isoTwoChartModel` of `ℙ¹_k` with the
two-chart model of `k(X)` gives the projection `ν_F` of the two-chart model of `F` onto `ℙ¹_k`
itself: a finite morphism over `k` whose pullback of rational functions is the inclusion
`k(X) → F`.

Conversely, `ℙ¹_k` is the only regular proper curve over `k` with rational function field: for an
integral scheme proper over `k` whose local rings at codimension-one points are discrete valuation
rings, a `k`-isomorphism of `k(X)` with its function field induces an isomorphism with `ℙ¹_k` over
`k` (`AlgebraicGeometry.Scheme.isoProjectiveLine`), whose pullback of rational functions is the
given isomorphism (`AlgebraicGeometry.Scheme.functionFieldMap_isoProjectiveLine_hom`). It is the
only dominant morphism to `ℙ¹_k` with this pullback
(`AlgebraicGeometry.Scheme.eq_isoProjectiveLine_hom_iff`).

## Main definitions

* `TauCeti.AlgebraicGeometry.projectiveLine.isoTwoChartModel`: the isomorphism of `ℙ¹_k` with the
  two-chart model of `k(X)` built from `X`.
* `TauCeti.AlgebraicGeometry.twoChartModel.toProjectiveLine`: the projection `ν_F` of the
  two-chart model of `F` to `ℙ¹_k`.
* `AlgebraicGeometry.Scheme.isoProjectiveLine`: the isomorphism over `k` of a regular proper curve
  with `ℙ¹_k` induced by a `k`-isomorphism of `k(X)` with its function field.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.isCurveOver`: `ℙ¹_k` is a curve over `k`. Its local
  rings are regular (`TauCeti.AlgebraicGeometry.projectiveLine.isRegularLocalRing_stalk`), so those
  at codimension-one points are discrete valuation rings.
* `projectiveLine.functionFieldEquiv_functionFieldMap_isoTwoChartModel_hom` and
  `projectiveLine.functionFieldEquiv_functionFieldMap_isoTwoChartModel_inv`, in the namespace
  `TauCeti.AlgebraicGeometry`: the pullbacks of rational functions along the isomorphism with the
  two-chart model and along its inverse are the identity of `k(X)`.
* `TauCeti.AlgebraicGeometry.twoChartModel.isFinite_toProjectiveLine`: `ν_F` is finite.
* `TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv_functionFieldMap_toProjectiveLine`:
  the pullback of rational functions along `ν_F` is the inclusion `k(X) → F`.
* `AlgebraicGeometry.Scheme.functionFieldMap_isoProjectiveLine_hom` and
  `AlgebraicGeometry.Scheme.functionFieldMap_isoProjectiveLine_inv`: the pullbacks of rational
  functions along `isoProjectiveLine` and along its inverse are the given isomorphism of `k(X)`
  with the function field and its inverse.
* `AlgebraicGeometry.Scheme.eq_isoProjectiveLine_hom_iff` and
  `AlgebraicGeometry.Scheme.eq_isoProjectiveLine_inv_iff`: `isoProjectiveLine` and its inverse are
  the only dominant morphisms with these pullbacks of rational functions.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Appendix B.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace projectiveLine

variable (k : Type u) [Field k]

/-! ### The projective line is a regular proper curve -/

/-- **The projective line is a curve over `k`**: it is integral and proper over `k`, and its
dimension is the transcendence degree one of its function field `k(X)`. -/
instance isCurveOver : (projectiveLine k).IsCurveOver k where
  topologicalKrullDim_eq_one := by
    rw [topologicalKrullDim_eq_toNat_trdeg_functionField k, (functionFieldEquiv k).trdeg_eq,
      (IsFunctionField.ratFunc k).trdeg_eq_one]
    simp

/-! ### The projective line is the two-chart model of `k(X)` -/

/-- The rational function `X₁ / X₀` of the projective line, the preimage of `X` in its function
field. -/
private noncomputable abbrev coordinateFunction : (projectiveLine k).functionField :=
  (functionFieldEquiv k).symm RatFunc.X

private theorem coordinateFunction_ne_zero : coordinateFunction k ≠ 0 := by
  simp [coordinateFunction, RatFunc.X_ne_zero]

private theorem transcendental_coordinateFunction : Transcendental k (coordinateFunction k) :=
  fun h ↦ RatFunc.transcendental_X (by simpa using h.algHom (functionFieldEquiv k).toAlgHom)

/-- **The projective line is the two-chart model of `k(X)`**: the isomorphism over `k` of
`ℙ¹_k = Proj k[X₀, X₁]` with the scheme glued from `Spec k[X]` and `Spec k[X⁻¹]`, whose pullback of
rational functions is the identity of `k(X)`
(`functionFieldEquiv_functionFieldMap_isoTwoChartModel_hom`). -/
noncomputable def isoTwoChartModel :
    projectiveLine k ≅ twoChartModel (IsFunctionField.ratFunc k) RatFunc.X_ne_zero :=
  (projectiveLine k).isoTwoChartModel (coordinateFunction_ne_zero k)
      (transcendental_coordinateFunction k) ≪≫
    (twoChartModel.isoOfAlgEquiv _ (IsFunctionField.ratFunc k) _ RatFunc.X_ne_zero
      (functionFieldEquiv k) (hxt := transcendental_coordinateFunction k)
      (hx't := RatFunc.transcendental_X)).symm

/-- The isomorphism `ℙ¹_k ⟶ twoChartModel` is a morphism over `k`. -/
instance : (isoTwoChartModel k).hom.IsOver (Spec (.of k)) := by
  rw [isoTwoChartModel, Iso.trans_hom, Iso.symm_hom, twoChartModel.isoOfAlgEquiv_inv]
  infer_instance

/-- The isomorphism `twoChartModel ⟶ ℙ¹_k` is a morphism over `k`. -/
instance : (isoTwoChartModel k).inv.IsOver (Spec (.of k)) := by
  rw [isoTwoChartModel, Iso.trans_inv, Iso.symm_inv, twoChartModel.isoOfAlgEquiv_hom]
  infer_instance

/-- **The pullback of rational functions along `ℙ¹_k ≅ twoChartModel` is the identity of `k(X)`**:
under the identifications of both function fields with `k(X)`, the pullback along the isomorphism
`ℙ¹_k ⟶ twoChartModel` fixes every rational function. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap_isoTwoChartModel_hom (z : RatFunc k) :
    functionFieldEquiv k ((isoTwoChartModel k).hom.functionFieldMap
      ((twoChartModel.functionFieldEquiv RatFunc.transcendental_X).symm z)) = z := by
  have hF : IsFunctionField k (projectiveLine k).functionField :=
    Scheme.IsCurveOver.isFunctionField
  have h : (twoChartModel.homOfAlgHom (IsFunctionField.ratFunc k) hF RatFunc.X_ne_zero
      (coordinateFunction_ne_zero k) RatFunc.transcendental_X
      (transcendental_coordinateFunction k) (functionFieldEquiv k).symm.toAlgHom).functionFieldMap
        ((twoChartModel.functionFieldEquiv RatFunc.transcendental_X).symm z) =
      (twoChartModel.functionFieldEquiv (hF := hF) (transcendental_coordinateFunction k)).symm
        ((functionFieldEquiv k).symm z) := by
    rw [AlgEquiv.eq_symm_apply, twoChartModel.functionFieldEquiv_functionFieldMap_homOfAlgHom,
      AlgEquiv.coe_toAlgHom]
  simp only [isoTwoChartModel, Iso.trans_hom, Iso.symm_hom, twoChartModel.isoOfAlgEquiv_inv,
    Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
  rw [h, Scheme.functionFieldMap_isoTwoChartModel_hom, AlgEquiv.apply_symm_apply]

/-- The pullback of rational functions along the isomorphism `twoChartModel ⟶ ℙ¹_k` is the identity
of `k(X)`, under the identifications of both function fields with `k(X)`. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap_isoTwoChartModel_inv (z : RatFunc k) :
    twoChartModel.functionFieldEquiv RatFunc.transcendental_X
      ((isoTwoChartModel k).inv.functionFieldMap ((functionFieldEquiv k).symm z)) = z := by
  conv_lhs => rw [← functionFieldEquiv_functionFieldMap_isoTwoChartModel_hom k z]
  rw [AlgEquiv.symm_apply_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  simp

end projectiveLine

/-! ### The projection of a two-chart model to the projective line -/

namespace twoChartModel

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F]
  (hF : IsFunctionField k F) (hx : algebraMap (RatFunc k) F RatFunc.X ≠ 0)

/-- **The projection `ν_F` of the two-chart model of `F` to the projective line**, for a function
field `F` integral, equivalently finite, over `k(X)`: the morphism from the two-chart model of `F`
built from the image `x` of `X` to `ℙ¹_k`, glued from `Spec` of the inclusions `k[X] → 𝒪_x` and
`k[X⁻¹] → 𝒪_{x⁻¹}` and read through the isomorphism of `ℙ¹_k` with the two-chart model of
`k(X)`. -/
noncomputable def toProjectiveLine : twoChartModel hF hx ⟶ projectiveLine k :=
  map (IsFunctionField.ratFunc k) hF RatFunc.X_ne_zero hx rfl ≫
    (projectiveLine.isoTwoChartModel k).inv

/-- The projection to the projective line is a morphism over `k`. -/
instance : (toProjectiveLine hF hx).IsOver (Spec (.of k)) := by
  rw [toProjectiveLine]
  infer_instance

/-- The projection to the projective line is dominant. -/
instance : IsDominant (toProjectiveLine hF hx) := by
  rw [toProjectiveLine]
  infer_instance

/-- **The projection of the two-chart model of `F` to the projective line is finite.** This
includes inseparable extensions `F / k(X)`. -/
instance isFinite_toProjectiveLine : IsFinite (toProjectiveLine hF hx) := by
  have := isFinite_map (IsFunctionField.ratFunc k) hF RatFunc.X_ne_zero hx rfl
    RatFunc.transcendental_X
  rw [toProjectiveLine]
  infer_instance

/-- **The pullback of rational functions along the projection to the projective line is the
inclusion `k(X) → F`**, under the identifications of the function fields of `ℙ¹_k` and of the
two-chart model of `F` with `k(X)` and `F`. -/
@[simp]
theorem functionFieldEquiv_functionFieldMap_toProjectiveLine (z : RatFunc k) :
    functionFieldEquiv
        ((transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
          RatFunc.transcendental_X)
        ((toProjectiveLine hF hx).functionFieldMap ((projectiveLine.functionFieldEquiv k).symm z)) =
      algebraMap (RatFunc k) F z := by
  have h : (projectiveLine.isoTwoChartModel k).inv.functionFieldMap
      ((projectiveLine.functionFieldEquiv k).symm z) =
        (functionFieldEquiv RatFunc.transcendental_X).symm z := by
    rw [AlgEquiv.eq_symm_apply,
      projectiveLine.functionFieldEquiv_functionFieldMap_isoTwoChartModel_inv]
  simp only [toProjectiveLine, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply, h]
  exact functionFieldEquiv_functionFieldMap_map _ hF _ hx rfl RatFunc.transcendental_X z

end twoChartModel

end TauCeti.AlgebraicGeometry

/-! ### Regular proper curves with rational function field -/

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.AlgebraicGeometry

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **A regular proper curve with rational function field is the projective line**: for an
integral scheme `X` proper over `k` whose local rings at codimension-one points are discrete
valuation rings, and a `k`-isomorphism `e` from the rational function field `RatFunc k` to the
function field of `X`, the isomorphism `X ≅ ℙ¹_k` over `k` whose pullback of rational functions
is `e`, the function field of `ℙ¹_k` being identified with `RatFunc k` by
`projectiveLine.functionFieldEquiv` (`functionFieldMap_isoProjectiveLine_hom`). Such an `X` is a
curve over `k`: its dimension is the transcendence degree one of `RatFunc k`. -/
noncomputable def isoProjectiveLine (e : RatFunc k ≃ₐ[k] X.functionField) :
    X ≅ projectiveLine k :=
  isoOfFunctionFieldAlgEquiv
    (Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one (by
      rw [topologicalKrullDim_eq_toNat_trdeg_functionField k, e.symm.trdeg_eq,
        (IsFunctionField.ratFunc k).trdeg_eq_one]
      simp))
    (IsCurveOver.valuationRing_stalk k (projectiveLine k))
    ((projectiveLine.functionFieldEquiv k).trans e)

/-- The isomorphism `X ⟶ ℙ¹_k` of `isoProjectiveLine` is a morphism over `k`. -/
instance (e : RatFunc k ≃ₐ[k] X.functionField) :
    (X.isoProjectiveLine e).hom.IsOver (Spec (.of k)) := by
  rw [isoProjectiveLine]
  infer_instance

/-- **The pullback of rational functions along `X ≅ ℙ¹_k` is `e`**: under the identification of the
function field of `ℙ¹_k` with `RatFunc k`, the pullback along `X.isoProjectiveLine e` is `e`. -/
@[simp]
theorem functionFieldMap_isoProjectiveLine_hom (e : RatFunc k ≃ₐ[k] X.functionField)
    (a : (projectiveLine k).functionField) :
    (X.isoProjectiveLine e).hom.functionFieldMap a = e (projectiveLine.functionFieldEquiv k a) := by
  simp [isoProjectiveLine]

/-- **The pullback of rational functions along `ℙ¹_k ≅ X` is `e⁻¹`**: under the identification of
the function field of `ℙ¹_k` with `RatFunc k`, the pullback along the inverse of
`X.isoProjectiveLine e` is the inverse of `e`. -/
@[simp]
theorem functionFieldMap_isoProjectiveLine_inv (e : RatFunc k ≃ₐ[k] X.functionField)
    (x : X.functionField) :
    (X.isoProjectiveLine e).inv.functionFieldMap x =
      (projectiveLine.functionFieldEquiv k).symm (e.symm x) := by
  simp [isoProjectiveLine]

/-- **`X.isoProjectiveLine e` is determined by its pullback of rational functions**: a dominant
morphism `f : X ⟶ ℙ¹_k` is `X.isoProjectiveLine e` exactly when its pullback of rational functions
is `e`, the function field of `ℙ¹_k` being identified with `RatFunc k`. -/
theorem eq_isoProjectiveLine_hom_iff (e : RatFunc k ≃ₐ[k] X.functionField)
    (f : X ⟶ projectiveLine k) [IsDominant f] :
    f = (X.isoProjectiveLine e).hom ↔
      ∀ a, f.functionFieldMap a = e (projectiveLine.functionFieldEquiv k a) := by
  simp [isoProjectiveLine, eq_homOfFunctionFieldAlgHom_iff]

/-- **The inverse of `X.isoProjectiveLine e` is determined by its pullback of rational
functions**: a dominant morphism `g : ℙ¹_k ⟶ X` is the inverse of `X.isoProjectiveLine e` exactly
when its pullback of rational functions is the inverse of `e`, the function field of `ℙ¹_k` being
identified with `RatFunc k`. -/
theorem eq_isoProjectiveLine_inv_iff (e : RatFunc k ≃ₐ[k] X.functionField)
    (g : projectiveLine k ⟶ X) [IsDominant g] :
    g = (X.isoProjectiveLine e).inv ↔
      ∀ x, g.functionFieldMap x = (projectiveLine.functionFieldEquiv k).symm (e.symm x) := by
  simp [isoProjectiveLine, eq_homOfFunctionFieldAlgHom_iff]

end AlgebraicGeometry.Scheme
