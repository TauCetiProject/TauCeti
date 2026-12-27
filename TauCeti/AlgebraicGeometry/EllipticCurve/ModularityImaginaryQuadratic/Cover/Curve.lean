/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.QuadraticTwist
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.RationalPoint
import TauCeti.AlgebraicGeometry.Curves.Genus.Birational
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Equivariance
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# The elliptic cyclic cover and its reflection twist as smooth proper curves

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an
integer, and put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `f` be the normalized
cover function and `L = F(W)(y)`, `y ^ m = f`, the function field of the cyclic cover `C_m`. This
file constructs `C_m` as a regular proper curve over `F`, with its reflection
`w(P, Y) = (-P, Y⁻¹)`. If `m` is invertible in `F`, it has the rational point `(O, 1)`, which the
reflection fixes, and it has genus `m` if moreover `m ∣ n`. If in addition `F` is perfect, then
`C_m` is smooth and geometrically integral.

Suppose moreover that `F` is perfect, that `m` is invertible in `F`, and that `F` contains `ξ + ξ⁻¹`
for a primitive `N`-th root of unity `ξ` of a finite Galois extension `M / F`, with `N > 2`. The
*reflection twist* `C_m^δ` is the quadratic twist of `C_m` by `w` along the character `δ` of `M / F`
recording whether an automorphism fixes or inverts `ξ`. It is a smooth proper geometrically integral
curve over `F`, of genus `m` if `m ∣ n`, with an isomorphism `φ : C_m^δ ⊗ M ≅ C_m ⊗ M`. On
`C_m^δ ⊗ M` the conjugation by `g` corresponds under `φ` to the conjugation by `g` on `C_m ⊗ M`,
preceded by `w` if `g` inverts `ξ`. The function field of `C_m^δ` is
`WeierstrassCurve.Affine.coverReflectionTwist`, and the point `(O, 1)` of `C_m` gives a rational
point of `C_m^δ`. The general facts on twists, such as uniqueness, are in
`TauCeti.AlgebraicGeometry.Curves.QuadraticTwist`.

## Main definitions

* `WeierstrassCurve.Affine.coverCurve`: the curve `C_m`.
* `WeierstrassCurve.Affine.coverCurveReflection`: its reflection.
* `WeierstrassCurve.Affine.coverCurveOriginPoint` and `WeierstrassCurve.Affine.coverCurveOrigin`:
  its rational point `(O, 1)`, as a closed point and as a section of `C_m ⟶ Spec F`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurve`: the reflection twist `C_m^δ`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveFunctionFieldEquiv`: its function field.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveReflection`: its reflection.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveBaseChangeIso`: the isomorphism `φ`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveOrigin`: the rational point `(O, 1)` of
  `C_m^δ`.

## Main results

* `WeierstrassCurve.Affine.genus_coverCurve` and
  `WeierstrassCurve.Affine.genus_coverReflectionTwistCurve`: both curves have genus `m`, for `m`
  invertible in `F` and `m ∣ n`.
* `WeierstrassCurve.Affine.map_toPlace_coverCurveOriginPoint` and
  `WeierstrassCurve.Affine.coverCurveOrigin_apply`: the point `(O, 1)` of `C_m` lies at the place
  `WeierstrassCurve.Affine.coverOriginPlace` of `L`.
* `baseChangeConj_coverReflectionTwistCurveBaseChangeIso_hom_of_apply_eq` and
  `baseChangeConj_coverReflectionTwistCurveBaseChangeIso_hom_of_apply_eq_inv` in
  `WeierstrassCurve.Affine`: the behaviour of `φ` under conjugation.
* `WeierstrassCurve.Affine.functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv`: `φ` on
  function fields.
* `WeierstrassCurve.Affine.existsUnique_coverReflectionTwistCurve_point`: the rational point of the
  reflection twist.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveOrigin_coverReflectionTwistCurveReflection`: the
  reflection of `C_m^δ` fixes this point.
* `WeierstrassCurve.Affine.toPlace_coverReflectionTwistCurveOrigin`: the place of this point is
  `WeierstrassCurve.Affine.coverReflectionTwistOriginPlace`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

open CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry
open scoped IntermediateField TensorProduct

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)

section Cover

/-- The function field `L` of the cover, as an object of `FunctionFieldCat F`. -/
private noncomputable abbrev coverField : FunctionFieldCat F :=
  .of L (isFunctionField_of_pow_eq_coverFunction hgen hy hS hR hnegR)

/-- **The cyclic cover `C_m` as a curve**: the regular proper curve over `F` with function field
`L`, the extension of `F(W)` generated by an `m`-th root of the cover function. -/
noncomputable def coverCurve : RegularProperCurveCat F :=
  (twoChartModelFunctor F).obj (op (coverField hgen hy hS hR hnegR))

/-- The function field of the curve `C_m` is `L`. -/
noncomputable def coverCurveFunctionFieldEquiv :
    (coverCurve hgen hy hS hR hnegR).toScheme.functionField ≃ₐ[F] L :=
  twoChartModel.functionFieldEquiv
    (transcendental_modelGenerator (coverField hgen hy hS hR hnegR))

/-- The reflection of `L`, as a morphism of `FunctionFieldCat F`. -/
private noncomputable abbrev coverFieldReflection :
    coverField hgen hy hS hR hnegR ⟶ coverField hgen hy hS hR hnegR :=
  FunctionFieldCat.ofHom (coverReflection hgen hy hS hR hnegR).toAlgHom

/-- The reflection of `L` is an involution in `FunctionFieldCat F`. -/
private theorem coverFieldReflection_comp_self :
    coverFieldReflection hgen hy hS hR hnegR ≫ coverFieldReflection hgen hy hS hR hnegR = 𝟙 _ :=
  FunctionFieldCat.hom_ext <| AlgHom.ext fun a ↦ by
    rw [FunctionFieldCat.hom_comp, FunctionFieldCat.hom_ofHom, FunctionFieldCat.hom_id,
      AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← AlgEquiv.mul_apply,
      coverReflection_mul_self, AlgEquiv.one_apply, AlgHom.id_apply]

/-- **The reflection `w(P, Y) = (-P, Y⁻¹)` of the curve `C_m`**: the morphism
inducing the reflection of `L`. -/
noncomputable def coverCurveReflection :
    coverCurve hgen hy hS hR hnegR ⟶ coverCurve hgen hy hS hR hnegR :=
  (twoChartModelFunctor F).map (coverFieldReflection hgen hy hS hR hnegR).op

/-- The reflection of the curve pulls functions back by the reflection of `L`. -/
@[simp]
theorem coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveReflection
    (a : (coverCurve hgen hy hS hR hnegR).toScheme.functionField) :
    coverCurveFunctionFieldEquiv hgen hy hS hR hnegR
        ((coverCurveReflection hgen hy hS hR hnegR).hom.functionFieldMap a) =
      coverReflection hgen hy hS hR hnegR
        (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR a) := by
  obtain ⟨z, rfl⟩ := (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).symm.surjective a
  rw [AlgEquiv.apply_symm_apply]
  -- `coverCurve`, `coverCurveReflection` and `coverCurveFunctionFieldEquiv` are by definition the
  -- values of `twoChartModelFunctor` and `twoChartModel.functionFieldEquiv` at `L`. They cannot be
  -- rewritten one at a time, because the types of the latter two mention `coverCurve`.
  exact functionFieldEquiv_functionFieldMap_twoChartModelFunctor_map
    (coverFieldReflection hgen hy hS hR hnegR).op z

/-- **The reflection of the curve is an involution.** -/
@[reassoc (attr := simp)]
theorem coverCurveReflection_comp_self :
    coverCurveReflection hgen hy hS hR hnegR ≫ coverCurveReflection hgen hy hS hR hnegR = 𝟙 _ := by
  have h := congrArg (fun φ ↦ (twoChartModelFunctor F).map (Quiver.Hom.op φ))
    (coverFieldReflection_comp_self hgen hy hS hR hnegR)
  rw [op_comp, Functor.map_comp, op_id] at h
  -- `coverCurve` and `coverCurveReflection` are values of `twoChartModelFunctor`, by definition.
  -- The type of the latter mentions the former, so neither can be rewritten alone in the goal.
  exact h.trans ((twoChartModelFunctor F).map_id _)

variable [NeZero (m : F)]

/-- **The closed point `(O, 1)` of the curve `C_m`**, for `m` invertible in `F`: the point at the
place `coverOriginPlace` of `L` (`map_toPlace_coverCurveOriginPoint`). -/
noncomputable def coverCurveOriginPoint :
    CodimensionOnePoint (coverCurve hgen hy hS hR hnegR).toScheme :=
  (twoChartModel.equivPlace (transcendental_modelGenerator (coverField hgen hy hS hR hnegR))).symm
    (coverOriginPlace hgen hy hS hR hnegR (NeZero.ne _))

/-- **The place of the closed point `(O, 1)`** of `C_m`, read in `L`, is `coverOriginPlace`. -/
@[simp]
theorem map_toPlace_coverCurveOriginPoint :
    ((coverCurve hgen hy hS hR hnegR).toScheme.toPlace (k := F)
        (coverCurveOriginPoint hgen hy hS hR hnegR : (coverCurve hgen hy hS hR hnegR).toScheme)).map
      (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR) =
        coverOriginPlace hgen hy hS hR hnegR (NeZero.ne _) :=
  -- `coverCurve` is the two-chart model of `L`, by definition.
  (twoChartModel.equivPlace_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)

/-- The reflection fixes the closed point `(O, 1)`, because it fixes the place. -/
@[simp]
theorem coverCurveReflection_coverCurveOriginPoint :
    (coverCurveReflection hgen hy hS hR hnegR).hom (coverCurveOriginPoint hgen hy hS hR hnegR) =
      (coverCurveOriginPoint hgen hy hS hR hnegR : (coverCurve hgen hy hS hR hnegR).toScheme) := by
  have hxt := transcendental_modelGenerator (coverField hgen hy hS hR hnegR)
  have h : (coverOriginPlace hgen hy hS hR hnegR (NeZero.ne _)).map
      (coverReflection hgen hy hS hR hnegR).symm =
        coverOriginPlace hgen hy hS hR hnegR (NeZero.ne _) := by
    rw [← AlgEquiv.aut_inv, ← Place.smul_eq_map_self, inv_smul_eq_iff,
      coverReflection_smul_coverOriginPlace]
  have key := twoChartModel.homOfAlgHom_algEquiv_equivPlace_symm
    (hF := (coverField hgen hy hS hR hnegR).isFunctionField)
    (hF' := (coverField hgen hy hS hR hnegR).isFunctionField)
    (hx := modelGenerator_ne_zero _) (hx' := modelGenerator_ne_zero _) hxt hxt
    (coverReflection hgen hy hS hR hnegR) (coverOriginPlace hgen hy hS hR hnegR (NeZero.ne _))
  rw [h] at key
  -- `coverCurve` is the two-chart model of `L`, and `coverCurveReflection` is the morphism of
  -- two-chart models induced by the reflection of `L` (`twoChartModelFunctor_map_hom`), both by
  -- definition. The type of the point mentions `coverCurve`, so neither can be rewritten alone.
  exact key

/-- The closed point of `(O, 1)` has residue degree one, so it is a rational point. -/
private theorem exists_coverCurveOrigin :
    ∃ x : Spec (.of F) ⟶ (coverCurve hgen hy hS hR hnegR).toScheme,
      x ≫ ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _ ∧
        x (IsLocalRing.closedPoint F) = (coverCurveOriginPoint hgen hy hS hR hnegR).val :=
  exists_section_of_residueDegree_eq_one <| by
    -- `coverCurve` is the two-chart model of `L`, by definition.
    refine (twoChartModel.degree_equivPlace (transcendental_modelGenerator
      (coverField hgen hy hS hR hnegR)) (coverCurveOriginPoint hgen hy hS hR hnegR)).symm.trans ?_
    rw [coverCurveOriginPoint, Equiv.apply_symm_apply, degree_coverOriginPlace]

/-- **The rational point `(O, 1)` of the curve `C_m`**, for `m` invertible in `F`: the section of
`C_m ⟶ Spec F` at the closed point of the place `coverOriginPlace`. -/
noncomputable def coverCurveOrigin :
    Spec (.of F) ⟶ (coverCurve hgen hy hS hR hnegR).toScheme :=
  (exists_coverCurveOrigin hgen hy hS hR hnegR).choose

/-- The point `(O, 1)` is a section of `C_m ⟶ Spec F`. -/
@[reassoc (attr := simp)]
theorem coverCurveOrigin_over : coverCurveOrigin hgen hy hS hR hnegR ≫
    ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _ :=
  (exists_coverCurveOrigin hgen hy hS hR hnegR).choose_spec.1

/-- The image of the section `(O, 1)` is the closed point `(O, 1)`. -/
@[simp]
theorem coverCurveOrigin_apply (p : Spec (.of F)) : coverCurveOrigin hgen hy hS hR hnegR p =
    coverCurveOriginPoint hgen hy hS hR hnegR :=
  (congrArg _ (Subsingleton.elim p _)).trans
    (exists_coverCurveOrigin hgen hy hS hR hnegR).choose_spec.2

/-- **The reflection fixes the point `(O, 1)`.** -/
@[reassoc (attr := simp)]
theorem coverCurveOrigin_coverCurveReflection : coverCurveOrigin hgen hy hS hR hnegR ≫
    (coverCurveReflection hgen hy hS hR hnegR).hom = coverCurveOrigin hgen hy hS hR hnegR := by
  -- Two sections agree if they have the same underlying point.
  simpa using (comp_eq_comp_iff_of_section (s₁ := coverCurveOrigin hgen hy hS hR hnegR ≫
      (coverCurveReflection hgen hy hS hR hnegR).hom) (by simp)
    (coverCurveOrigin_over hgen hy hS hR hnegR) (𝟙 _) (IsLocalRing.closedPoint F)).2 <| by
      rw [Scheme.Hom.comp_apply, coverCurveOrigin_apply,
        coverCurveReflection_coverCurveOriginPoint]

/-- The field `F` is the exact constant field of the function field of `C_m`. -/
private theorem isIntegrallyClosedIn_functionField_coverCurve :
    IsIntegrallyClosedIn F (coverCurve hgen hy hS hR hnegR).toScheme.functionField :=
  (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).symm.isIntegrallyClosedIn.mp
    (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy (NeZero.ne _) hS hR hnegR)

/-- **The curve `C_m` has genus `m`**, for `m` invertible in `F` and `m ∣ n`. -/
theorem genus_coverCurve (hmn : (m : ℤ) ∣ n) :
    (coverCurve hgen hy hS hR hnegR).toScheme.genus F = m := by
  rw [← Scheme.normalizationGenus_eq_genus, Scheme.normalizationGenus_eq_genus_functionField
      (isIntegrallyClosedIn_functionField_coverCurve hgen hy hS hR hnegR),
    ← genus_eq_of_ringEquiv (RingEquiv.refl F)
      (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).toRingEquiv
      (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).commutes]
  exact genus_eq_of_pow_eq_coverFunction hgen hy (NeZero.ne _) hmn hS hR hnegR

variable [PerfectField F]

/-- **The curve `C_m` is geometrically integral** if `m` is invertible in `F`. -/
instance : GeometricallyIntegral ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) :=
  have := SmoothOfRelativeDimension.smooth 1
    ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F))
  Scheme.geometricallyIntegral_of_isIntegrallyClosedIn_functionField _ <|
    isIntegrallyClosedIn_functionField_coverCurve hgen hy hS hR hnegR

end Cover

section Twist

variable [PerfectField F] [NeZero (m : F)] {M : Type u} [Field M] [Algebra F M]
  [FiniteDimensional F M] {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))

/-- **The reflection twist `C_m^δ` of the cyclic cover, as a curve over `F`**, for `m` invertible in
`F`: the twist of `C_m` by the cocycle with value the reflection at the automorphisms of `M / F`
inverting `ξ`, and `1` at those fixing `ξ`. -/
noncomputable abbrev coverReflectionTwistCurve : RegularProperCurveCat F :=
  RegularProperCurveCat.quadraticTwist (coverCurveReflection hgen hy hS hR hnegR)
    (coverCurveReflection_comp_self hgen hy hS hR hnegR)
    (hξ.cyclotomicQuadraticCharacter hN htrace).toMonoidHom

/-- The function field of the curve `C_m^δ` is the reflection twist of `L`. -/
noncomputable def coverReflectionTwistCurveFunctionFieldEquiv :
    haveI : NeZero m := .of_neZero_natCast F
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField ≃ₐ[F]
      coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace :=
  haveI : NeZero m := .of_neZero_natCast F
  (RegularProperCurveCat.quadraticTwistFunctionFieldEquiv ..).trans <|
    AlgEquiv.quadraticTwistCongr _ _ _ _ _ (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR)
      fun a ↦ by
        rw [involutionAlgEquiv_apply,
          coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveReflection,
          coverReflection_eq_kummerReflection]

/-- The element of the reflection twist of `L` corresponding to a function `a` on `C_m^δ` is the
element of the quadratic twist of `F(C_m)` corresponding to `a`, read in `L ⊗ M`. -/
theorem coe_coverReflectionTwistCurveFunctionFieldEquiv_apply
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a : L ⊗[F] M) =
      Algebra.TensorProduct.map
        (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR : _ →ₐ[F] L) (AlgHom.id F M)
          (RegularProperCurveCat.quadraticTwistFunctionFieldEquiv _ _ _ a :
            (coverCurve hgen hy hS hR hnegR).toScheme.functionField ⊗[F] M) := by
  rw [coverReflectionTwistCurveFunctionFieldEquiv, AlgEquiv.trans_apply,
    AlgEquiv.coe_quadraticTwistCongr_apply]

variable [IsGalois F M]

/-- **The reflection of `C_m^δ`**: the involution of the twist induced by the reflection of
`C_m`. -/
noncomputable abbrev coverReflectionTwistCurveReflection :
    coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace :=
  RegularProperCurveCat.quadraticTwistInvolution ..

/-- The reflection of the curve `C_m^δ` pulls functions back by the involution of the reflection
twist of `L`. -/
@[simp]
theorem
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveReflection
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :
    haveI : NeZero m := .of_neZero_natCast F
    coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
        ((coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN
          htrace).hom.functionFieldMap a) =
      AlgEquiv.quadraticTwistInvolution _ _ _
        (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a) := by
  rw [coverReflectionTwistCurveFunctionFieldEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    quadraticTwistFunctionFieldEquiv_functionFieldMap_quadraticTwistInvolution,
    AlgEquiv.quadraticTwistCongr_quadraticTwistInvolution]

/-- **The reflection twist has genus `m`**, for `m` invertible in `F` and `m ∣ n`. -/
theorem genus_coverReflectionTwistCurve (hmn : (m : ℤ) ∣ n) :
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.genus F = m := by
  rw [genus_quadraticTwist, genus_coverCurve hgen hy hS hR hnegR hmn]

/-- **The comparison of `C_m^δ` with `C_m` over `M`**: the isomorphism
`φ : C_m^δ ⊗ M ≅ C_m ⊗ M`. -/
noncomputable abbrev coverReflectionTwistCurveBaseChangeIso :
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).baseChange M ≅
      (coverCurve hgen hy hS hR hnegR).baseChange M :=
  quadraticTwistBaseChangeIso ..

/-- **The comparison `φ` on function fields.** Read in `L ⊗ M`, the pullback along `φ⁻¹` of the
rational function `a ⊗ c` on `C_m^δ ⊗ M` is `a' * (1 ⊗ c)`, where `a'` is the element of the
reflection twist of `L` corresponding to `a`. -/
theorem functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField)
    (c : M) :
    (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN
        htrace).inv.hom.functionFieldMap (functionFieldBaseChangeEquiv _ M (a ⊗ₜ c)) =
      functionFieldBaseChangeEquiv _ M
        ((Algebra.TensorProduct.congr (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR)
          (1 : M ≃ₐ[F] M)).symm
            ((coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a :
              L ⊗[F] M) * 1 ⊗ₜ c)) := by
  rw [functionFieldMap_quadraticTwistBaseChangeIso_inv]
  refine congrArg _ ((AlgEquiv.eq_symm_apply _).2 ?_)
  rw [coe_coverReflectionTwistCurveFunctionFieldEquiv_apply]
  simp [Algebra.TensorProduct.congr_apply, AlgEquiv.aut_one]

/-- The comparison commutes with the conjugation by the automorphisms of `M / F` fixing `ξ`. -/
theorem baseChangeConj_coverReflectionTwistCurveBaseChangeIso_hom_of_apply_eq {g : M ≃ₐ[F] M}
    (hg : g ξ = ξ) :
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).baseChangeConj g ≫
        (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom =
      (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom ≫
        (coverCurve hgen hy hS hR hnegR).baseChangeConj g := by
  rw [baseChangeConj_quadraticTwistBaseChangeIso_hom, twistedConj_of_eq_one]
  rwa [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    hξ.cyclotomicQuadraticCharacter_eq_one_iff]

/-- The comparison carries the conjugation by an automorphism of `M / F` inverting `ξ` to the
conjugation preceded by the reflection. -/
theorem baseChangeConj_coverReflectionTwistCurveBaseChangeIso_hom_of_apply_eq_inv {g : M ≃ₐ[F] M}
    (hg : g ξ = ξ⁻¹) :
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).baseChangeConj g ≫
        (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom =
      (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom ≫
        (baseChangeMap M (coverCurveReflection hgen hy hS hR hnegR)).hom ≫
          (coverCurve hgen hy hS hR hnegR).baseChangeConj g := by
  rw [baseChangeConj_quadraticTwistBaseChangeIso_hom, twistedConj_of_ne_one]
  rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
    (hξ.cyclotomicQuadraticCharacter_eq_neg_one_iff hN htrace g).2 hg]
  decide

/-- **The rational point `(O, 1)` of the reflection twist**, for `m` invertible in `F`: exactly one
rational point of `C_m^δ` becomes the point `(O, 1)` of `C_m` over `M`. -/
theorem existsUnique_coverReflectionTwistCurve_point :
    ∃! x : Spec (.of F) ⟶ (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme,
      ∃ hx, baseChangePoint x hx ≫
          (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom =
        baseChangePoint (coverCurveOrigin hgen hy hS hR hnegR)
          (coverCurveOrigin_over hgen hy hS hR hnegR) :=
  existsUnique_quadraticTwist_point_of_comp_eq _ _ _ _ _
    (coverCurveOrigin_coverCurveReflection hgen hy hS hR hnegR)

/-- **The rational point `(O, 1)` of the reflection twist `C_m^δ`**, for `m` invertible in `F`: the
point corresponding under `φ` to the point `(O, 1)` of `C_m`. -/
noncomputable def coverReflectionTwistCurveOrigin :
    Spec (.of F) ⟶ (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme :=
  quadraticTwistPoint _ _ _ (baseChangePoint (coverCurveOrigin hgen hy hS hR hnegR)
    (coverCurveOrigin_over hgen hy hS hR hnegR)) (baseChangePoint_over ..)
      (baseChangePoint_twistedConj _ _ _ _
        (coverCurveOrigin_coverCurveReflection hgen hy hS hR hnegR))

/-- The point `(O, 1)` of the reflection twist is a section of `C_m^δ ⟶ Spec F`. -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveOrigin_over :
    coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace ≫
      ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘ Spec (.of F)) =
        𝟙 _ :=
  quadraticTwistPoint_over ..

/-- Over `M`, the point `(O, 1)` of the reflection twist corresponds under `φ` to the point
`(O, 1)` of `C_m`. -/
@[reassoc (attr := simp)]
theorem baseChangePoint_coverReflectionTwistCurveOrigin :
    baseChangePoint (coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace)
        (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace) ≫
          (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom.hom =
      baseChangePoint (coverCurveOrigin hgen hy hS hR hnegR)
        (coverCurveOrigin_over hgen hy hS hR hnegR) :=
  baseChangePoint_quadraticTwistPoint ..

/-- **The reflection of `C_m^δ` fixes its point `(O, 1)`.** -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveOrigin_coverReflectionTwistCurveReflection :
    coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace ≫
        (coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace).hom =
      coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace :=
  quadraticTwistPoint_quadraticTwistInvolution _ _ _ _ _ _ (by simp)

/-- The local ring of the reflection twist at the point `(O, 1)` is a discrete valuation ring. -/
instance (p : Spec (.of F)) : IsDiscreteValuationRing
    ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.presheaf.stalk
      (coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace p)) :=
  Subsingleton.elim (IsLocalRing.closedPoint F) p ▸
    isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension
      ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘ Spec (.of F))
        (isClosed_singleton_of_section
          (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace))

/-- **The place of the point `(O, 1)`** of the curve `C_m^δ` is `coverReflectionTwistOriginPlace`. -/
@[simp]
theorem toPlace_coverReflectionTwistCurveOrigin (p : Spec (.of F)) :
    haveI : NeZero m := .of_neZero_natCast F
    (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.toPlace (k := F)
        (coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace p) =
      coverReflectionTwistOriginPlace hgen hy hS hR hnegR hξ hN htrace
        (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace)
        (NeZero.ne _) := by
  have : NeZero m := .of_neZero_natCast F
  rw [eq_coverReflectionTwistOriginPlace_iff]
  intro z x hz
  obtain ⟨a, rfl⟩ :=
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).surjective z
  obtain ⟨b, rfl⟩ := (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR).surjective x
  have hab : (RegularProperCurveCat.quadraticTwistFunctionFieldEquiv _ _ _ a :
      (coverCurve hgen hy hS hR hnegR).toScheme.functionField ⊗[F] M) = b ⊗ₜ 1 := by
    refine (Algebra.TensorProduct.congr (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR)
      (1 : M ≃ₐ[F] M)).injective ?_
    rw [coe_coverReflectionTwistCurveFunctionFieldEquiv_apply] at hz
    simpa [Algebra.TensorProduct.congr_apply, AlgEquiv.aut_one] using hz
  have key := mem_stalkSubring_quadraticTwist_iff _ _ _
    (baseChangePoint_coverReflectionTwistCurveOrigin hgen hy hS hR hnegR hξ hN htrace) hab p
  rw [coverCurveOrigin_apply, ← Scheme.toPlace_integers_toSubring_eq_stalkSubring (k := F),
    ← Scheme.toPlace_integers_toSubring_eq_stalkSubring (k := F), ValuationSubring.mem_toSubring,
    ValuationSubring.mem_toSubring, Place.mem_integers_iff] at key
  rw [AlgEquiv.symm_apply_apply, key, ← map_toPlace_coverCurveOriginPoint hgen hy hS hR hnegR,
    ← Place.mem_integers_iff, Place.mem_integers_map_iff, AlgEquiv.symm_apply_apply]

end Twist

end WeierstrassCurve.Affine
