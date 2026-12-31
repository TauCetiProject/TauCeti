/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.HomOfAlgHom
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Curve

/-!
# The rotations of the reflection twist

Let `W` be an elliptic curve over a perfect field `F`, let `R` be a rational point and `n` an
integer, and put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `C_m : Y ^ m = f` be
the cyclic cover of `WeierstrassCurve.Affine.coverCurve`, for `m` invertible in `F`. Let `M / F` be
a finite extension and `ξ` a primitive `N`-th root of unity of `M` with `N > 2`, `m ∣ N` and
`ξ + ξ⁻¹ ∈ F`, and let `C_m^δ` be the reflection twist of `C_m`
(`WeierstrassCurve.Affine.coverReflectionTwistCurve`), with its reflection `w'`.

Over `M`, the cover `C_m` carries the rotations `u_ζ(P, Y) = (P, ζ Y)` for the `m`-th roots of
unity `ζ` of `M` (`WeierstrassCurve.Affine.coverCurveBaseChangeRotation`). They are not defined
over `F` in general, but after twisting by the reflection they are: on function fields, the
rotation of `L ⊗[F] M` that sends `y ⊗ c` to `y ⊗ ζ c` restricts to an automorphism over `F` of the
reflection twist of `L` (`WeierstrassCurve.Affine.coverTwistRotation`). This file turns these
automorphisms into automorphisms `u'_ζ` of the curve `C_m^δ` over `F`. Different roots of unity
give different rotations, the rotations compose as the roots of unity multiply, and the reflection
conjugates `u'_ζ` to `u'_ζ⁻¹`. When `M / F` is Galois, `u'_ζ` is the descent of `u_ζ`: under the
comparison `φ : C_m^δ ⊗ M ≅ C_m ⊗ M`, the base change of `u'_ζ` is `φ⁻¹ ∘ u_ζ ∘ φ`. The induced
automorphisms of the Jacobian of `C_m^δ` are in
`TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Jacobian`.

## Main definitions

* `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation`: the rotation `u'_ζ` of `C_m^δ`.

## Main results

* `WeierstrassCurve.Affine.coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation`:
  the pullback of rational functions along `u'_ζ` is the rotation of the reflection twist of `L`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation_one`,
  `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation_comp`,
  `WeierstrassCurve.Affine.inv_coverReflectionTwistCurveRotation` and
  `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation_injective`: the roots of unity act
  faithfully on `C_m^δ`.
* `WeierstrassCurve.Affine.coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveReflection`:
  the dihedral relation `w' u'_ζ w' = u'_ζ⁻¹`.
* `WeierstrassCurve.Affine.baseChangeMap_coverReflectionTwistCurveRotation`: over `M`, the rotation
  `u'_ζ` is `φ⁻¹ ∘ u_ζ ∘ φ`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, Lemma 3.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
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
  [PerfectField F] [NeZero (m : F)] {M : Type u} [Field M] [Algebra F M] [FiniteDimensional F M]
  {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M)) (hmN : m ∣ N)

/-- The rotations of the function field of `C_m^δ`: the rotations of the reflection twist of `L`,
transported along the identification of the two fields. -/
private noncomputable def rotationAut :
    rootsOfUnity m M →*
      ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField ≃ₐ[F]
        (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :=
  haveI : NeZero m := .of_neZero_natCast F
  (AlgEquiv.autCongr
      (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN
        htrace).symm).toMonoidHom.comp
    (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN)

/-- **The rotation `u'_ζ` of the reflection twist `C_m^δ`**, for an `m`-th root of unity `ζ` of `M`:
the automorphism over `F` of `C_m^δ` descending the rotation `(P, Y) ↦ (P, ζ Y)` of `C_m` over `M`
(`baseChangeMap_coverReflectionTwistCurveRotation`). Its pullback of rational functions is the
rotation of the reflection twist of `L`
(`coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation`).
-/
noncomputable def coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace :=
  homOfAlgHom (rotationAut hgen hy hS hR hnegR hξ hN htrace hmN ζ).toAlgHom

/-- **The rotation `u'_ζ` pulls functions back by the rotation of the reflection twist of `L`**,
which is the restriction of the rotation `y ⊗ c ↦ y ⊗ ζ c` of `L ⊗[F] M`. -/
@[simp]
theorem
    coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation
    (ζ : rootsOfUnity m M)
    (a : (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme.functionField) :
    haveI : NeZero m := .of_neZero_natCast F
    coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace
        ((coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN
          ζ).hom.functionFieldMap a) =
      coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ
        (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a) := by
  rw [← Scheme.Hom.functionFieldAlgHom_apply F, coverReflectionTwistCurveRotation,
    functionFieldAlgHom_homOfAlgHom]
  simp [rotationAut]

/-- **The rotation by `1` is the identity.** -/
@[simp]
theorem coverReflectionTwistCurveRotation_one :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN 1 = 𝟙 _ := by
  rw [coverReflectionTwistCurveRotation, map_one]
  exact homOfAlgHom_id

/-- **The rotations compose as the roots of unity multiply**: `u'_ζ` followed by `u'_η` is
`u'_(ζ η)`. -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistCurveRotation_comp (ζ η : rootsOfUnity m M) :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN η =
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN (ζ * η) := by
  rw [coverReflectionTwistCurveRotation, coverReflectionTwistCurveRotation, homOfAlgHom_comp,
    coverReflectionTwistCurveRotation, map_mul]
  exact congrArg homOfAlgHom (AlgHom.ext fun a ↦ by simp)

/-- The rotations are automorphisms of `C_m^δ`: the inverse of `u'_ζ` is `u'_ζ⁻¹`. -/
instance (ζ : rootsOfUnity m M) :
    IsIso (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) :=
  ⟨coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹, by simp, by simp⟩

/-- **The inverse of the rotation `u'_ζ` of `C_m^δ` is `u'_ζ⁻¹`.** -/
@[simp]
theorem inv_coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    inv (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- **Different roots of unity give different rotations of `C_m^δ`.** -/
theorem coverReflectionTwistCurveRotation_injective :
    Function.Injective
      (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN) := by
  have : NeZero m := .of_neZero_natCast F
  intro ζ η h
  have h' := congrArg (fun f ↦ f.hom.functionFieldAlgHom F) h
  simp only [coverReflectionTwistCurveRotation, functionFieldAlgHom_homOfAlgHom, rotationAut,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h'
  exact coverTwistRotation_injective hgen hy hS hR hnegR hξ hN htrace hmN
    ((AlgEquiv.autCongr _).injective (AlgEquiv.coe_toAlgHom_injective h'))

variable [IsGalois F M]

/-- **The rotation `u'_ζ` descends the rotation `u_ζ` of `C_m` over `M`**: the comparison
`φ : C_m^δ ⊗ M ≅ C_m ⊗ M` carries the base change of `u'_ζ` to `u_ζ`, that is,
`u'_ζ ⊗ M = φ⁻¹ ∘ u_ζ ∘ φ`. -/
theorem baseChangeMap_coverReflectionTwistCurveRotation (ζ : rootsOfUnity m M) :
    baseChangeMap M (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom ≫
        coverCurveBaseChangeRotation hgen hy hS hR hnegR ζ ≫
          (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).inv := by
  have : NeZero m := .of_neZero_natCast F
  rw [← Iso.inv_comp_eq]
  refine hom_ext (baseChange_hom_ext_of_functionFieldMap (by simp only [comp_over]) fun z ↦ ?_)
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a c =>
    -- `coverTwistRotation` is by definition the restriction of the rotation of `L ⊗[F] M`.
    have hrot (x : coverReflectionTwist hgen hy hS hR hnegR hξ hN htrace) :
        (coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ x : L ⊗[F] M) =
          kummerRotationBaseChange F hy hgen
            (finrank_eq_of_pow_eq_coverFunction hgen hy hS hR hnegR) ζ x :=
      coe_kummerTwistRotation_apply ..
    have hu :=
      coverReflectionTwistCurveFunctionFieldEquiv_functionFieldMap_coverReflectionTwistCurveRotation
        hgen hy hS hR hnegR hξ hN htrace hmN ζ a
    simp only [comp_hom, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply,
      functionFieldMap_baseChangeMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Scheme.Hom.functionFieldAlgHom_apply,
      functionFieldMap_coverReflectionTwistCurveBaseChangeIso_inv,
      functionFieldMap_coverCurveBaseChangeRotation, AlgEquiv.apply_symm_apply, map_mul, hu, hrot,
      kummerRotationBaseChange_one_tmul]

/-- **The dihedral relation**: the reflection `w'` of `C_m^δ` conjugates the rotation `u'_ζ` to
`u'_ζ⁻¹`. -/
@[reassoc]
theorem coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveReflection
    (ζ : rootsOfUnity m M) :
    coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace =
      coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ := by
  have : NeZero m := .of_neZero_natCast F
  refine functionFieldAlgHom_injective (AlgHom.ext fun a ↦
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace).injective ?_)
  -- On the reflection twist of `L`, the dihedral relation `w' u'_ζ w' = u'_ζ⁻¹` reads
  -- `u'_ζ w' = w' u'_ζ⁻¹`, since `w'` is an involution.
  have h : AlgEquiv.quadraticTwistInvolution _ _ _ *
      coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ *
      AlgEquiv.quadraticTwistInvolution _ _ _ =
        coverTwistRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ :=
    quadraticTwistInvolution_mul_kummerTwistRotation_mul_quadraticTwistInvolution ..
  have key := congrArg (AlgEquiv.quadraticTwistInvolution _ _ _ * ·) h
  simp only [← mul_assoc, AlgEquiv.quadraticTwistInvolution_mul_self, one_mul] at key
  simpa [Scheme.Hom.functionFieldAlgHom_comp] using DFunLike.congr_fun key
    (coverReflectionTwistCurveFunctionFieldEquiv hgen hy hS hR hnegR hξ hN htrace a)

end WeierstrassCurve.Affine
