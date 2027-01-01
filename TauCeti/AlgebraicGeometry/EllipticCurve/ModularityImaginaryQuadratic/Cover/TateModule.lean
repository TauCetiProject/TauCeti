/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.QuadraticTwist
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Jacobian

/-!
# Tate modules of the Jacobian of an elliptic cyclic cover and of its reflection twist

Let `C_m` be the cyclic cover `WeierstrassCurve.Affine.coverCurve` of an elliptic curve over a
perfect field `F`, with Jacobian `J_m` and reflection `w`. Let `C_m^δ` be its reflection twist
`WeierstrassCurve.Affine.coverReflectionTwistCurve` along the character `δ` of a finite Galois
extension `M / F` recording whether an automorphism fixes or inverts a primitive `N`-th root of
unity `ξ` with `ξ + ξ⁻¹ ∈ F`, and let `J_m^δ` be its Jacobian. Let `M` be embedded in the separable
closure of `F`.

For every prime `ℓ`, the isomorphism `φ : C_m^δ ⊗ M ≅ C_m ⊗ M` identifies `T_ℓ J_m^δ` with
`T_ℓ J_m`, where an element `σ` of the absolute Galois group of `F` acts on `T_ℓ J_m` by
`w ^ e(σ) ∘ σ`, with `e(σ) = 0` if `σ` fixes `ξ` and `e(σ) = 1` if `σ` inverts `ξ`
(`WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv`). The identification carries the
reflection `w'` of `J_m^δ` to `w`. For `m ∣ N` it carries the rotation `u'_ζ` of `J_m^δ`, which is
defined over `F`, to the rotation `u_ζ` of `J_m`, which is defined over `M`.

## Main definitions

* `WeierstrassCurve.Affine.coverJacobianBaseChangeRotation`: the rotation `u_ζ` of `(J_m)_M`.
* `WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv`: the Galois representation
  `T_ℓ J_m^δ` is the quadratic twist of `T_ℓ J_m` by the reflection along `δ`.

## Main results

* `WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv_galois_of_apply_eq` and
  `WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv_galois_of_apply_eq_inv`: the Galois
  action on `T_ℓ J_m^δ`, read in `T_ℓ J_m`.
* `WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv_reflection` and
  `WeierstrassCurve.Affine.coverReflectionTwistTateModuleEquiv_rotation`: the identification carries
  `w'` to `w` and `u'_ζ` to `u_ζ`.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped IntermediateField TauCeti.AlgebraicGeometry.AbelianVariety.Hom

universe u

namespace WeierstrassCurve.Affine

noncomputable section

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  [PerfectField F] [NeZero (m : F)] {M : Type u} [Field M] [Algebra F M] [FiniteDimensional F M]

/-! ### The rotations of `J_m` over `M` -/

/-- **The rotation of the Jacobian `J_m` over `M`**: the endomorphism of `(J_m)_M` induced by the
rotation `u_ζ` of `C_m ⊗ M`, for an `m`-th root of unity `ζ` of `M`. -/
def coverJacobianBaseChangeRotation (ζ : rootsOfUnity m M) :
    (coverJacobian hgen hy hS hR hnegR).baseChange M ⟶
      (coverJacobian hgen hy hS hR hnegR).baseChange M :=
  jacobianMapOfBaseChange (coverCurveOrigin_over hgen hy hS hR hnegR)
    (coverCurveOrigin_over hgen hy hS hR hnegR) (coverCurveBaseChangeRotation hgen hy hS hR hnegR ζ)

/-- The rotation of `J_m` over `M` is the homomorphism induced by `u_ζ`, for any rational points of
`C_m`. -/
theorem coverJacobianBaseChangeRotation_eq_jacobianMapOfBaseChange (ζ : rootsOfUnity m M)
    {x₀ x₁ : Spec (.of F) ⟶ (coverCurve hgen hy hS hR hnegR).toScheme}
    (hx₀ : x₀ ≫ ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _)
    (hx₁ : x₁ ≫ ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _) :
    coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ =
      jacobianMapOfBaseChange hx₀ hx₁ (coverCurveBaseChangeRotation hgen hy hS hR hnegR ζ) :=
  jacobianMapOfBaseChange_eq ..

/-- The rotation of `J_m` by `1` is the identity. -/
@[simp]
theorem coverJacobianBaseChangeRotation_one :
    coverJacobianBaseChangeRotation hgen hy hS hR hnegR (1 : rootsOfUnity m M) = 𝟙 _ := by
  rw [coverJacobianBaseChangeRotation, coverCurveBaseChangeRotation_one, jacobianMapOfBaseChange_id]

/-- The rotations of `J_m` compose as the roots of unity multiply. -/
@[reassoc (attr := simp)]
theorem coverJacobianBaseChangeRotation_comp (ζ η : rootsOfUnity m M) :
    coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ ≫
        coverJacobianBaseChangeRotation hgen hy hS hR hnegR η =
      coverJacobianBaseChangeRotation hgen hy hS hR hnegR (ζ * η) := by
  simp only [coverJacobianBaseChangeRotation, jacobianMapOfBaseChange_comp,
    coverCurveBaseChangeRotation_comp]

/-! ### The Tate module of the reflection twist -/

variable {N : ℕ} {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N)
  (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M)) [IsGalois F M]
  (ℓ : ℕ) [Fact ℓ.Prime] [Algebra M (SeparableClosure F)] [IsScalarTower F M (SeparableClosure F)]

/-- **The Tate module of the Jacobian of the reflection twist.** The comparison
`φ : C_m^δ ⊗ M ≅ C_m ⊗ M` identifies the Galois representation `T_ℓ J_m^δ` with the quadratic twist
of `T_ℓ J_m` by the reflection `w` along the character `δ`. -/
def coverReflectionTwistTateModuleEquiv :
    ((coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModuleGaloisRepresentation
      ℓ).Equiv
      (((coverJacobian hgen hy hS hR hnegR).tateModuleGaloisRepresentation ℓ).quadraticTwist
        (tateMap ℓ (coverJacobianReflection hgen hy hS hR hnegR))
        (tateMap_mul_self_of_comp_self ℓ (coverJacobianReflection_comp_self hgen hy hS hR hnegR))
        ((hξ.cyclotomicQuadraticCharacter hN htrace).toMonoidHom.comp
          (AlgEquiv.restrictNormalHom M))
        (commute_tateModuleGaloisRepresentation_tateMap ℓ _)) :=
  tateModuleQuadraticTwistEquiv ℓ (coverJacobianReflection_comp_self hgen hy hS hR hnegR) _
    (jacobianQuadraticTwistIso _ _ _ (coverCurveOrigin_over hgen hy hS hR hnegR)
      (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)) fun g ↦ by
    rw [smul_jacobianQuadraticTwistIso_hom, coverJacobianReflection_eq_jacobianMap]

/-- The equivalence `coverReflectionTwistTateModuleEquiv` is induced by `φ`. -/
theorem coverReflectionTwistTateModuleEquiv_apply
    (x : (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModule ℓ) :
    coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ x =
      tateMapOfBaseChange ℓ (jacobianMapOfBaseChange
        (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)
        (coverCurveOrigin_over hgen hy hS hR hnegR)
        (coverReflectionTwistCurveBaseChangeIso hgen hy hS hR hnegR hξ hN htrace).hom) x := by
  rw [coverReflectionTwistTateModuleEquiv, tateModuleQuadraticTwistEquiv_apply,
    jacobianQuadraticTwistIso_hom]

/-- **The Galois action on `T_ℓ J_m^δ` by the elements fixing `ξ`** is that on `T_ℓ J_m`. -/
theorem coverReflectionTwistTateModuleEquiv_galois_of_apply_eq {σ : AbsoluteGaloisGroup F}
    (hσ : σ (algebraMap M (SeparableClosure F) ξ) = algebraMap M (SeparableClosure F) ξ)
    (x : (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModule ℓ) :
    coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ
        ((coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN
          htrace).tateModuleGaloisRepresentation ℓ σ x) =
      (coverJacobian hgen hy hS hR hnegR).tateModuleGaloisRepresentation ℓ σ
        (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ x) := by
  have h : hξ.cyclotomicQuadraticCharacter hN htrace (AlgEquiv.restrictNormalHom M σ) = 1 :=
    (hξ.cyclotomicQuadraticCharacter_eq_one_iff hN htrace _).2 <|
      (algebraMap M (SeparableClosure F)).injective <|
        (σ.restrictNormal_commutes M ξ).trans hσ
  have h' := Representation.IntertwiningMap.isIntertwining _ _
    (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ).toIntertwiningMap σ x
  rw [Representation.quadraticTwist_apply_of_eq_one] at h'
  · exact h'
  · exact h

/-- **The Galois action on `T_ℓ J_m^δ` by the elements inverting `ξ`** is that on `T_ℓ J_m` followed
by the reflection. -/
theorem coverReflectionTwistTateModuleEquiv_galois_of_apply_eq_inv {σ : AbsoluteGaloisGroup F}
    (hσ : σ (algebraMap M (SeparableClosure F) ξ) = (algebraMap M (SeparableClosure F) ξ)⁻¹)
    (x : (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModule ℓ) :
    coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ
        ((coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN
          htrace).tateModuleGaloisRepresentation ℓ σ x) =
      tateMap ℓ (coverJacobianReflection hgen hy hS hR hnegR)
        ((coverJacobian hgen hy hS hR hnegR).tateModuleGaloisRepresentation ℓ σ
          (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ x)) := by
  have h : hξ.cyclotomicQuadraticCharacter hN htrace (AlgEquiv.restrictNormalHom M σ) = -1 :=
    (hξ.cyclotomicQuadraticCharacter_eq_neg_one_iff hN htrace _).2 <|
      (algebraMap M (SeparableClosure F)).injective <|
        (σ.restrictNormal_commutes M ξ).trans (by rw [hσ, map_inv₀])
  have h' := Representation.IntertwiningMap.isIntertwining _ _
    (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ).toIntertwiningMap σ x
  rw [Representation.quadraticTwist_apply_of_eq_neg_one] at h'
  · exact h'
  · exact h

/-- **The reflections correspond**: the identification of `T_ℓ J_m^δ` with `T_ℓ J_m` carries the
reflection `w'` of `J_m^δ` to the reflection `w` of `J_m`. -/
theorem coverReflectionTwistTateModuleEquiv_reflection
    (x : (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModule ℓ) :
    coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ
        (tateMap ℓ (coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace) x) =
      tateMap ℓ (coverJacobianReflection hgen hy hS hR hnegR)
        (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ x) := by
  rw [coverReflectionTwistTateModuleEquiv_apply, coverReflectionTwistTateModuleEquiv_apply,
    ← tateModuleJacobianQuadraticTwistEquiv_apply, ← tateModuleJacobianQuadraticTwistEquiv_apply,
    coverJacobianReflection_eq_jacobianMap _ _ _ _ _ (coverCurveOrigin_over hgen hy hS hR hnegR),
    coverReflectionTwistJacobianReflection_eq_jacobianMap _ _ _ _ _ _ _ _
      (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)]
  exact tateModuleJacobianQuadraticTwistEquiv_tateMap_quadraticTwistInvolution ..

/-- **The rotations correspond**: for `m ∣ N`, the identification of `T_ℓ J_m^δ` with `T_ℓ J_m`
carries the rotation `u'_ζ` of `J_m^δ`, defined over `F`, to the rotation `u_ζ` of `J_m`, defined
over `M`. -/
theorem coverReflectionTwistTateModuleEquiv_rotation (hmN : m ∣ N) (ζ : rootsOfUnity m M)
    (x : (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).tateModule ℓ) :
    coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ
        (tateMap ℓ (coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ)
          x) =
      tateMapOfBaseChange ℓ (coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ)
        (coverReflectionTwistTateModuleEquiv hgen hy hS hR hnegR hξ hN htrace ℓ x) := by
  rw [coverReflectionTwistTateModuleEquiv_apply, coverReflectionTwistTateModuleEquiv_apply,
    ← tateModuleJacobianQuadraticTwistEquiv_apply, ← tateModuleJacobianQuadraticTwistEquiv_apply,
    coverReflectionTwistJacobianRotation_eq_jacobianMap _ _ _ _ _ _ _ _ _ _
      (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)]
  exact tateModuleJacobianQuadraticTwistEquiv_tateMap _ _ _ _ _ _ _ _ _ _ _ _
    (by
      rw [baseChangeMap_coverReflectionTwistCurveRotation, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]) x

end

end WeierstrassCurve.Affine
