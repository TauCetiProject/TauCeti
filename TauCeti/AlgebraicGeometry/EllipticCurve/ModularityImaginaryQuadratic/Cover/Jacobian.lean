/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.JacobianMap.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Reflection.Rotation

/-!
# The Jacobians of an elliptic cyclic cover and of its reflection twist

Let `W` be an elliptic curve over a perfect field `F`, let `R` be a rational point and `n` an
integer, and put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `C_m : y ^ m = f` be
the cyclic cover of `WeierstrassCurve.Affine.coverCurve`, for `m` invertible in `F`, with its
reflection `w(P, Y) = (-P, Y⁻¹)` and its rational point `(O, 1)`. Let `C_m^δ` be its reflection
twist (`WeierstrassCurve.Affine.coverReflectionTwistCurve`) along the character of a finite Galois
extension `M / F` recording whether an automorphism fixes or inverts a primitive `N`-th root of
unity `ξ` with `ξ + ξ⁻¹ ∈ F`, with its reflection `w'` and its rational point `(O, 1)`.

This file defines the Jacobians `J_m = Pic⁰(C_m)` and `J_m^δ = Pic⁰(C_m^δ)`. They are abelian
varieties over `F`, of dimension `m` when `m ∣ n`, and the reflections act on them by involutions
of abelian varieties over `F`: the homomorphisms induced by `w` and `w'` through the Albanese
property (`TauCeti.AlgebraicGeometry.jacobianMap`). For `m ∣ N`, the rotations `u'_ζ` of `C_m^δ`
by the `m`-th roots of unity `ζ` of `M`
(`WeierstrassCurve.Affine.coverReflectionTwistCurveRotation`) act in the same way on `J_m^δ` by
automorphisms of abelian varieties over `F`, with the dihedral relations. The rotations need not
fix the rational point `(O, 1)` of `C_m^δ`; the action on the Jacobian does not depend on a base
point.

## Main definitions

* `WeierstrassCurve.Affine.coverJacobian`: the Jacobian `J_m` of `C_m`.
* `WeierstrassCurve.Affine.coverJacobianReflection`: the involution of `J_m` induced by `w`.
* `WeierstrassCurve.Affine.coverJacobianBaseChangeRotation`: the endomorphism of `(J_m)_M` induced
  by the rotation `u_ζ` of `C_m ⊗ M`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobian`: the Jacobian `J_m^δ` of `C_m^δ`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobianReflection`: the involution of `J_m^δ`
  induced by `w'`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobianRotation`: the automorphism of `J_m^δ`
  induced by `u'_ζ`.

## Main results

* `WeierstrassCurve.Affine.dim_coverJacobian` and
  `WeierstrassCurve.Affine.dim_coverReflectionTwistJacobian`: both Jacobians have dimension `m`,
  for `m ∣ n`.
* `WeierstrassCurve.Affine.abelJacobi_comp_coverJacobianReflection` and
  `WeierstrassCurve.Affine.abelJacobi_comp_coverReflectionTwistJacobianReflection`: the Abel–Jacobi
  morphisms based at `(O, 1)` intertwine the reflections of the curves and of their Jacobians.
* `WeierstrassCurve.Affine.coverJacobianReflection_comp_self` and
  `WeierstrassCurve.Affine.coverReflectionTwistJacobianReflection_comp_self`: the reflections of
  the Jacobians are involutions.
* `WeierstrassCurve.Affine.abelJacobi_comp_coverReflectionTwistJacobianRotation`: the Abel–Jacobi
  morphisms intertwine the rotations of `C_m^δ` and of `J_m^δ`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobianRotation_one`,
  `WeierstrassCurve.Affine.coverReflectionTwistJacobianRotation_comp`,
  `WeierstrassCurve.Affine.inv_coverReflectionTwistJacobianRotation` and
  `WeierstrassCurve.Affine.coverReflectionTwistJacobianRotation_comp_coverReflectionTwistJacobianReflection`:
  the roots of unity and the reflection act on `J_m^δ` through the dihedral group.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, Lemma 3.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry AbelianVariety.Hom
open scoped IntermediateField

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)
  [PerfectField F] [NeZero (m : F)]

section Cover

/-- **The Jacobian `J_m = Pic⁰(C_m)` of the cyclic cover**, for `m` invertible in the perfect field
`F`: an abelian variety over `F`. -/
noncomputable abbrev coverJacobian : AbelianVariety F :=
  jacobian ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F))

/-- **The Jacobian of `C_m` has dimension `m`**, for `m` invertible in `F` and `m ∣ n`. -/
theorem dim_coverJacobian (hmn : (m : ℤ) ∣ n) : (coverJacobian hgen hy hS hR hnegR).dim = m := by
  rw [Scheme.dim_jacobian, genus_coverCurve hgen hy hS hR hnegR hmn]

/-- **The reflection of the Jacobian `J_m`**: the homomorphism of abelian varieties induced by the
reflection `w` of `C_m`. -/
noncomputable def coverJacobianReflection :
    coverJacobian hgen hy hS hR hnegR ⟶ coverJacobian hgen hy hS hR hnegR :=
  jacobianMap (coverCurveReflection hgen hy hS hR hnegR).hom (comp_over _ _)
    (coverCurveOrigin_over hgen hy hS hR hnegR)

/-- The reflection of `J_m` is the homomorphism induced by `w`, for any rational point of `C_m`. -/
theorem coverJacobianReflection_eq_jacobianMap
    {x₀ : Spec (.of F) ⟶ (coverCurve hgen hy hS hR hnegR).toScheme}
    (hx₀ : x₀ ≫ ((coverCurve hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _) :
    coverJacobianReflection hgen hy hS hR hnegR =
      jacobianMap (coverCurveReflection hgen hy hS hR hnegR).hom (comp_over _ _) hx₀ :=
  jacobianMap_eq_jacobianMap ..

/-- **The reflection of `J_m` is induced by `w`**: the Abel–Jacobi morphism of `C_m` based at
`(O, 1)` carries `w` to the reflection of `J_m`. -/
@[reassoc]
theorem abelJacobi_comp_coverJacobianReflection :
    abelJacobi _ (coverCurveOrigin_over hgen hy hS hR hnegR) (jacobianRepresentableBy _) ≫
        toOverHom (coverJacobianReflection hgen hy hS hR hnegR) =
      Over.homMk _ (comp_over (coverCurveReflection hgen hy hS hR hnegR).hom (Spec (.of F))) ≫
        abelJacobi _ (coverCurveOrigin_over hgen hy hS hR hnegR) (jacobianRepresentableBy _) :=
  abelJacobi_comp_jacobianMap _ _ _ _ (coverCurveOrigin_coverCurveReflection hgen hy hS hR hnegR)

/-- **The reflection of `J_m` is an involution.** -/
@[reassoc (attr := simp)]
theorem coverJacobianReflection_comp_self :
    coverJacobianReflection hgen hy hS hR hnegR ≫ coverJacobianReflection hgen hy hS hR hnegR =
      𝟙 _ :=
  jacobianMap_comp_self_of_comp_self _ _ _ <| by
    rw [← comp_hom, coverCurveReflection_comp_self, id_hom]

end Cover

section BaseChange

variable {M : Type u} [Field M] [Algebra F M] [FiniteDimensional F M]

/-- **The rotation of the Jacobian `J_m` over `M`**: the endomorphism of `(J_m)_M` induced by the
rotation `u_ζ` of `C_m ⊗ M`, for an `m`-th root of unity `ζ` of `M`. -/
noncomputable def coverJacobianBaseChangeRotation (ζ : rootsOfUnity m M) :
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

/-- The rotations of `J_m` over `M` are automorphisms: the inverse of the rotation by `ζ` is the
rotation by `ζ⁻¹`. -/
instance (ζ : rootsOfUnity m M) :
    IsIso (coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ) :=
  ⟨coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ⁻¹, by simp, by simp⟩

/-- The inverse of the rotation of `J_m` over `M` by `ζ` is the rotation by `ζ⁻¹`. -/
@[simp]
theorem inv_coverJacobianBaseChangeRotation (ζ : rootsOfUnity m M) :
    inv (coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ) =
      coverJacobianBaseChangeRotation hgen hy hS hR hnegR ζ⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

end BaseChange

section Twist

variable {M : Type u} [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M] {N : ℕ}
  {ξ : M} (hξ : IsPrimitiveRoot ξ N) (hN : 2 < N) (htrace : ξ + ξ⁻¹ ∈ Set.range (algebraMap F M))

/-- **The Jacobian `J_m^δ = Pic⁰(C_m^δ)` of the reflection twist**, for `m` invertible in the
perfect field `F`: an abelian variety over `F`. -/
noncomputable abbrev coverReflectionTwistJacobian : AbelianVariety F :=
  jacobian ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘ Spec (.of F))

/-- **The Jacobian of the reflection twist has dimension `m`**, for `m` invertible in `F` and
`m ∣ n`. -/
theorem dim_coverReflectionTwistJacobian (hmn : (m : ℤ) ∣ n) :
    (coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace).dim = m := by
  rw [Scheme.dim_jacobian, genus_coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace hmn]

/-- **The reflection of the Jacobian `J_m^δ`**: the homomorphism of abelian varieties over `F`
induced by the reflection `w'` of `C_m^δ`. -/
noncomputable def coverReflectionTwistJacobianReflection :
    coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace :=
  jacobianMap (coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace).hom
    (comp_over _ _) (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)

/-- The reflection of `J_m^δ` is the homomorphism induced by `w'`, for any rational point of
`C_m^δ`. -/
theorem coverReflectionTwistJacobianReflection_eq_jacobianMap
    {x₀ : Spec (.of F) ⟶ (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme}
    (hx₀ : x₀ ≫ ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘
      Spec (.of F)) = 𝟙 _) :
    coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace =
      jacobianMap (coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace).hom
        (comp_over _ _) hx₀ :=
  jacobianMap_eq_jacobianMap ..

/-- **The reflection of `J_m^δ` is induced by `w'`**: the Abel–Jacobi morphism of `C_m^δ` based at
`(O, 1)` carries `w'` to the reflection of `J_m^δ`. -/
@[reassoc]
theorem abelJacobi_comp_coverReflectionTwistJacobianReflection :
    abelJacobi _ (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)
        (jacobianRepresentableBy _) ≫
        toOverHom (coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace) =
      Over.homMk _ (comp_over
          (coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN htrace).hom
          (Spec (.of F))) ≫
        abelJacobi _ (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)
          (jacobianRepresentableBy _) :=
  abelJacobi_comp_jacobianMap _ _ _ _
    (coverReflectionTwistCurveOrigin_coverReflectionTwistCurveReflection hgen hy hS hR hnegR hξ hN
      htrace)

/-- **The reflection of `J_m^δ` is an involution.** -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistJacobianReflection_comp_self :
    coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace = 𝟙 _ :=
  jacobianMap_comp_self_of_comp_self _ _ _ <| by
    rw [← comp_hom, quadraticTwistInvolution_comp_self, id_hom]

variable (hmN : m ∣ N)

/-- **The rotation of the Jacobian `J_m^δ`**: the automorphism of abelian varieties over `F`
induced by the rotation `u'_ζ` of `C_m^δ`. -/
noncomputable def coverReflectionTwistJacobianRotation (ζ : rootsOfUnity m M) :
    coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace ⟶
      coverReflectionTwistJacobian hgen hy hS hR hnegR hξ hN htrace :=
  jacobianMap (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ).hom
    (comp_over _ _) (coverReflectionTwistCurveOrigin_over hgen hy hS hR hnegR hξ hN htrace)

/-- The rotation of `J_m^δ` is the homomorphism induced by `u'_ζ`, for any rational point of
`C_m^δ`. -/
theorem coverReflectionTwistJacobianRotation_eq_jacobianMap (ζ : rootsOfUnity m M)
    {x₀ : Spec (.of F) ⟶ (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme}
    (hx₀ : x₀ ≫ ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘
      Spec (.of F)) = 𝟙 _) :
    coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ =
      jacobianMap (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ).hom
        (comp_over _ _) hx₀ :=
  jacobianMap_eq_jacobianMap ..

/-- **The rotation of `J_m^δ` is induced by `u'_ζ`**: for any rational point `x₀` of `C_m^δ`, the
Abel–Jacobi morphism based at `x₀` followed by the rotation of `J_m^δ` is `u'_ζ` followed by the
Abel–Jacobi morphism based at `u'_ζ(x₀)`. -/
@[reassoc]
theorem abelJacobi_comp_coverReflectionTwistJacobianRotation (ζ : rootsOfUnity m M)
    {x₀ y₀ : Spec (.of F) ⟶ (coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme}
    (hx₀ : x₀ ≫ ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘
      Spec (.of F)) = 𝟙 _)
    (hy₀ : y₀ ≫ ((coverReflectionTwistCurve hgen hy hS hR hnegR hξ hN htrace).toScheme ↘
      Spec (.of F)) = 𝟙 _)
    (hxy : x₀ ≫ (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ).hom =
      y₀) :
    abelJacobi _ hx₀ (jacobianRepresentableBy _) ≫
        toOverHom (coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      Over.homMk _ (comp_over
          (coverReflectionTwistCurveRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ).hom
          (Spec (.of F))) ≫
        abelJacobi _ hy₀ (jacobianRepresentableBy _) := by
  rw [coverReflectionTwistJacobianRotation_eq_jacobianMap _ _ _ _ _ _ _ _ _ _ hx₀]
  exact abelJacobi_comp_jacobianMap _ _ _ _ hxy

/-- **The rotation of `J_m^δ` by `1` is the identity.** -/
@[simp]
theorem coverReflectionTwistJacobianRotation_one :
    coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN 1 = 𝟙 _ := by
  simp only [coverReflectionTwistJacobianRotation, coverReflectionTwistCurveRotation_one, id_hom]
  exact jacobianMap_id _

/-- **The rotations of `J_m^δ` compose as the roots of unity multiply.** -/
@[reassoc (attr := simp)]
theorem coverReflectionTwistJacobianRotation_comp (ζ η : rootsOfUnity m M) :
    coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN η =
      coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN (ζ * η) := by
  simp only [coverReflectionTwistJacobianRotation, jacobianMap_comp_jacobianMap, ← comp_hom,
    coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveRotation]

/-- The rotations of `J_m^δ` are automorphisms: the inverse of the rotation by `ζ` is the rotation
by `ζ⁻¹`. -/
instance (ζ : rootsOfUnity m M) :
    IsIso (coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) :=
  ⟨coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹, by simp, by simp⟩

/-- **The inverse of the rotation of `J_m^δ` by `ζ` is the rotation by `ζ⁻¹`.** -/
@[simp]
theorem inv_coverReflectionTwistJacobianRotation (ζ : rootsOfUnity m M) :
    inv (coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ) =
      coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

/-- **The dihedral relation on `J_m^δ`**: the reflection of `J_m^δ` conjugates the rotation by `ζ`
to the rotation by `ζ⁻¹`. -/
@[reassoc]
theorem coverReflectionTwistJacobianRotation_comp_coverReflectionTwistJacobianReflection
    (ζ : rootsOfUnity m M) :
    coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ ≫
        coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace =
      coverReflectionTwistJacobianReflection hgen hy hS hR hnegR hξ hN htrace ≫
        coverReflectionTwistJacobianRotation hgen hy hS hR hnegR hξ hN htrace hmN ζ⁻¹ := by
  rw [coverReflectionTwistJacobianRotation, coverReflectionTwistJacobianRotation,
    coverReflectionTwistJacobianReflection, jacobianMap_comp_jacobianMap,
    jacobianMap_comp_jacobianMap]
  simp only [← comp_hom,
    coverReflectionTwistCurveRotation_comp_coverReflectionTwistCurveReflection]

end Twist

end WeierstrassCurve.Affine
