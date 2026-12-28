/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.JacobianMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Curve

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
property (`TauCeti.AlgebraicGeometry.jacobianMap`). Every other automorphism of the curves, such
as a rotation, acts on their Jacobians through the same construction.

## Main definitions

* `WeierstrassCurve.Affine.coverJacobian`: the Jacobian `J_m` of `C_m`.
* `WeierstrassCurve.Affine.coverJacobianReflection`: the involution of `J_m` induced by `w`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobian`: the Jacobian `J_m^δ` of `C_m^δ`.
* `WeierstrassCurve.Affine.coverReflectionTwistJacobianReflection`: the involution of `J_m^δ`
  induced by `w'`.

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

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2.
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

end Twist

end WeierstrassCurve.Affine
