/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.CircleLift
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Real

/-!
# The `Spinᶜ` lift of the rotations of `ℝ³` about an axis

An oriented plane field `ξ` on an oriented Riemannian three-manifold, given as the orthogonal
complement of a unit vector field `R`, reduces the structure group of the oriented frame bundle
from `SO(3)` to `SO(2)`: the oriented orthonormal frames `(R, f₁, f₂)` adapted to `R`. Its
canonical `Spinᶜ` structure is associated to this reduction through a homomorphism
`SO(2) → Spinᶜ(3)` lifting the inclusion `SO(2) ⊆ SO(3)`. This file constructs that homomorphism.

Write `e₀, e₁, e₂` for the standard basis of `ℝ³`. Here `SO(2)` is the group
`TauCeti.axisRotationGroup` of rotations of `ℝ³` fixing `e₀`, and a rotation `g` turns the plane
`⟨e₁, e₂⟩` by its angle `TauCeti.axisRotationAngle g`, a unit complex number; both are in
`TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation`.

The **lift** `TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` is the lift
`CliffordAlgebra.spinCCircle` of the rotations of the plane `⟨e₁, e₂⟩`, applied to the angle. In
the coordinate group `Spinᶜ(3)` of the positive-definite form, `spinCCircle` is taken on the pair
`(e₂, e₁)`, for which the plane turns from `e₁` towards `e₂`. So on `θ ↦ exp(iθ)` the lift is
`[exp(θ e₂e₁ / 2), exp(iθ / 2)]`, with `exp(θ e₂e₁ / 2) = cos(θ / 2) + sin(θ / 2) e₂e₁`
(`CliffordAlgebra.spinCCircle_exp`); this is the formula `[exp(θ e₁e₂ / 2), exp(iθ / 2)]` of the
convention `v² = -‖v‖²`. It closes up at `θ = 2π` only because both entries change sign. Its
rotation is `g` (`TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`), so it lifts the inclusion
along the rotation homomorphism `Spinᶜ(3) → SO(3)`
(`TauCeti.toSpecialOrthogonal_comp_axisSpinCLift`), and its determinant character is the angle
(`TauCeti.det_axisSpinCLift`). So the determinant line of the associated `Spinᶜ` structure is
the plane field, as a complex line; that identification of line bundles is
`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`, in
`TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant`. Continuity is in
`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.AxisRotation`.

## Main definitions

* `TauCeti.axisSpinCircle`: the circle `c(z) = Re z + Im z e₂ e₁` of `Spin(3)` over the rotations
  about the first axis.
* `TauCeti.axisSpinCLift`: the lift `SO(2) → Spinᶜ(3)`.

## Main results

* `TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`,
  `TauCeti.toSpecialOrthogonal_comp_axisSpinCLift`: the rotation of `axisSpinCLift g` is `g`.
* `TauCeti.axisSpinCLift_eq_mk`: the rotation of angle `z²` lifts to `[c(z), z]`.
* `TauCeti.det_axisSpinCLift`: the determinant character of `axisSpinCLift g` is the angle of
  `g`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The circle of `Spin(3)` over the rotations about the first axis**,
`c(z) = Re z + Im z e₂ e₁`, which rotates the plane `⟨e₁, e₂⟩` by `z²`. The lift
`TauCeti.axisSpinCLift` of the rotation of angle `z²` is `[c(z), z]`
(`TauCeti.axisSpinCLift_eq_mk`). -/
def axisSpinCircle : Circle →* spinGroup (realCliffordForm 3 0) :=
  spinCircle (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
    (isOrtho_realCliffordForm_single (by decide) 1 1)
    (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])

/-- `axisSpinCircle` is the circle subgroup `CliffordAlgebra.spinCircle` of `(e₂, e₁)`. -/
theorem axisSpinCircle_eq_spinCircle :
    axisSpinCircle =
      spinCircle (realCliffordForm 3 0) (Pi.single 2 1) (Pi.single 1 1)
        (isOrtho_realCliffordForm_single (by decide) 1 1)
        (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul]) :=
  (rfl)

/-- The Clifford element of `c(z)` is `Re z + Im z e₂ e₁`. -/
@[simp]
theorem coe_axisSpinCircle (z : Circle) :
    (axisSpinCircle z : CliffordAlgebra (realCliffordForm 3 0)) =
      algebraMap ℝ _ (z : ℂ).re +
        (z : ℂ).im • (ι (realCliffordForm 3 0) (Pi.single 2 1) *
          ι (realCliffordForm 3 0) (Pi.single 1 1)) :=
  coe_spinCircle _ _ z

/-- The circle `c` sends `-1` to the central element `-1` of `Spin(3)`. -/
@[simp]
theorem axisSpinCircle_neg_one :
    axisSpinCircle (-1) = spinGroup.negOne _ (nondegenerate_realCliffordForm 3 0).ne_zero :=
  spinCircle_neg_one _ _

/-- **The `Spinᶜ` lift of the rotations of `ℝ³` about the first axis**: the homomorphism
`SO(2) → Spinᶜ(3)` sending a rotation of angle `z` to the lift `CliffordAlgebra.spinCCircle z` of
the rotations of the plane `⟨e₁, e₂⟩`. Its rotation is `g`
(`TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`) and its determinant character is the angle
(`TauCeti.det_axisSpinCLift`). -/
def axisSpinCLift : axisRotationGroup →* realCliffordSpinCGroupZero 3 :=
  (spinCCircle (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero
    (Pi.single 2 1) (Pi.single 1 1) (isOrtho_realCliffordForm_single (by decide) 1 1)
    (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])).comp
    axisRotationAngle

/-- `axisSpinCLift` is the plane lift `CliffordAlgebra.spinCCircle` of `(e₂, e₁)` composed with
the angle. -/
theorem axisSpinCLift_eq_comp :
    axisSpinCLift =
      (spinCCircle (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero
        (Pi.single 2 1) (Pi.single 1 1) (isOrtho_realCliffordForm_single (by decide) 1 1)
        (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one,
          one_mul])).comp axisRotationAngle :=
  (rfl)

/-- **The lift of a rotation about the first axis in terms of a square root of its angle**: the
rotation of angle `z²` lifts to `[c(z), z]`. -/
theorem axisSpinCLift_eq_mk {r : axisRotationGroup} {z : Circle}
    (hr : axisRotationAngle r = z ^ 2) :
    axisSpinCLift r =
      spinCGroup.mk _ (nondegenerate_realCliffordForm 3 0).ne_zero (axisSpinCircle z, z) := by
  rw [axisSpinCLift_eq_comp, MonoidHom.comp_apply, hr, spinCCircle_sq, axisSpinCircle_eq_spinCircle]

/-- **The determinant character of `axisSpinCLift g` is the angle of `g`.** -/
@[simp]
theorem det_axisSpinCLift (g : axisRotationGroup) :
    spinCGroup.det _ _ (axisSpinCLift g) = axisRotationAngle g := by
  simp [axisSpinCLift_eq_comp]

/-- `axisSpinCLift` lifts the inclusion of the rotations about the first axis into the linear
automorphisms of `ℝ³` along the rotation homomorphism of `Spinᶜ(3)`. -/
theorem toSpecialOrthogonal_comp_axisSpinCLift :
    ((QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm 3 0) _)).comp axisSpinCLift =
      (euclideanLinearEquivHom ℝ (Fin 3)).comp axisRotationGroup.subtype := by
  refine MonoidHom.ext fun g ↦ LinearEquiv.toLinearMap_injective <|
    (Pi.basisFun ℝ (Fin (3 + 0))).ext fun i ↦ funext fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [axisSpinCLift_eq_comp, axisRotation_apply_one, axisRotation_apply_two,
      toSpecialOrthogonal_spinCCircle_apply_of_isOrtho (hu :=
        isOrtho_realCliffordForm_single (show (2 : Fin (3 + 0)) ≠ 0 by decide) 1 1)
        (hw := isOrtho_realCliffordForm_single (show (1 : Fin (3 + 0)) ≠ 0 by decide) 1 1)]

/-- **The rotation of `axisSpinCLift g` is `g`**, read on coordinate vectors. -/
theorem toSpecialOrthogonal_axisSpinCLift_apply (g : axisRotationGroup) (v : Fin (3 + 0) → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ _ (axisSpinCLift g) :
        (Fin (3 + 0) → ℝ) ≃ₗ[ℝ] (Fin (3 + 0) → ℝ)) v =
      WithLp.ofLp ((g : ℝ³ →L[ℝ] ℝ³) (WithLp.toLp 2 v)) := by
  simpa using LinearEquiv.congr_fun (DFunLike.congr_fun toSpecialOrthogonal_comp_axisSpinCLift g) v

end TauCeti
