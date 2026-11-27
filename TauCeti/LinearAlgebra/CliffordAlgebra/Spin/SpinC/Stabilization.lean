/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.UnitaryCons
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift

/-!
# Stabilizing the `Spinᶜ` lift of a plane field to the `U(2)` lift

Let `Y` be an oriented Riemannian three-manifold with a unit vector field `R` and the oriented plane
field `ξ = R^⊥`, and let `X = S¹ × Y` with the product metric and the unit vector field `∂ₛ`. The
almost complex structure `J` on `X` with `J ∂ₛ = R` that turns `ξ` by a right angle is compatible
with the metric, so `X` carries two `Spinᶜ` structures with the same determinant line: the
canonical `Spinᶜ` structure of `J`, associated to the unitary frames of `J` through the lift
`U(2) → Spinᶜ(4)`, and the stabilization of the `Spinᶜ` structure of `ξ`, associated to the frames
of `Y` adapted to `R` through the lift `SO(2) → Spinᶜ(3)` followed by the stabilization
`Spinᶜ(3) → Spinᶜ(4)` that adds the line `ℝ ∂ₛ` first. Equality of determinant lines does not
identify two `Spinᶜ` structures. This file proves the identification at the level of structure
groups: the two homomorphisms `SO(2) → Spinᶜ(4)` agree.

**The stabilization.** Prepending a first coordinate `0` is a quadratic isometry `ℝⁿ → ℝⁿ⁺¹` of the
positive-definite coordinate forms (`TauCeti.realCliffordSpinFirstInclusionIsometry`). It induces
the injective homomorphism `[s, z] ↦ [s, z]` from `Spinᶜ(n)` to `Spinᶜ(n + 1)`
(`TauCeti.realCliffordSpinCFirstInclusion`), whose rotation fixes the first coordinate and acts by
the rotation of the source on the others
(`TauCeti.toSpecialOrthogonal_realCliffordSpinCFirstInclusion_cons`).

**The comparison.** On `ℝ⁴` with standard basis `e₀, e₁, e₂, e₃`, let `J₀` be the orthogonal
complex structure with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`, the model of `J` in a frame
`(∂ₛ, R, f₁, f₂)`. A rotation `g` of `ℝ³` about its first axis, turning `⟨e₁, e₂⟩` by the angle `z`,
stabilizes to the unitary transformation `1 ⊕ g` of `ℝ⁴`
(`EuclideanSpace.unitaryConsHom`), which commutes with `J₀`
(`TauCeti.stabilizedAxisRotation`) and is the unitary matrix `diag (1, z)` in the complex
coordinates of the standard frame
(`TauCeti.centralizerToUnitaryGroup_stabilizedAxisRotation`). The main theorem is

`realCliffordSpinCFirstInclusion 3 (axisSpinCLift g) = unitarySpinCLift (1 ⊕ g)`

(`TauCeti.realCliffordSpinCFirstInclusion_axisSpinCLift`, and as homomorphisms
`TauCeti.realCliffordSpinCFirstInclusion_comp_axisSpinCLift`).

Both sides are lifts of the plane rotations `CliffordAlgebra.spinCCircle`, but in two conventions:
the axis lift is taken for the positive-definite form on the ordered pair `(e₂, e₁)` of `ℝ³`, the
unitary lift for the form `v ↦ -‖v‖²` on the pair `(e₂, e₃)` of `ℝ⁴`. They are compared through
the frame comparison of `Spinᶜ` groups (`OrthonormalBasis.realSpinCGroupHom`), which reverses the
order of the pair because it sends a bivector `ι u ι w` to `-ι u ι w = ι w ι u`
(`OrthonormalBasis.realSpinCGroupHom_spinCCircle`).

## Main definitions

* `TauCeti.realCliffordSpinCFirstInclusion n`: the stabilization `Spinᶜ(n) → Spinᶜ(n + 1)`.
* `TauCeti.stabilizedAxisRotation`: the homomorphism `g ↦ 1 ⊕ g` from the rotations of `ℝ³`
  about the first axis to the unitary group of `(ℝ⁴, J₀)`.

## Main results

* `TauCeti.toSpecialOrthogonal_realCliffordSpinCFirstInclusion_cons`,
  `TauCeti.det_realCliffordSpinCFirstInclusion`,
  `TauCeti.realCliffordSpinCFirstInclusion_injective`: the stabilization fixes the new first
  coordinate, preserves the determinant character and is injective.
* `TauCeti.realCliffordSpinCFirstInclusion_spinCCircle`: the stabilization sends the plane lift of
  `(eᵢ, eⱼ)` to that of `(eᵢ₊₁, eⱼ₊₁)`.
* `TauCeti.centralizerToUnitaryGroup_stabilizedAxisRotation`: the unitary matrix of `1 ⊕ g` is
  `diag (1, z)`.
* `TauCeti.realCliffordSpinCFirstInclusion_axisSpinCLift`: the stabilized axis lift is the unitary
  lift of `1 ⊕ g`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra QuadraticMap

namespace TauCeti

/-! ### The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)` by a first coordinate -/

section FirstInclusion

variable (n : ℕ) [NeZero n]

/-- **The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)` by a first coordinate**, `[s, z] ↦ [s, z]`,
induced by the quadratic isometry `ℝⁿ → ℝⁿ⁺¹` prepending a first coordinate `0`. Its rotation fixes
the first coordinate (`TauCeti.toSpecialOrthogonal_realCliffordSpinCFirstInclusion_cons`). -/
def realCliffordSpinCFirstInclusion :
    CliffordAlgebra.realCliffordSpinCGroupZero n →*
      CliffordAlgebra.realCliffordSpinCGroupZero (n + 1) :=
  (realCliffordSpinFirstInclusionIsometry n).spinCGroupMap _ _

/-- The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)` is the map induced by its defining quadratic
isometry. -/
theorem realCliffordSpinCFirstInclusion_eq_spinCGroupMap :
    realCliffordSpinCFirstInclusion n =
      (realCliffordSpinFirstInclusionIsometry n).spinCGroupMap _ _ :=
  (rfl)

/-- The stabilization sends `[s, z]` to `[s, z]`, with `s` stabilized by
`TauCeti.realCliffordSpinFirstInclusion`. -/
@[simp]
theorem realCliffordSpinCFirstInclusion_mk
    (p : CliffordAlgebra.realCliffordSpinGroupZero n × Circle) :
    realCliffordSpinCFirstInclusion n (spinCGroup.mk _ _ p) =
      spinCGroup.mk _ _ (realCliffordSpinFirstInclusion n p.1, p.2) := by
  rw [realCliffordSpinCFirstInclusion_eq_spinCGroupMap, Isometry.spinCGroupMap_mk,
    realCliffordSpinFirstInclusion_eq_spinGroupMap]

/-- The stabilization sends `[s, 1]` to `[s, 1]`, with `s` stabilized by
`TauCeti.realCliffordSpinFirstInclusion`. -/
@[simp]
theorem realCliffordSpinCFirstInclusion_ofSpin (s : CliffordAlgebra.realCliffordSpinGroupZero n) :
    realCliffordSpinCFirstInclusion n (spinCGroup.ofSpin _ _ s) =
      spinCGroup.ofSpin _ _ (realCliffordSpinFirstInclusion n s) := by
  simp [spinCGroup.ofSpin_apply]

/-- The stabilization sends the central element `[1, z]` to `[1, z]`. -/
@[simp]
theorem realCliffordSpinCFirstInclusion_ofCircle (z : Circle) :
    realCliffordSpinCFirstInclusion n (spinCGroup.ofCircle _ _ z) = spinCGroup.ofCircle _ _ z :=
  Isometry.spinCGroupMap_ofCircle _ _ _ z

/-- The stabilization preserves the determinant character. -/
@[simp]
theorem det_realCliffordSpinCFirstInclusion (x : CliffordAlgebra.realCliffordSpinCGroupZero n) :
    spinCGroup.det _ _ (realCliffordSpinCFirstInclusion n x) = spinCGroup.det _ _ x :=
  Isometry.det_spinCGroupMap _ _ _ x

/-- **The rotation of a stabilized element** acts on `(r, v) ∈ ℝ ⊕ ℝⁿ` as the rotation of the
source on `v`, fixing the first coordinate `r`. -/
@[simp]
theorem toSpecialOrthogonal_realCliffordSpinCFirstInclusion_cons
    (x : CliffordAlgebra.realCliffordSpinCGroupZero n) (r : ℝ) (v : Fin n → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ _ (realCliffordSpinCFirstInclusion n x) :
        (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Fin.cons r v) =
      Fin.cons r ((spinCGroup.toSpecialOrthogonal _ _ x : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) := by
  obtain ⟨⟨s, z⟩, rfl⟩ := spinCGroup.mk_surjective _ _ x
  rw [realCliffordSpinCFirstInclusion_mk, spinCGroup.toSpecialOrthogonal_mk,
    spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply,
    coe_spinToSpecialOrthogonal_apply, spinVectorAction_realCliffordSpinFirstInclusion_cons]

/-- **The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)` is injective.** -/
theorem realCliffordSpinCFirstInclusion_injective :
    Function.Injective (realCliffordSpinCFirstInclusion n) := by
  rw [realCliffordSpinCFirstInclusion_eq_spinCGroupMap]
  refine (realCliffordSpinFirstInclusionIsometry n).spinCGroupMap_injective _ _ ?_
  rw [← realCliffordSpinFirstInclusion_eq_spinGroupMap]
  exact realCliffordSpinFirstInclusion_injective n

/-- **The stabilization of a coordinate plane lift.** The stabilization `Spinᶜ(n) → Spinᶜ(n + 1)`
sends the lift `CliffordAlgebra.spinCCircle` of the rotations of the plane of `(eᵢ, eⱼ)` in `ℝⁿ` to
the lift of the rotations of the plane of `(eᵢ₊₁, eⱼ₊₁)` in `ℝⁿ⁺¹`. -/
theorem realCliffordSpinCFirstInclusion_spinCCircle {i j : Fin n} (hij : i ≠ j) (z : Circle) :
    realCliffordSpinCFirstInclusion n
        (spinCCircle (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero
          (Pi.single i 1) (Pi.single j 1) (isOrtho_realCliffordForm_single hij 1 1)
          (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])
          z) =
      spinCCircle (realCliffordForm (n + 1) 0) (nondegenerate_realCliffordForm (n + 1) 0).ne_zero
        (Pi.single i.succ 1) (Pi.single j.succ 1)
        (isOrtho_realCliffordForm_single (p := n + 1) (q := 0)
          ((Fin.succ_injective n).ne hij) 1 1)
        (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])
        z := by
  have hf (k : Fin n) := realCliffordSpinFirstInclusionIsometry_single n k 1
  rw [realCliffordSpinCFirstInclusion_eq_spinCGroupMap, spinCGroupMap_spinCCircle]
  · simp only [hf]
  case huw' =>
    rw [hf, hf]
    exact isOrtho_realCliffordForm_single (p := n + 1) (q := 0) ((Fin.succ_injective n).ne hij) 1 1
  case h' =>
    rw [hf, hf, realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul]

end FirstInclusion

/-! ### The stabilized axis lift is the unitary lift -/

section Comparison

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

variable {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)} (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)

include hJ₀ h₀ h₂ in
/-- In coordinates, `J₀` is `(x₀, x₁, x₂, x₃) ↦ (-x₁, x₀, -x₃, x₂)`. -/
private theorem unitary_apply_eq (x : ℝ⁴) :
    (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) x = WithLp.toLp 2 ![-x 1, x 0, -x 3, x 2] := by
  set b := EuclideanSpace.basisFun (Fin 4) ℝ
  have h₁ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (b 1) = -b 0 := by rw [← h₀, hJ₀]
  have h₃ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (b 3) = -b 2 := by rw [← h₂, hJ₀]
  conv_lhs => rw [← b.sum_repr x]
  simp only [Fin.sum_univ_four, map_add, map_smul, h₀, h₁, h₂, h₃]
  ext i
  fin_cases i <;> simp [b]

/-- In coordinates, `1 ⊕ g` is `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, Re z x₂ - Im z x₃, Im z x₂ + Re z x₃)`,
where `z` is the angle of `g`. -/
private theorem unitaryConsHom_axisRotation_apply_eq (g : axisRotationGroup) (x : ℝ⁴) :
    (EuclideanSpace.unitaryConsHom ℝ 3 g : ℝ⁴ →L[ℝ] ℝ⁴) x =
      WithLp.toLp 2 ![x 0, x 1,
        (axisRotationAngle g : ℂ).re * x 2 - (axisRotationAngle g : ℂ).im * x 3,
        (axisRotationAngle g : ℂ).im * x 2 + (axisRotationAngle g : ℂ).re * x 3] := by
  have hx : x = WithLp.toLp 2 (Fin.cons (x 0) (Fin.tail (WithLp.ofLp x))) := by simp
  rw [hx, EuclideanSpace.unitaryConsHom_apply_toLp_cons]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  simp only [Fin.cons_succ]
  fin_cases j
  · simp [Fin.tail]
  · simpa [Fin.tail] using axisRotation_apply_one g (WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  · simpa [Fin.tail] using axisRotation_apply_two g (WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))

include hJ₀ h₀ h₂ in
/-- The stabilization `1 ⊕ g` of a rotation of `ℝ³` about the first axis commutes with `J₀`. -/
private theorem unitaryConsHom_axisRotation_mem_centralizer (g : axisRotationGroup) :
    EuclideanSpace.unitaryConsHom ℝ 3 g ∈ Subgroup.centralizer {J₀} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  simp only [Submonoid.coe_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    unitaryConsHom_axisRotation_apply_eq, unitary_apply_eq hJ₀ h₀ h₂]
  ext i
  fin_cases i <;> simp <;> ring

/-- **The stabilization of the rotations about an axis into the unitary group of `(ℝ⁴, J₀)`**:
the homomorphism sending a rotation `g` of `ℝ³` about the first axis to `1 ⊕ g`
(`EuclideanSpace.unitaryConsHom`), which fixes `e₀`, sends `e₁` to itself and turns the plane
`⟨e₂, e₃⟩` by the angle of `g`, and so commutes with `J₀`. -/
def stabilizedAxisRotation : axisRotationGroup →* Subgroup.centralizer {J₀} :=
  ((EuclideanSpace.unitaryConsHom ℝ 3).comp axisRotationGroup.subtype).codRestrict _
    (unitaryConsHom_axisRotation_mem_centralizer hJ₀ h₀ h₂)

/-- The stabilized rotation `stabilizedAxisRotation g` is `1 ⊕ g`. -/
@[simp]
theorem coe_stabilizedAxisRotation_apply (g : axisRotationGroup) :
    (stabilizedAxisRotation hJ₀ h₀ h₂ g : unitary (ℝ⁴ →L[ℝ] ℝ⁴)) =
      EuclideanSpace.unitaryConsHom ℝ 3 g :=
  (rfl)

/-- **The unitary matrix of `1 ⊕ g` is `diag (1, z)`**, where `z` is the angle of `g`, in the
complex coordinates of the standard frame. -/
@[simp]
theorem centralizerToUnitaryGroup_stabilizedAxisRotation (g : axisRotationGroup) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).centralizerToUnitaryGroup hJ₀ h₀ h₂
        (stabilizedAxisRotation hJ₀ h₀ h₂ g) =
      unitaryTorusHom (Fin 2) (Pi.mulSingle 1 (axisRotationAngle g)) := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [OrthonormalBasis.coe_centralizerToUnitaryGroup_apply_eq_inner,
    coe_stabilizedAxisRotation_apply, unitaryConsHom_axisRotation_apply_eq]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ext_iff, Pi.mulSingle_apply]

/-- **The stabilized `Spinᶜ` lift of a plane field is the canonical `Spinᶜ` lift of `U(2)`.** For a
rotation `g` of `ℝ³` about the first axis, stabilizing its lift `axisSpinCLift g ∈ Spinᶜ(3)` by a
first coordinate gives the lift `unitarySpinCLift (1 ⊕ g) ∈ Spinᶜ(4)` of the unitary
transformation `1 ⊕ g` of `(ℝ⁴, J₀)`, where `J₀ e₀ = e₁` and `J₀ e₂ = e₃`. -/
theorem realCliffordSpinCFirstInclusion_axisSpinCLift (g : axisRotationGroup) :
    realCliffordSpinCFirstInclusion 3 (axisSpinCLift g) =
      unitarySpinCLift hJ₀ (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂
        (stabilizedAxisRotation hJ₀ h₀ h₂ g) := by
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  -- The unitary side: `1 ⊕ g` is `diag (1, z)`, whose lift is the plane lift of `(e₂, e₃)` for the
  -- form `v ↦ -‖v‖²`, read in the coordinate group through the frame comparison.
  have hunit : unitarySpinCLift hJ₀ e h₀ h₂ (stabilizedAxisRotation hJ₀ h₀ h₂ g) =
      (e.realSpinCGroupEquiv negNormSqForm_apply (nondegenerate_realCliffordForm 4 0).ne_zero
        negNormSqForm_ne_zero).symm
        (spinCCircle negNormSqForm negNormSqForm_ne_zero (e 2) (e 3)
          (e.isOrtho_apply negNormSqForm_apply (by decide))
          (e.map_apply_mul_map_apply negNormSqForm_apply 2 3) (axisRotationAngle g)) := by
    rw [unitarySpinCLift_eq_comp hJ₀ e h₀ h₂ negNormSqForm_apply negNormSqForm_ne_zero,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      OrthonormalBasis.centralizerSpinCLift_eq_comp, MonoidHom.comp_apply,
      centralizerToUnitaryGroup_stabilizedAxisRotation,
      OrthonormalBasis.spinCUnitary_unitaryTorusHom_mulSingle_one]
  -- The stabilized side: the plane lift of `(e₂, e₁)` in `ℝ³` stabilizes to that of `(e₃, e₂)` in
  -- `ℝ⁴`, which the frame comparison carries to the plane lift of the reversed pair `(e₂, e₃)`.
  rw [hunit, MulEquiv.eq_symm_apply, axisSpinCLift_eq_comp, MonoidHom.comp_apply,
    realCliffordSpinCFirstInclusion_spinCCircle 3 (by decide),
    OrthonormalBasis.coe_realSpinCGroupEquiv, OrthonormalBasis.realSpinCGroupHom_spinCCircle]
  · simp [e]
  case huw' => simpa [e] using e.isOrtho_apply negNormSqForm_apply (i := 2) (j := 3) (by decide)
  case h' => simp

/-- **The stabilized `Spinᶜ` lift of a plane field is the canonical `Spinᶜ` lift of `U(2)`**, as
homomorphisms from the rotations of `ℝ³` about the first axis to `Spinᶜ(4)`. -/
theorem realCliffordSpinCFirstInclusion_comp_axisSpinCLift :
    (realCliffordSpinCFirstInclusion 3).comp axisSpinCLift =
      (unitarySpinCLift hJ₀ (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂).comp
        (stabilizedAxisRotation hJ₀ h₀ h₂) :=
  MonoidHom.ext (realCliffordSpinCFirstInclusion_axisSpinCLift hJ₀ h₀ h₂)

end Comparison

end TauCeti
