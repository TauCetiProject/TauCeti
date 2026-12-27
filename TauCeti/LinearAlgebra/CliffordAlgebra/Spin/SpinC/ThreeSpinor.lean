/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Three
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import Mathlib.Analysis.Quaternion
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The spinors of `Spinᶜ(3)`

The group `Spin(3)` is the group of unit quaternions
(`CliffordAlgebra.realSpinThreeEquivQuaternionUnitary`), and `Spinᶜ(3) = Spin(3) ×_{±1} U(1)` acts
on the quaternions by `[x, z] • ψ = q(x) ψ (Re z + Im z j)`, where `q(x)` is the unit quaternion of
`x`. This is the **spin representation** of `Spinᶜ(3)`, a complex plane on which `i ∈ ℂ` acts by
right multiplication by `j`. The space `TauCeti.ThreeSpinor` is the quaternions with this action.

A spinor `ψ` determines a vector `TauCeti.ThreeSpinor.toVector ψ` of `ℝ³`, the one whose pure
quaternion is `ψ j ψ*`. The map is quadratic, satisfies `‖toVector ψ‖ = ‖ψ‖²`, sends the spinor `1`
to the basis vector `e₀`, and is equivariant along the rotation homomorphism `Spinᶜ(3) → SO(3)`.
The stabilizer of the spinor `1` is the image of the lift `TauCeti.axisSpinCLift` of the rotations
about `e₀`, and an element of `Spinᶜ(3)` fixing the spinor `1` is determined by its rotation.

## Main definitions

* `TauCeti.ThreeSpinor`: the spinors of `Spinᶜ(3)`, a real inner product space of dimension four
  with an action of `Spinᶜ(3)`.
* `TauCeti.ThreeSpinor.spinRep`: the action as a representation.
* `TauCeti.ThreeSpinor.toVector`: the vector of a spinor.

## Main results

* `TauCeti.coe_realSpinThreeEquivQuaternionUnitary_axisSpinCircle`: the unit quaternions of the
  circle of `Spin(3)` over the rotations about the first axis.
* `TauCeti.ThreeSpinor.toQuaternion_mk_smul`: the action in terms of quaternions.
* `TauCeti.ThreeSpinor.norm_spinC_smul`: the action is isometric.
* `TauCeti.ThreeSpinor.norm_toVector`, `TauCeti.ThreeSpinor.toVector_spinC_smul`: the length of the
  vector of a spinor, and its equivariance.
* `TauCeti.ThreeSpinor.axisSpinCLift_smul_one`,
  `TauCeti.ThreeSpinor.eq_axisSpinCLift_of_smul_one`,
  `TauCeti.ThreeSpinor.smul_one_eq_one_iff`: the elements fixing the spinor `1`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter I
  and Appendix D.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones Mathematicae
  130 (1997), 209–255.
-/

public section

noncomputable section

open CliffordAlgebra Module
open scoped Quaternion

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The proof that the standard form on `ℝ³` is nonzero, on which `Spinᶜ(3)` depends. -/
local notation "hQ₃" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 3 0)

/-- The unit quaternion of the element `c(z) = Re z + Im z e₂ e₁` of `Spin(3)`
(`TauCeti.axisSpinCircle`) is `Re z - Im z j`. -/
theorem coe_realSpinThreeEquivQuaternionUnitary_axisSpinCircle (z : Circle) :
    (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) =
      ⟨(z : ℂ).re, 0, -(z : ℂ).im, 0⟩ := by
  have h : evenUnitaryGroupEvenPart (realCliffordForm 3 0)
      (spinGroupToEvenUnitary (realCliffordForm 3 0) (axisSpinCircle z)) =
      algebraMap ℝ _ (z : ℂ).re +
        (z : ℂ).im • (even.ι (realCliffordForm 3 0)).bilin (Pi.single 2 1) (Pi.single 1 1) := by
    apply Subtype.ext
    rw [evenUnitaryGroupEvenPart_spinGroupToEvenUnitary_apply, coe_spinGroupToEven_apply,
      coe_axisSpinCircle, Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_algebraMap,
      coe_even_ι_bilin]
  rw [coe_realSpinThreeEquivQuaternionUnitary_apply, h, map_add, map_smul, AlgEquiv.commutes,
    realCliffordThreeZeroEvenEquivQuaternion_ι]
  ext <;> simp

/-- The unit quaternion `Re z - Im z j` of `TauCeti.axisSpinCircle z`. -/
private def circleQuaternion : Circle →* unitary ℍ[ℝ] :=
  realSpinThreeEquivQuaternionUnitary.toMonoidHom.comp axisSpinCircle

/-- `circleQuaternion z` is the unit quaternion of `axisSpinCircle z`. -/
private theorem circleQuaternion_apply (z : Circle) :
    circleQuaternion z = realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) :=
  rfl

/-- The coordinates of `circleQuaternion z`. -/
private theorem coe_circleQuaternion (z : Circle) :
    (circleQuaternion z : ℍ[ℝ]) = ⟨(z : ℂ).re, 0, -(z : ℂ).im, 0⟩ := by
  rw [circleQuaternion_apply, coe_realSpinThreeEquivQuaternionUnitary_axisSpinCircle]

/-- Conjugation by `Re z - Im z j` fixes `j`. -/
private theorem circleQuaternion_mul_j_mul_star (z : Circle) :
    (circleQuaternion z : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (circleQuaternion z : ℍ[ℝ]) =
      ⟨0, 0, 1, 0⟩ := by
  have h : (circleQuaternion z : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * circleQuaternion z := by
    rw [coe_circleQuaternion]
    ext <;> simp
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem (circleQuaternion z).property, mul_one]

/-- The **spinors of `Spinᶜ(3)`**: the quaternions, on which `[x, z]` acts by
`ψ ↦ q(x) ψ (Re z + Im z j)` for the unit quaternion `q(x)` of `x ∈ Spin(3)`
(`TauCeti.ThreeSpinor.toQuaternion_mk_smul`). -/
def ThreeSpinor : Type := ℍ[ℝ]

namespace ThreeSpinor

instance : NormedAddCommGroup ThreeSpinor := inferInstanceAs (NormedAddCommGroup ℍ[ℝ])

instance : InnerProductSpace ℝ ThreeSpinor := inferInstanceAs (InnerProductSpace ℝ ℍ[ℝ])

instance : FiniteDimensional ℝ ThreeSpinor := inferInstanceAs (FiniteDimensional ℝ ℍ[ℝ])

/-- The quaternion of a spinor, as a linear isometry. -/
def toQuaternion : ThreeSpinor ≃ₗᵢ[ℝ] ℍ[ℝ] := LinearIsometryEquiv.refl ℝ ℍ[ℝ]

/-- The space of spinors of `Spinᶜ(3)` has real dimension four. -/
@[simp]
theorem finrank_eq_four : finrank ℝ ThreeSpinor = 4 :=
  toQuaternion.toLinearEquiv.finrank_eq.trans Quaternion.finrank_eq_four

/-- The action of `Spin(3) × U(1)` on spinors, `ψ ↦ q ψ (Re z + Im z j)`. -/
private def pairHom : spinGroup (realCliffordForm 3 0) × Circle →* Module.End ℝ ThreeSpinor where
  toFun p := toQuaternion.symm.toLinearEquiv.conj
    (LinearMap.mulLeft ℝ (realSpinThreeEquivQuaternionUnitary p.1 : ℍ[ℝ]) ∘ₗ
      LinearMap.mulRight ℝ (star (circleQuaternion p.2 : ℍ[ℝ])))
  map_one' := by ext1 ψ; simp
  map_mul' p q := by
    ext1 ψ
    simp [mul_assoc]

/-- The action of `Spin(3) × U(1)` in terms of quaternions. -/
private theorem toQuaternion_pairHom (p : spinGroup (realCliffordForm 3 0) × Circle)
    (ψ : ThreeSpinor) :
    toQuaternion (pairHom p ψ) = (realSpinThreeEquivQuaternionUnitary p.1 : ℍ[ℝ]) *
      toQuaternion ψ * star (circleQuaternion p.2 : ℍ[ℝ]) := by
  simp [pairHom, mul_assoc]

/-- The pair `(-1, -1)` acts trivially. -/
private theorem pairHom_negOne :
    pairHom (spinGroup.negOne (realCliffordForm 3 0) hQ₃, -1) = 1 := by
  ext1 ψ
  apply toQuaternion.injective
  rw [toQuaternion_pairHom, circleQuaternion_apply, axisSpinCircle_neg_one,
    coe_realSpinThreeEquivQuaternionUnitary_negOne]
  simp

/-- The spin representation of `Spinᶜ(3)` on its spinors. -/
def spinRep : realCliffordSpinCGroupZero 3 →* Module.End ℝ ThreeSpinor :=
  spinCGroup.lift (realCliffordForm 3 0) hQ₃ pairHom pairHom_negOne

/-- `Spinᶜ(3)` acts on its spinors by the spin representation. -/
instance : DistribMulAction (realCliffordSpinCGroupZero 3) ThreeSpinor :=
  DistribMulAction.compHom ThreeSpinor spinRep

/-- The spin representation is the action of `Spinᶜ(3)` on its spinors. -/
@[simp]
theorem spinRep_apply (c : realCliffordSpinCGroupZero 3) (ψ : ThreeSpinor) :
    spinRep c ψ = c • ψ :=
  (rfl)

/-- **The action of `Spinᶜ(3)` on its spinors**: `[x, z]` acts by
`ψ ↦ q ψ (Re z + Im z j)`, where `q` is the unit quaternion of `x ∈ Spin(3)`. -/
@[simp]
theorem toQuaternion_mk_smul (x : spinGroup (realCliffordForm 3 0)) (z : Circle)
    (ψ : ThreeSpinor) :
    toQuaternion (spinCGroup.mk (realCliffordForm 3 0) hQ₃ (x, z) • ψ) =
      (realSpinThreeEquivQuaternionUnitary x : ℍ[ℝ]) * toQuaternion ψ *
        ⟨(z : ℂ).re, 0, (z : ℂ).im, 0⟩ := by
  rw [← spinRep_apply, spinRep, spinCGroup.lift_mk, toQuaternion_pairHom, coe_circleQuaternion]
  congr 1
  ext <;> simp

/-- `Re z + Im z j` is the unit quaternion `circleQuaternion z⁻¹`. -/
private theorem coe_circleQuaternion_inv (z : Circle) :
    (⟨(z : ℂ).re, 0, (z : ℂ).im, 0⟩ : ℍ[ℝ]) = (circleQuaternion z⁻¹ : ℍ[ℝ]) := by
  rw [coe_circleQuaternion]
  ext <;> simp

/-- The central circle acts on the spinors by right multiplication by `Re z + Im z j`. -/
@[simp]
theorem toQuaternion_ofCircle_smul (z : Circle) (ψ : ThreeSpinor) :
    toQuaternion (spinCGroup.ofCircle (realCliffordForm 3 0) hQ₃ z • ψ) =
      toQuaternion ψ * ⟨(z : ℂ).re, 0, (z : ℂ).im, 0⟩ := by
  rw [spinCGroup.ofCircle_apply, toQuaternion_mk_smul, map_one, Submonoid.coe_one, one_mul]

/-- `Spin(3)` acts on the spinors by left multiplication by its unit quaternions. -/
@[simp]
theorem toQuaternion_ofSpin_smul (x : spinGroup (realCliffordForm 3 0)) (ψ : ThreeSpinor) :
    toQuaternion (spinCGroup.ofSpin (realCliffordForm 3 0) hQ₃ x • ψ) =
      (realSpinThreeEquivQuaternionUnitary x : ℍ[ℝ]) * toQuaternion ψ := by
  have h : (⟨((1 : Circle) : ℂ).re, 0, ((1 : Circle) : ℂ).im, 0⟩ : ℍ[ℝ]) = 1 := by
    ext <;> simp
  rw [spinCGroup.ofSpin_apply, toQuaternion_mk_smul, h, mul_one]

/-- The spin representation is real linear. -/
instance : SMulCommClass (realCliffordSpinCGroupZero 3) ℝ ThreeSpinor where
  smul_comm c r ψ := by
    obtain ⟨⟨x, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ c
    apply toQuaternion.injective
    simp only [toQuaternion_mk_smul, map_smul, mul_smul_comm, smul_mul_assoc]

/-- `Spinᶜ(3)` acts on its spinors by isometries. -/
@[simp]
theorem norm_spinC_smul (c : realCliffordSpinCGroupZero 3) (ψ : ThreeSpinor) :
    ‖c • ψ‖ = ‖ψ‖ := by
  obtain ⟨⟨x, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ c
  rw [← toQuaternion.norm_map, toQuaternion_mk_smul, coe_circleQuaternion_inv, norm_mul, norm_mul,
    CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, one_mul, mul_one, toQuaternion.norm_map]

/-- The spinor of the quaternion `1`, whose vector is `e₀`. -/
instance : One ThreeSpinor := inferInstanceAs (One ℍ[ℝ])

/-- The quaternion of the spinor `1` is `1`. -/
@[simp]
theorem toQuaternion_one : toQuaternion 1 = 1 := (rfl)

/-- The spinor `1` is a unit spinor. -/
instance : NormOneClass ThreeSpinor where
  norm_one := by rw [← toQuaternion.norm_map, toQuaternion_one, norm_one]

/-- The quaternion `ψ j ψ*` of a spinor `ψ` is pure. -/
private theorem re_mul_j_mul_star (ψ : ThreeSpinor) :
    toQuaternion ψ * ⟨0, 0, 1, 0⟩ * star (toQuaternion ψ) ∈
      LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) := by
  rw [LinearMap.mem_ker]
  simp
  ring

/-- **The vector of a spinor** `ψ`: the vector of `ℝ³` whose pure quaternion is `ψ j ψ*`
(`TauCeti.ThreeSpinor.coe_realCliffordThreeZeroPureQuaternionEquiv_toVector`). -/
def toVector (ψ : ThreeSpinor) : ℝ³ :=
  WithLp.toLp 2 (realCliffordThreeZeroPureQuaternionEquiv.symm ⟨_, re_mul_j_mul_star ψ⟩)

/-- The pure quaternion of the vector of a spinor `ψ` is `ψ j ψ*`. -/
theorem coe_realCliffordThreeZeroPureQuaternionEquiv_toVector (ψ : ThreeSpinor) :
    (realCliffordThreeZeroPureQuaternionEquiv (WithLp.ofLp (toVector ψ)) : ℍ[ℝ]) =
      toQuaternion ψ * ⟨0, 0, 1, 0⟩ * star (toQuaternion ψ) := by
  rw [toVector, WithLp.ofLp_toLp, QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- The vector of a spinor depends continuously on the spinor. -/
@[fun_prop]
theorem continuous_toVector : Continuous toVector :=
  (PiLp.continuous_toLp 2 _).comp <|
    (LinearMap.continuous_of_finiteDimensional
      realCliffordThreeZeroPureQuaternionEquiv.symm.toLinearEquiv.toLinearMap).comp <|
    ((toQuaternion.continuous.mul continuous_const).mul toQuaternion.continuous.star).subtype_mk _

/-- The vector of the spinor `1` is `e₀`. -/
@[simp]
theorem toVector_one : toVector 1 = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [toVector]

/-- The vector of a spinor depends quadratically on the spinor. -/
@[simp]
theorem toVector_smul (r : ℝ) (ψ : ThreeSpinor) : toVector (r • ψ) = r ^ 2 • toVector ψ := by
  ext i; fin_cases i <;> simp [toVector] <;> ring

/-- The length of the vector of a spinor is the square of the length of the spinor. -/
@[simp]
theorem norm_toVector (ψ : ThreeSpinor) : ‖toVector ψ‖ = ‖ψ‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    ← toQuaternion.norm_map, sq ‖toQuaternion ψ‖, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Fin.sum_univ_three]
  simp [toVector]
  ring

/-- The vector of a spinor vanishes exactly when the spinor does. -/
@[simp]
theorem toVector_eq_zero_iff {ψ : ThreeSpinor} : toVector ψ = 0 ↔ ψ = 0 := by
  rw [← norm_eq_zero, norm_toVector, sq_eq_zero_iff, norm_eq_zero]

/-- **The vector of a spinor is equivariant**: the vector of `c • ψ` is the vector of `ψ` moved by
the rotation of `c`. -/
theorem toVector_spinC_smul (c : realCliffordSpinCGroupZero 3) (ψ : ThreeSpinor) :
    toVector (c • ψ) = WithLp.toLp 2 ((spinCGroup.toSpecialOrthogonal _ hQ₃ c :
      (Fin (3 + 0) → ℝ) ≃ₗ[ℝ] (Fin (3 + 0) → ℝ)) (WithLp.ofLp (toVector ψ))) := by
  obtain ⟨⟨x, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ c
  refine WithLp.ofLp_injective _ (EquivLike.injective realCliffordThreeZeroPureQuaternionEquiv
    (Subtype.ext ?_))
  rw [spinCGroup.toSpecialOrthogonal_mk, coe_spinToSpecialOrthogonal_apply, ← spinGroup_smul_apply,
    WithLp.ofLp_toLp, realSpinThreeEquivQuaternionUnitary_action,
    coe_realCliffordThreeZeroPureQuaternionEquiv_toVector,
    coe_realCliffordThreeZeroPureQuaternionEquiv_toVector, toQuaternion_mk_smul,
    coe_circleQuaternion_inv]
  have hj := circleQuaternion_mul_j_mul_star z⁻¹
  rw [star_mul, star_mul]
  conv_rhs => rw [← hj]
  simp only [mul_assoc]

/-- The lift of the rotations about the first axis fixes the spinor `1`. -/
@[simp]
theorem axisSpinCLift_smul_one (g : axisRotationGroup) :
    axisSpinCLift g • (1 : ThreeSpinor) = 1 := by
  obtain ⟨y, hy⟩ := Circle.exists_pow_nat_eq (axisRotationAngle g) two_ne_zero
  apply toQuaternion.injective
  rw [axisSpinCLift_eq_mk hy.symm, toQuaternion_mk_smul, coe_circleQuaternion_inv,
    toQuaternion_one, mul_one, ← circleQuaternion_apply, ← Submonoid.coe_mul, ← map_mul,
    mul_inv_cancel, map_one, Submonoid.coe_one]

/-- An element of `Spinᶜ(3)` which fixes the spinor `1` and has the rotation of the lift of `g` is
the lift of `g`. -/
theorem eq_axisSpinCLift_of_smul_one {c : realCliffordSpinCGroupZero 3}
    (hc : c • (1 : ThreeSpinor) = 1) {g : axisRotationGroup}
    (hg : spinCGroup.toSpecialOrthogonal _ hQ₃ c =
      spinCGroup.toSpecialOrthogonal _ hQ₃ (axisSpinCLift g)) : c = axisSpinCLift g := by
  obtain ⟨z, hz⟩ := (spinCGroup.mem_ker_toSpecialOrthogonal_iff _ hQ₃
    (nondegenerate_realCliffordForm 3 0) (c * (axisSpinCLift g)⁻¹)).1
      (by rw [MonoidHom.mem_ker, map_mul, map_inv, hg, mul_inv_cancel])
  have h₁ : toQuaternion (spinCGroup.ofCircle (realCliffordForm 3 0) hQ₃ z • 1) = 1 := by
    rw [← hz, mul_smul, inv_smul_eq_iff.2 (axisSpinCLift_smul_one g).symm, hc, toQuaternion_one]
  rw [toQuaternion_ofCircle_smul, toQuaternion_one, one_mul, QuaternionAlgebra.ext_iff] at h₁
  have hz₁ : z = 1 := Circle.ext (Complex.ext (by simpa using h₁.1) (by simpa using h₁.2.2.1))
  rwa [hz₁, map_one, mul_inv_eq_one] at hz

/-- **The stabilizer of the spinor `1`** in `Spinᶜ(3)` is the image of the lift
`TauCeti.axisSpinCLift` of the rotations about the first axis: `[x, z]` fixes `1` exactly when
`x = c(z)`, and the lift consists of the classes `[c(z), z]` (`TauCeti.axisSpinCLift_eq_mk`). -/
theorem smul_one_eq_one_iff {c : realCliffordSpinCGroupZero 3} :
    c • (1 : ThreeSpinor) = 1 ↔ c ∈ axisSpinCLift.range := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨⟨x, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ c
    obtain ⟨g, hg⟩ := axisRotationAngle_surjective (z ^ 2)
    refine ⟨g, ?_⟩
    rw [← toQuaternion.injective.eq_iff, toQuaternion_mk_smul, coe_circleQuaternion_inv,
      toQuaternion_one, mul_one, ← Submonoid.coe_mul, OneMemClass.coe_eq_one, map_inv,
      mul_inv_eq_one, circleQuaternion_apply, EmbeddingLike.apply_eq_iff_eq] at hc
    rw [axisSpinCLift_eq_mk hg, hc]
  · rintro ⟨g, rfl⟩
    exact axisSpinCLift_smul_one g

end ThreeSpinor

end TauCeti
