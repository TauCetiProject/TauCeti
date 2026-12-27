/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Three
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation

import Mathlib.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The spinors of `Spinᶜ(3)` and the stabilizer of a spinor

The spin representation of `Spinᶜ(3)` is a complex plane. Under the isomorphism `φ` of `Spin(3)`
with the unit quaternions (`TauCeti.realSpinThreeEquivQuaternionUnitary`) it is the space `ℍ` of
quaternions, on which `Spin(3)` acts by left multiplication and the central circle by right
multiplication by a circle of unit quaternions. This file constructs it as a real representation,
the **three-dimensional spinors** `TauCeti.ThreeSpinor`, with

`[q, z] • a = φ(q) a φ(c(z))⁻¹`, where `c(z) = Re z + Im z e₂ e₁ ∈ Spin(3)`
(`TauCeti.axisSpinCircle`).

The stabilizer of the spinor `1` is the image of the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis
(`TauCeti.ThreeSpinor.smul_base_eq_base_iff`), since `[q, z]` fixes `1` exactly when `q = c(z)`,
and the lift consists of the classes `[c(z), z]`. The continuity of the action and its
transitivity on the unit spinors are in
`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.ThreeSpinor`.

## Main definitions

* `TauCeti.ThreeSpinor`: the four-dimensional real representation of `Spinᶜ(3)` on spinors.
* `TauCeti.ThreeSpinor.base`: the spinor `1`.

## Main results

* `TauCeti.ThreeSpinor.toQuaternion_mk_smul`: the formula `[q, z] • a = φ(q) a φ(c(z))⁻¹`.
* `TauCeti.ThreeSpinor.norm_smul_spinC`: `Spinᶜ(3)` acts isometrically.
* `TauCeti.ThreeSpinor.smul_base_eq_base_iff`: the stabilizer of the spinor `1`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §5 and Appendix D.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255.
-/

public section

noncomputable section

open CliffordAlgebra Module
open scoped Quaternion

namespace TauCeti

/-- The proof that the standard form on `ℝ³` is nonzero, on which `Spinᶜ(3)` depends. -/
local notation "hQ₃" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 3 0)

/-- **The spinors of `Spinᶜ(3)`**: the quaternions, with `[q, z]` acting by
`a ↦ φ(q) a φ(c(z))⁻¹`, where `φ` identifies `Spin(3)` with the unit quaternions and
`c(z) = Re z + Im z e₂ e₁`. -/
@[expose] def ThreeSpinor : Type := ℍ[ℝ]

namespace ThreeSpinor

instance instNormedAddCommGroup : NormedAddCommGroup ThreeSpinor :=
  inferInstanceAs (NormedAddCommGroup ℍ[ℝ])

instance instNormedSpace : NormedSpace ℝ ThreeSpinor :=
  inferInstanceAs (NormedSpace ℝ ℍ[ℝ])

instance instFiniteDimensional : FiniteDimensional ℝ ThreeSpinor :=
  inferInstanceAs (FiniteDimensional ℝ ℍ[ℝ])

/-- The spinors as quaternions. -/
def toQuaternion : ThreeSpinor ≃ₗᵢ[ℝ] ℍ[ℝ] := LinearIsometryEquiv.refl ℝ ℍ[ℝ]

/-- The spinors have real dimension four. -/
@[simp]
theorem finrank_eq_four : finrank ℝ ThreeSpinor = 4 :=
  toQuaternion.toLinearEquiv.finrank_eq.trans Quaternion.finrank_eq_four

/-- **The spin representation of `Spinᶜ(3)`** on quaternions by real linear maps,
`[q, z] ↦ (a ↦ φ(q) a φ(c(z))⁻¹)`. -/
def rep : realCliffordSpinCGroupZero 3 →* Module.End ℝ ℍ[ℝ] :=
  spinCGroup.lift _ hQ₃
    { toFun p := LinearMap.mulLeftRight ℝ
        ((realSpinThreeEquivQuaternionUnitary p.1 : ℍ[ℝ]),
          star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle p.2) : ℍ[ℝ]))
      map_one' := by ext1 a; simp
      map_mul' p p' := by
        refine LinearMap.ext fun a ↦ ?_
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Submonoid.coe_mul, star_mul,
          LinearMap.mulLeftRight_apply, mul_apply_eq_comp, mul_assoc] }
    (by
      refine LinearMap.ext fun a ↦ ?_
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeftRight_apply,
        axisSpinCircle_neg_one, coe_realSpinThreeEquivQuaternionUnitary_negOne, star_neg, star_one,
        neg_mul, one_mul, mul_neg, mul_one, neg_neg, one_apply_eq_self])

/-- The representation on the class `[q, z]`. -/
@[simp]
theorem rep_mk (q : spinGroup (realCliffordForm 3 0)) (z : Circle) (a : ℍ[ℝ]) :
    rep (spinCGroup.mk _ hQ₃ (q, z)) a =
      realSpinThreeEquivQuaternionUnitary q * a *
        star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) := by
  rw [rep, spinCGroup.lift_mk]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.mulLeftRight_apply]

/-- `Spinᶜ(3)` acts on the spinors by `[q, z] • a = φ(q) a φ(c(z))⁻¹`
(`TauCeti.ThreeSpinor.toQuaternion_mk_smul`). -/
instance instDistribMulAction :
    DistribMulAction (spinCGroup (realCliffordForm 3 0) hQ₃) ThreeSpinor :=
  DistribMulAction.compHom ℍ[ℝ] rep

/-- The action on spinors is the representation `TauCeti.ThreeSpinor.rep` on quaternions. -/
theorem toQuaternion_smul (g : spinCGroup (realCliffordForm 3 0) hQ₃) (a : ThreeSpinor) :
    toQuaternion (g • a) = rep g (toQuaternion a) :=
  (rfl)

/-- **The action of `Spinᶜ(3)` on spinors**: `[q, z] • a = φ(q) a φ(c(z))⁻¹`. -/
@[simp]
theorem toQuaternion_mk_smul (q : spinGroup (realCliffordForm 3 0)) (z : Circle)
    (a : ThreeSpinor) :
    toQuaternion (spinCGroup.mk _ hQ₃ (q, z) • a) =
      realSpinThreeEquivQuaternionUnitary q * toQuaternion a *
        star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) := by
  rw [toQuaternion_smul, rep_mk]

/-- `Spin(3)` acts on spinors by left multiplication by unit quaternions. -/
@[simp]
theorem toQuaternion_ofSpin_smul (q : spinGroup (realCliffordForm 3 0)) (a : ThreeSpinor) :
    toQuaternion (spinCGroup.ofSpin _ hQ₃ q • a) =
      realSpinThreeEquivQuaternionUnitary q * toQuaternion a := by
  rw [spinCGroup.ofSpin_apply, toQuaternion_mk_smul, map_one, map_one, OneMemClass.coe_one,
    star_one, mul_one]

/-- The central circle of `Spinᶜ(3)` acts on spinors by right multiplication by the inverse of
the unit quaternion of `c(z)`. -/
@[simp]
theorem toQuaternion_ofCircle_smul (z : Circle) (a : ThreeSpinor) :
    toQuaternion (spinCGroup.ofCircle _ hQ₃ z • a) =
      toQuaternion a * star (realSpinThreeEquivQuaternionUnitary (axisSpinCircle z) : ℍ[ℝ]) := by
  rw [spinCGroup.ofCircle_apply, toQuaternion_mk_smul, map_one, OneMemClass.coe_one, one_mul]

instance instSMulCommClass :
    SMulCommClass (spinCGroup (realCliffordForm 3 0) hQ₃) ℝ ThreeSpinor where
  smul_comm g c a := toQuaternion.injective <| by
    simp only [toQuaternion_smul, map_smul]

/-- The spinor `1`, whose stabilizer in `Spinᶜ(3)` is the lift of the rotations about the first
axis (`TauCeti.ThreeSpinor.smul_base_eq_base_iff`). -/
def base : ThreeSpinor := toQuaternion.symm 1

@[simp]
theorem toQuaternion_base : toQuaternion base = 1 :=
  toQuaternion.apply_symm_apply 1

@[simp]
theorem norm_base : ‖base‖ = 1 := by
  rw [← toQuaternion.norm_map, toQuaternion_base, norm_one]

/-- **`Spinᶜ(3)` acts isometrically on spinors.** -/
@[simp]
theorem norm_smul_spinC (g : spinCGroup (realCliffordForm 3 0) hQ₃) (a : ThreeSpinor) :
    ‖g • a‖ = ‖a‖ := by
  obtain ⟨⟨q, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ g
  rw [← toQuaternion.norm_map, toQuaternion_mk_smul, norm_mul, norm_mul, norm_star,
    CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary, one_mul, mul_one,
    toQuaternion.norm_map]

/-- **The stabilizer of the spinor `1`** in `Spinᶜ(3)` is the image of the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis. -/
theorem smul_base_eq_base_iff (g : spinCGroup (realCliffordForm 3 0) hQ₃) :
    g • base = base ↔ g ∈ axisSpinCLift.range := by
  have key (q : spinGroup (realCliffordForm 3 0)) (z : Circle) :
      spinCGroup.mk _ hQ₃ (q, z) • base = base ↔ q = axisSpinCircle z := by
    rw [← toQuaternion.injective.eq_iff, toQuaternion_mk_smul, toQuaternion_base, mul_one,
      ← Unitary.coe_star, ← Submonoid.coe_mul, OneMemClass.coe_eq_one, Unitary.star_eq_inv,
      mul_inv_eq_one, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h
    obtain ⟨⟨q, z⟩, rfl⟩ := spinCGroup.mk_surjective _ hQ₃ g
    obtain ⟨r, hr⟩ := axisRotationAngle_surjective (z ^ 2)
    exact ⟨r, by rw [axisSpinCLift_eq_mk hr, (key q z).1 h]⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨z, hz⟩ := (axisRotationAngle r).exists_pow_nat_eq two_ne_zero
    rw [axisSpinCLift_eq_mk hz.symm, key]

end ThreeSpinor

end TauCeti
