/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive real scalar units of a real algebra

The image of the positive real units under the algebra map is a subgroup of the units of any
real algebra. Its members are precisely the units represented by positive real scalars.

## Main definitions and results

* `Units.posRealSubgroup`: positive real scalar units of a real algebra.
* `Units.mem_posRealSubgroup_iff_exists_algebraMap_eq`: membership represented by a positive
  real scalar.
* `Matrix.GeneralLinearGroup.exists_mem_posRealSubgroup_abs_det_mul_eq_one`: a real invertible
  matrix can be scaled by a positive real number to determinant `±1`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition, Birkhäuser (1996), §VI.4,
  Example, pp.311–312, for positive real diagonal factors.
* Mathlib, `Units.posSubgroup` and `Units.map`.
-/

public noncomputable section

namespace Units

variable (A : Type*) [Semiring A] [Algebra ℝ A]

/-- The subgroup of units of a real algebra that are positive real scalars. -/
def posRealSubgroup : Subgroup Aˣ :=
  (Units.posSubgroup ℝ).map (Units.map (algebraMap ℝ A).toMonoidHom)

variable {A}

/-- A unit is a positive real scalar exactly when it is represented by a positive real number. -/
theorem mem_posRealSubgroup_iff_exists_algebraMap_eq {z : Aˣ} :
    z ∈ posRealSubgroup A ↔ ∃ r : ℝ, 0 < r ∧ algebraMap ℝ A r = (z : A) := by
  rw [posRealSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, (Units.mem_posSubgroup _).mp hu, rfl⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨Units.mk0 r (ne_of_gt hr), (Units.mem_posSubgroup _).mpr hr, Units.ext hz⟩

end Units

namespace Matrix.GeneralLinearGroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A real invertible matrix can be scaled by a positive real number to determinant `±1`. -/
theorem exists_mem_posRealSubgroup_abs_det_mul_eq_one (y : GL m ℝ) :
    ∃ z ∈ Units.posRealSubgroup (Matrix m m ℝ), |((z * y : GL m ℝ) : Matrix m m ℝ).det| = 1 := by
  cases isEmpty_or_nonempty m
  · exact ⟨1, one_mem _, by simp⟩
  have hd : 0 < |(y : Matrix m m ℝ).det| := abs_pos.2 (det y).ne_zero
  set r : ℝ := |(y : Matrix m m ℝ).det|⁻¹ ^ (Fintype.card m : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (inv_pos.2 hd) _
  have hpow : r ^ Fintype.card m = |(y : Matrix m m ℝ).det|⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.2 hd.le) Fintype.card_ne_zero
  refine ⟨Units.map (algebraMap ℝ (Matrix m m ℝ)).toMonoidHom (.mk0 r hr.ne'),
    Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.2 ⟨r, hr, rfl⟩, ?_⟩
  rw [Units.val_mul, det_mul, abs_mul]
  simp [Algebra.algebraMap_eq_smul_one, hpow, hd.ne']

end Matrix.GeneralLinearGroup
