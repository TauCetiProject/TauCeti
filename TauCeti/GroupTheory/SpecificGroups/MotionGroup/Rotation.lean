/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.MotionGroup.Basic
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Rotations in the Euclidean motion group

The subgroup of pure rotations acts transitively on each sphere in dimension other than one.
-/

public section

namespace TauCeti.MotionGroup

variable {n : ℕ}

/-- The subgroup of rotations `(0, k)` of the motion group. -/
noncomputable def rotationSubgroup (n : ℕ) : Subgroup (MotionGroup n) :=
  (SemidirectProduct.inr : _ →* MotionGroup n).range

/-- The rotation subgroup is the range of the inclusion of the second factor. -/
theorem rotationSubgroup_def (n : ℕ) :
    rotationSubgroup n = (SemidirectProduct.inr : _ →* MotionGroup n).range := (rfl)

/-- A motion is a rotation exactly when its translation part vanishes. -/
@[simp]
theorem mem_rotationSubgroup_iff {g : MotionGroup n} :
    g ∈ rotationSubgroup n ↔ g.left.toAdd = 0 := by
  rw [rotationSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · exact fun h ↦ ⟨g.right, SemidirectProduct.ext
      (Multiplicative.toAdd.injective (by simpa using h.symm)) (by simp)⟩

/-- The pure rotations belong to the rotation subgroup. -/
theorem inr_mem_rotationSubgroup (k : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (SemidirectProduct.inr k : MotionGroup n) ∈ rotationSubgroup n := by
  simp

/-- For `n ≠ 1` two vectors of `ℝⁿ` of the same length are related by a rotation. -/
theorem exists_motionApply_eq (hn : n ≠ 1) {a b : EuclideanSpace ℝ (Fin n)} (h : ‖a‖ = ‖b‖) :
    ∃ k ∈ rotationSubgroup n, motionApply k a = b := by
  obtain ⟨r, hr, hab⟩ := exists_det_eq_one_apply_eq (by simpa using hn) h
  set A := Matrix.UnitaryGroup.toLinearIsometryEquiv.symm r
  have hA : Matrix.UnitaryGroup.toLinearIsometryEquiv A = r := MulEquiv.apply_symm_apply _ _
  have hdet : (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    rw [← Matrix.UnitaryGroup.det_toLinearIsometryEquiv, hA, ← hr, LinearEquiv.coe_det]
    -- Both sides are the determinant of `r` as a linear map.
    rfl
  refine ⟨SemidirectProduct.inr ⟨A, Matrix.mem_specialUnitaryGroup_iff.2 ⟨A.property, hdet⟩⟩,
    inr_mem_rotationSubgroup _, ?_⟩
  rw [motionApply_def, SemidirectProduct.left_inr, toAdd_one, zero_add,
    SemidirectProduct.right_inr, Matrix.toLpLin_apply, ← hab, ← hA,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

end TauCeti.MotionGroup
