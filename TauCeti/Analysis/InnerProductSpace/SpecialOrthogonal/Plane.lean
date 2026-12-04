/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

/-!
# The special orthogonal group of a plane

Let `V` be a two-dimensional real inner product space, with special orthogonal group
`SO(V) = TauCeti.specialOrthogonalGroup V`. For an orientation of `V`, every special orthogonal
transformation is a rotation `R_θ` (`Orientation.exists_rotation_of_mem_specialOrthogonalGroup`),
so the rotations parametrize `SO(V)` (`Orientation.range_rotation_eq_specialOrthogonalGroup`).
Hence `SO(V)` is connected (`TauCeti.isConnected_specialOrthogonalGroup_of_finrank_eq_two`), as
the continuous image of `ℝ` under `t ↦ R_t`, and commutative
(`TauCeti.isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two`), since rotations compose by
adding their angles.
-/

public section

noncomputable section

open Module Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

namespace Orientation

variable [Fact (finrank ℝ V = 2)] (o : Orientation ℝ V (Fin 2))

/-- Every special orthogonal transformation of an oriented plane is a rotation. -/
theorem exists_rotation_of_mem_specialOrthogonalGroup {g : unitary (V →L[ℝ] V)}
    (hg : g ∈ TauCeti.specialOrthogonalGroup V) :
    ∃ θ : Real.Angle, Unitary.linearIsometryEquiv.symm (o.rotation θ) = g := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff] at hg
  obtain ⟨θ, hθ⟩ := o.exists_linearIsometryEquiv_eq_of_det_pos
    (f := Unitary.linearIsometryEquiv g)
    (by simp [← LinearEquiv.coe_det, ← Unitary.det_coe_symm_linearIsometryEquiv, hg])
  exact ⟨θ, by rw [← hθ, MulEquiv.symm_apply_apply]⟩

/-- **The rotations of an oriented plane are its special orthogonal transformations.** -/
theorem range_rotation_eq_specialOrthogonalGroup :
    range (fun θ : Real.Angle ↦ Unitary.linearIsometryEquiv.symm (o.rotation θ)) =
      TauCeti.specialOrthogonalGroup V := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (Fact.out : finrank ℝ V = 2)
  ext g
  refine ⟨?_, o.exists_rotation_of_mem_specialOrthogonalGroup⟩
  rintro ⟨θ, rfl⟩
  rw [SetLike.mem_coe, TauCeti.mem_specialOrthogonalGroup_iff,
    Unitary.det_coe_symm_linearIsometryEquiv, o.linearEquiv_det_rotation, Units.val_one]

end Orientation

namespace TauCeti

variable (hV : finrank ℝ V = 2)
include hV

/-- In a plane, the special orthogonal group is connected: it is the continuous image of `ℝ`
under `t ↦ R_t`. -/
theorem isConnected_specialOrthogonalGroup_of_finrank_eq_two :
    IsConnected (specialOrthogonalGroup V : Set (unitary (V →L[ℝ] V))) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have : Fact (finrank ℝ V = 2) := ⟨hV⟩
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hV).orientation
  rw [← o.range_rotation_eq_specialOrthogonalGroup]
  have hsurj : Function.Surjective ((↑) : ℝ → Real.Angle) := QuotientAddGroup.mk_surjective
  rw [← hsurj.range_comp]
  refine isConnected_range (Continuous.subtype_mk ?_ _)
  -- The rotation by the angle `t` is `cos t • id + sin t • J`.
  have h : Continuous (fun t : ℝ ↦ ((Unitary.linearIsometryEquiv.symm (o.rotation t) :
      unitary (V →L[ℝ] V)) : V →L[ℝ] V)) := by
    have h' : (fun t : ℝ ↦ ((Unitary.linearIsometryEquiv.symm (o.rotation t) :
      unitary (V →L[ℝ] V)) : V →L[ℝ] V)) = fun t ↦
        Real.cos t • ContinuousLinearMap.id ℝ V +
          Real.sin t • ((o.rightAngleRotation.toContinuousLinearEquiv : V ≃L[ℝ] V) :
            V →L[ℝ] V) := by
      ext t x
      simp [o.rotation_apply]
    rw [h']
    fun_prop
  exact h

/-- In a plane, the special orthogonal group is commutative: rotations compose by adding their
angles. -/
theorem isMulCommutative_specialOrthogonalGroup_of_finrank_eq_two :
    IsMulCommutative (specialOrthogonalGroup V) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  have : Fact (finrank ℝ V = 2) := ⟨hV⟩
  let o : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hV).orientation
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨α, hα⟩ := o.exists_rotation_of_mem_specialOrthogonalGroup a.property
  obtain ⟨β, hβ⟩ := o.exists_rotation_of_mem_specialOrthogonalGroup b.property
  simp [← hα, ← hβ, ← map_mul, LinearIsometryEquiv.mul_def, o.rotation_trans, add_comm]

end TauCeti
