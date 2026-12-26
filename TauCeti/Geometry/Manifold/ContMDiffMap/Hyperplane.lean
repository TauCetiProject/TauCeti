/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Hadamard division by a linear coordinate

Let `L` be a continuous linear functional and `v` a direction with `L v = 1`.
Restriction to the hyperplane uses the projection `x ↦ x - L x • v`. The
Hadamard factor on the segment from the projection to the point gives a
smooth divided difference, including on the hyperplane itself.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap.Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : E →L[ℝ] ℝ) (v : E)

local notation "A" => C^∞⟮𝓘(ℝ, E), E; ℝ⟯

/-- A continuous linear functional as an element of the smooth coefficient ring. -/
def coordinate : A :=
  (L : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯)

@[simp] theorem coordinate_apply (x : E) : coordinate L x = L x :=
  (rfl)

/-- Subtract the selected coordinate in the given direction. -/
def retract : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), E⟯ :=
  (ContinuousLinearMap.id ℝ E - L.smulRight v : E →L[ℝ] E)

theorem retract_apply (x : E) : retract L v x = x - L x • v :=
  (rfl)

/-- Restrict a coefficient to the hyperplane and pull back by the projection. -/
def restrict : A →ₐ[ℝ] A :=
  ContMDiffMap.compRightAlgHom ℝ ℝ (retract L v)

theorem restrict_apply (f : A) (x : E) : restrict L v f x = f (x - L x • v) := by
  rw [restrict, ContMDiffMap.compRightAlgHom_apply]
  rfl

/-- The averaged directional derivative along a single coordinate segment. -/
def dividedDifference (f : A) : A := by
  refine ⟨fun x ↦ hadamardFactor f (retract L v x) x v, ?_⟩
  have h : ContDiff ℝ ∞ (fun x ↦ (retract L v x, x)) :=
    (retract L v).contMDiff.contDiff.prodMk contDiff_id
  exact (((f.contMDiff.contDiff.contDiff_hadamardFactor_uncurry f).comp h).clm_apply
    (show ContDiff ℝ ∞ (fun _ : E ↦ v) from contDiff_const)).contMDiff

theorem dividedDifference_apply (f : A) (x : E) :
    dividedDifference L v f x = hadamardFactor f (retract L v x) x v :=
  (rfl)

theorem dividedDifference_apply_of_zero (f : A) {x : E} (hx : L x = 0) :
    dividedDifference L v f x = fderiv ℝ f x v := by
  simp [dividedDifference_apply, retract_apply, hx]

/-- Hadamard division is an identity of smooth functions on the whole space. -/
theorem sub_restrict (f : A) :
    f - restrict L v f = coordinate L * dividedDifference L v f := by
  ext x
  rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    coordinate_apply, restrict_apply, ← retract_apply, dividedDifference_apply,
    ContDiff.sub_eq_hadamardFactor_apply f
    (f.contMDiff.contDiff.of_le (by simp)), retract_apply, sub_sub_cancel, map_smul, smul_eq_mul]

/-- A linear coordinate admitting a transverse vector with value one is a regular
element of the smooth function ring. -/
theorem isRegular_coordinate (hv : L v = 1) : IsRegular (coordinate L) := by
  rw [Commute.isRegular_iff (fun b ↦ mul_comm _ b)]
  intro f g h
  have hn : L ≠ 0 := by
    intro he
    simp [he] at hv
  have hd := ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
    (F := fun _ : Unit ↦ ℝ) (f := fun _ ↦ L) (fun _ ↦ hn)
  apply ContMDiffMap.ext
  refine congrFun (Continuous.ext_on hd f.contMDiff.continuous g.contMDiff.continuous ?_)
  intro x hx
  have hm := congrArg (fun w : A ↦ w x) h
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, coordinate_apply] at hm
  exact mul_left_cancel₀ (hx ()) hm

end ContMDiffMap.Hyperplane
