/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Dynamics.Ergodic.NaturalExtension.Space
public import TauCeti.Topology.Covering.AddCircle
import TauCeti.Topology.Circle.AddCircle

/-!
# Worked example: histories of the doubling map

For the doubling map `x ↦ 2 • x` of `UnitAddCircle` (`TauCeti.addCircleDoubleCover`), the
histories `(0, 0, 0, …)` and `(0, 1/2, 1/4, …)` are distinct and both project to `0`, so the
present projection `TauCeti.naturalExtensionProjection` is not injective, while the forward shift
of histories is invertible (`TauCeti.naturalExtensionEquiv`). On all sequences
`ℕ → UnitAddCircle`, without the compatibility condition, prepending `2 • x 0` is injective but
not surjective.
-/

public section

open TauCeti

namespace TauCeti.NaturalExtensionDoublingExamples

/-- The constant history `(0, 0, 0, …)`. -/
noncomputable def zeroHistory : NaturalExtensionSpace addCircleDoubleCover :=
  ⟨fun _ ↦ ((0 : ℝ) : UnitAddCircle),
    mem_naturalExtensionHistories.2 fun _ ↦ addCircleDoubleCover_zero⟩

/-- The history `(0, 1/2, 1/4, …)`: its coordinate `k` is `1 / 2 ^ k`. -/
noncomputable def halvingHistory : NaturalExtensionSpace addCircleDoubleCover :=
  ⟨fun k ↦ ((1 / 2 ^ k : ℝ) : UnitAddCircle), mem_naturalExtensionHistories.2 fun k ↦ by
    rw [addCircleDoubleCover_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    rw [pow_succ]
    push_cast
    field_simp⟩

/-- **Check.** The two histories are distinct and both project to `0`, so the present projection
of the natural extension of the doubling map is not injective. -/
example : zeroHistory ≠ halvingHistory ∧
    naturalExtensionProjection zeroHistory = naturalExtensionProjection halvingHistory ∧
    ¬ Function.Injective (naturalExtensionProjection (T := addCircleDoubleCover)) := by
  have hne : zeroHistory ≠ halvingHistory := fun h ↦ by
    have := congrArg (naturalExtensionCoordinate 1) h
    simp only [zeroHistory, halvingHistory, naturalExtensionCoordinate_mk, pow_one] at this
    exact AddCircle.coe_half_period_ne_zero one_ne_zero (this.symm.trans (AddCircle.coe_zero _))
  have hproj :
      naturalExtensionProjection zeroHistory = naturalExtensionProjection halvingHistory := by
    simp [zeroHistory, halvingHistory, AddCircle.coe_period]
  exact ⟨hne, hproj, fun h ↦ hne (h hproj)⟩

/-- Prepending `2 • x 0` to an arbitrary sequence. -/
noncomputable def prepend (x : ℕ → UnitAddCircle) : ℕ → UnitAddCircle
  | 0 => addCircleDoubleCover (x 0)
  | n + 1 => x n

/-- **Check.** On all sequences, without the compatibility condition, prepending `2 • x 0` is
injective but not surjective: the constant sequence `1/2` is not of that form. -/
example : Function.Injective prepend ∧ ¬ Function.Surjective prepend := by
  refine ⟨fun x y h ↦ funext fun n ↦ congrFun h (n + 1), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have h1 : x 0 = ((1 / 2 : ℝ) : UnitAddCircle) := congrFun hx 1
  have h0 : addCircleDoubleCover (x 0) = ((1 / 2 : ℝ) : UnitAddCircle) := congrFun hx 0
  rw [h1, addCircleDoubleCover_half] at h0
  exact AddCircle.coe_half_period_ne_zero one_ne_zero (h0.symm.trans (AddCircle.coe_zero _))

end TauCeti.NaturalExtensionDoublingExamples
