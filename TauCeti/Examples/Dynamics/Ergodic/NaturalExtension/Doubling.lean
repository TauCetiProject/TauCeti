/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Dynamics.Ergodic.NaturalExtension.Space

/-!
# Worked example: histories of the doubling map

For the doubling map `x ↦ 2 • x` of `UnitAddCircle`, the histories `(0, 0, 0, …)` and
`(0, 1/2, 1/4, …)` are distinct and both project to `0`, so the present projection
`TauCeti.naturalExtensionProjection` is not injective, while the forward shift of histories is
invertible (`TauCeti.naturalExtensionEquiv`). On all sequences `ℕ → UnitAddCircle`, without the
compatibility condition, prepending `2 • x 0` is injective but not surjective.
-/

public section

open TauCeti

namespace TauCeti.NaturalExtensionDoublingExamples

/-- The doubling map of the circle. -/
def doubling (x : UnitAddCircle) : UnitAddCircle :=
  2 • x

/-- The point `1/2` of the circle is not `0`. -/
theorem coe_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  have h2 : 2 * n = 1 := by
    rw [zsmul_one] at hn
    exact_mod_cast show (2 * n : ℝ) = 1 by rw [hn]; norm_num
  omega

/-- The constant history `(0, 0, 0, …)`. -/
def zeroHistory : NaturalExtensionSpace doubling :=
  ⟨fun _ ↦ 0, mem_naturalExtensionHistories.2 fun _ ↦ by simp [doubling]⟩

/-- The history `(0, 1/2, 1/4, …)`: its coordinate `k` is `1 / 2 ^ k`. -/
noncomputable def halvingHistory : NaturalExtensionSpace doubling :=
  ⟨fun k ↦ ((1 / 2 ^ k : ℝ) : UnitAddCircle), mem_naturalExtensionHistories.2 fun k ↦ by
    rw [doubling, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    congr 1
    rw [pow_succ]
    push_cast
    field_simp⟩

/-- **Check.** The two histories are distinct and both project to `0`, so the present projection
of the natural extension of the doubling map is not injective. -/
example : zeroHistory ≠ halvingHistory ∧
    naturalExtensionProjection zeroHistory = naturalExtensionProjection halvingHistory ∧
    ¬ Function.Injective (naturalExtensionProjection (T := doubling)) := by
  have hne : zeroHistory ≠ halvingHistory := fun h ↦ by
    have := congrArg (naturalExtensionCoordinate 1) h
    simp only [zeroHistory, halvingHistory, naturalExtensionCoordinate_mk, pow_one] at this
    exact coe_half_ne_zero this.symm
  have hproj :
      naturalExtensionProjection zeroHistory = naturalExtensionProjection halvingHistory := by
    simp [zeroHistory, halvingHistory, AddCircle.coe_period]
  exact ⟨hne, hproj, fun h ↦ hne (h hproj)⟩

/-- Prepending `2 • x 0` to an arbitrary sequence. -/
def prepend (x : ℕ → UnitAddCircle) : ℕ → UnitAddCircle
  | 0 => doubling (x 0)
  | n + 1 => x n

/-- **Check.** On all sequences, without the compatibility condition, prepending `2 • x 0` is
injective but not surjective: the constant sequence `1/2` is not of that form. -/
example : Function.Injective prepend ∧ ¬ Function.Surjective prepend := by
  refine ⟨fun x y h ↦ funext fun n ↦ congrFun h (n + 1), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := h fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)
  have h1 : x 0 = ((1 / 2 : ℝ) : UnitAddCircle) := congrFun hx 1
  have h0 : doubling (x 0) = ((1 / 2 : ℝ) : UnitAddCircle) := congrFun hx 0
  rw [h1, doubling, ← AddCircle.coe_nsmul, nsmul_eq_mul] at h0
  norm_num at h0
  exact coe_half_ne_zero (h0.symm.trans (AddCircle.coe_period (1 : ℝ)))

end TauCeti.NaturalExtensionDoublingExamples
