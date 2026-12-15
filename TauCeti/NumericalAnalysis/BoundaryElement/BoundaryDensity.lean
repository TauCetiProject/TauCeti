/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Boundary densities extended by zero

A density on a boundary `Γ` is a continuous real function `φ` on the subtype `Γ` of the ambient
space `X`. Layer potentials integrate functions on the whole space against a measure carried by
`Γ`, so we extend `φ` by `0` off `Γ`. Nothing is assumed on the subset `Γ` except that it is
compact for the bound by the sup norm.

## Main definitions

* `TauCeti.extendBoundary φ`: a continuous function `φ` on a subset `Γ`, extended by `0`.

## Main results

* `TauCeti.continuousOn_extendBoundary`: the extension is continuous on `Γ`.
* `TauCeti.abs_extendBoundary_le`: for compact `Γ` it is bounded by the sup norm of `φ`.
-/

public section

noncomputable section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {Γ : Set X}

/-- A density `φ` on a boundary `Γ`, extended by `0` off `Γ`. -/
def extendBoundary (φ : C(Γ, ℝ)) : X → ℝ :=
  Function.extend Subtype.val φ 0

/-- The defining formula of `TauCeti.extendBoundary`. -/
theorem extendBoundary_def (φ : C(Γ, ℝ)) : extendBoundary φ = Function.extend Subtype.val φ 0 :=
  (rfl)

/-- On the boundary the extension is the density. -/
@[simp]
theorem extendBoundary_coe (φ : C(Γ, ℝ)) (x : Γ) : extendBoundary φ x = φ x :=
  Subtype.val_injective.extend_apply _ _ _

/-- Off the boundary the extension vanishes. -/
@[simp]
theorem extendBoundary_of_notMem (φ : C(Γ, ℝ)) {x : X} (hx : x ∉ Γ) : extendBoundary φ x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- The extension of a boundary density is continuous on the boundary. -/
theorem continuousOn_extendBoundary (φ : C(Γ, ℝ)) :
    ContinuousOn (extendBoundary φ) Γ := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert φ.continuous using 1
  funext x
  exact extendBoundary_coe φ x

/-- The extension of a density on a compact boundary is bounded by the sup norm. -/
theorem abs_extendBoundary_le [CompactSpace Γ] (φ : C(Γ, ℝ)) (x : X) :
    |extendBoundary φ x| ≤ ‖φ‖ := by
  by_cases hx : x ∈ Γ
  · lift x to Γ using hx
    rw [extendBoundary_coe, ← Real.norm_eq_abs]
    exact φ.norm_coe_le_norm x
  · rw [extendBoundary_of_notMem φ hx, abs_zero]
    exact norm_nonneg _

end TauCeti
