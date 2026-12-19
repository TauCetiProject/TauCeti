/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Continuous fields of rotations of the plane

A field `g : E → Circle` of unit complex numbers on a topological space `E` gives a field of
rotations `p ↦ rotation (g p)` of the plane. This file records that both the pointwise inverse
`p ↦ g(p)⁻¹` and the field of rotations, as real-linear maps of `ℂ`, depend continuously on `p`
wherever `g` does.

## Main results

* `Circle.continuousOn_coe_inv`: the pointwise inverse of a field of unit complex numbers is
  continuous on `s` when the field is.
* `ContinuousOn.rotation_toContinuousLinearEquiv`: the rotations `w ↦ g(p) w` depend continuously
  on `p ∈ s`, as elements of `ℂ →L[ℝ] ℂ`, when `g` is continuous on `s`.
-/

public section

variable {E : Type*} [TopologicalSpace E] {g : E → Circle} {s : Set E}

/-- The pointwise inverse of a field of unit complex numbers is continuous on `s` when the field
is. -/
theorem Circle.continuousOn_coe_inv (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) :
    ContinuousOn (fun p ↦ ((g⁻¹ p : Circle) : ℂ)) s := by
  simp only [Pi.inv_apply, Circle.coe_inv]
  exact hg.inv₀ fun p _ ↦ Circle.coe_ne_zero _

/-- The rotations `w ↦ g(p) w` depend continuously on `p ∈ s` as real-linear maps of `ℂ` when `g`
is continuous on `s`. -/
theorem ContinuousOn.rotation_toContinuousLinearEquiv (hg : ContinuousOn (fun p ↦ (g p : ℂ)) s) :
    ContinuousOn (fun p ↦ ((rotation (g p)).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)) s :=
  -- `rotation (g p) z` and `ContinuousLinearMap.mul ℝ ℂ (g p) z` both simplify to `g p * z`.
  ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hg).congr fun _ _ ↦
    ContinuousLinearMap.ext fun _ ↦ by simp
