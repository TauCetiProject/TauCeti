/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The homeomorphism `(0, 1) ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`

Composing the affine order isomorphism `t ↦ π(t - 1/2)` from `(0, 1)` onto `(-π/2, π/2)` with
Mathlib's `Real.tanOrderIso` yields an orientation-preserving homeomorphism `(0, 1) ≃ₜ ℝ`.
Through it, functions on `(0, 1)` vanishing at both ends, `C₀((0, 1), A)`, correspond to
`C₀(ℝ, A)`, the usual picture of the suspension of a C⋆-algebra `A`.

## Main definitions

* `TauCeti.iooZeroOneOrderIsoPiHalf`: orientation-preserving order isomorphism
  `Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)` given by `t ↦ π(t - 1/2)`.
* `TauCeti.iooZeroOneHomeomorphReal`: orientation-preserving homeomorphism
  `Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`.
-/

public section

open Set

namespace TauCeti

/-- Orientation-preserving order isomorphism `(0, 1) ≃o (-π/2, π/2)` given by `t ↦ π(t - 1/2)`. -/
noncomputable def iooZeroOneOrderIsoPiHalf :
    Ioo (0 : ℝ) 1 ≃o Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  (StrictMonoOn.orderIso (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero)
    (Ioo (0 : ℝ) 1) (fun _ _ _ _ h => by simp [Real.pi_pos, h])).trans <|
    Set.orderIsoOfEq _ _ <| by
      rw [affineHomeomorph_image_Ioo (h := Real.pi_pos)]
      congr 1 <;> ring

@[simp] theorem coe_iooZeroOneOrderIsoPiHalf (x : Ioo (0 : ℝ) 1) :
    (iooZeroOneOrderIsoPiHalf x : ℝ) = Real.pi * ((x : ℝ) - 2⁻¹) := by
  rw [iooZeroOneOrderIsoPiHalf, OrderIso.trans_apply, Set.orderIsoOfEq_apply]
  -- `StrictMonoOn.orderIso` has no evaluation lemma; its underlying value is `f x` by definition.
  change affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero (x : ℝ) = _
  rw [affineHomeomorph_apply]
  ring

@[simp] theorem coe_iooZeroOneOrderIsoPiHalf_symm (y : Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (iooZeroOneOrderIsoPiHalf.symm y : ℝ) = (y : ℝ) / Real.pi + 2⁻¹ := by
  have hy := coe_iooZeroOneOrderIsoPiHalf (iooZeroOneOrderIsoPiHalf.symm y)
  simp only [OrderIso.apply_symm_apply] at hy
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  linarith

/-- Orientation-preserving homeomorphism `(0, 1) ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`. -/
noncomputable def iooZeroOneHomeomorphReal : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  (iooZeroOneOrderIsoPiHalf.trans Real.tanOrderIso).toHomeomorph

@[simp] theorem iooZeroOneHomeomorphReal_apply (x : Ioo (0 : ℝ) 1) :
    iooZeroOneHomeomorphReal x = Real.tan (Real.pi * ((x : ℝ) - 2⁻¹)) := by
  rw [iooZeroOneHomeomorphReal, OrderIso.coe_toHomeomorph, OrderIso.trans_apply,
    Real.tanOrderIso_apply, coe_iooZeroOneOrderIsoPiHalf]

@[simp] theorem coe_iooZeroOneHomeomorphReal_symm (y : ℝ) :
    (iooZeroOneHomeomorphReal.symm y : ℝ) = Real.arctan y / Real.pi + 2⁻¹ := by
  rw [iooZeroOneHomeomorphReal, OrderIso.coe_toHomeomorph_symm, OrderIso.symm_trans_apply,
    coe_iooZeroOneOrderIsoPiHalf_symm, Real.coe_tanOrderIso_symm]

end TauCeti
