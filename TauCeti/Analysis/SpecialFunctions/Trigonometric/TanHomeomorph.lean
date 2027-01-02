/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Topology.UnitInterval.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Order.Hom.Set

/-!
# The homeomorphism `(0, 1) ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`

Composing the affine order isomorphism `t ↦ π(t - 1/2)` from `(0, 1)` onto `(-π/2, π/2)` with
Mathlib's `Real.tanOrderIso` yields an orientation-preserving homeomorphism `(0, 1) ≃ₜ ℝ`.
Through it, functions on `(0, 1)` vanishing at both ends, `C₀((0, 1), A)`, correspond to
`C₀(ℝ, A)`, the usual picture of the suspension of a C⋆-algebra `A`. Applied to both coordinates,
it gives a homeomorphism from the open unit square to the complex plane.

## Main declarations

* `TauCeti.iooZeroOneOrderIsoPiHalf`: orientation-preserving order isomorphism
  `Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)` given by `t ↦ π(t - 1/2)`.
* `TauCeti.coe_iooZeroOneOrderIsoPiHalf`, `TauCeti.coe_iooZeroOneOrderIsoPiHalf_symm`: its
  formula `π(t - 1/2)` and the formula `y / π + 1/2` of its inverse.
* `TauCeti.iooZeroOneHomeomorphReal`: orientation-preserving homeomorphism
  `Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ` given by `t ↦ tan(π(t - 1/2))`.
* `TauCeti.iooZeroOneHomeomorphReal_apply`, `TauCeti.coe_iooZeroOneHomeomorphReal_symm`: its
  formula `tan(π(t - 1/2))` and the formula `arctan y / π + 1/2` of its inverse.
* `TauCeti.iooZeroOneHomeomorphReal_iooSymmHomeomorph`: it carries `t ↦ 1 - t` to `x ↦ -x`.
* `Real.tan_pi_mul_sub_half`: the formula `tan(π(x - 1/2)) = -cos(πx) / sin(πx)`.
* `TauCeti.iooProdHomeomorphComplex`: the homeomorphism `(0, 1) × (0, 1) ≃ₜ ℂ` given by
  `(s, t) ↦ tan(π(s - 1/2)) + i tan(π(t - 1/2))`.
-/

public section

open Set

namespace TauCeti

/-- Orientation-preserving order isomorphism `(0, 1) ≃o (-π/2, π/2)` given by `t ↦ π(t - 1/2)`. -/
noncomputable def iooZeroOneOrderIsoPiHalf :
    Ioo (0 : ℝ) 1 ≃o Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  (StrictMonoOn.orderIso (affineHomeomorph Real.pi (-(Real.pi / 2)) Real.pi_ne_zero)
    -- The ascription gives the proof the type `StrictMonoOn`, not its unfolded form, so that
    -- `StrictMonoOn.orderIso_apply_coe` fires under `simp` in `coe_iooZeroOneOrderIsoPiHalf`.
    (Ioo (0 : ℝ) 1) (show StrictMonoOn (affineHomeomorph Real.pi (-(Real.pi / 2)) _) _ from
      fun _ _ _ _ h => by simp [Real.pi_pos, h])).trans <|
    Set.orderIsoOfEq _ _ <| by
      rw [affineHomeomorph_image_Ioo (h := Real.pi_pos)]
      congr 1 <;> ring

/-- The real value of `iooZeroOneOrderIsoPiHalf t` is `π(t - 1/2)`. -/
@[simp] theorem coe_iooZeroOneOrderIsoPiHalf (x : Ioo (0 : ℝ) 1) :
    (iooZeroOneOrderIsoPiHalf x : ℝ) = Real.pi * ((x : ℝ) - 2⁻¹) := by
  simp [iooZeroOneOrderIsoPiHalf]
  ring

/-- The real value of `iooZeroOneOrderIsoPiHalf.symm y` is `y / π + 1/2`. -/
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

/-- The value of `iooZeroOneHomeomorphReal t` is `tan(π(t - 1/2))`. -/
@[simp] theorem iooZeroOneHomeomorphReal_apply (x : Ioo (0 : ℝ) 1) :
    iooZeroOneHomeomorphReal x = Real.tan (Real.pi * ((x : ℝ) - 2⁻¹)) := by
  simp [iooZeroOneHomeomorphReal]

/-- In the coordinate `tan(π(t - 1/2))`, the reversal `t ↦ 1 - t` is `x ↦ -x`. -/
theorem iooZeroOneHomeomorphReal_iooSymmHomeomorph (t : Ioo (0 : ℝ) 1) :
    iooZeroOneHomeomorphReal (iooSymmHomeomorph t) = -iooZeroOneHomeomorphReal t := by
  rw [iooZeroOneHomeomorphReal_apply, iooZeroOneHomeomorphReal_apply, coe_iooSymmHomeomorph,
    ← Real.tan_neg]
  ring_nf

/-- The coordinate `tan(π(x - 1/2))` is `-cos(πx) / sin(πx)`. -/
theorem _root_.Real.tan_pi_mul_sub_half (x : ℝ) :
    Real.tan (Real.pi * (x - 2⁻¹)) = -Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  rw [show Real.pi * (x - 2⁻¹) = Real.pi * x - Real.pi / 2 by ring, Real.tan_eq_sin_div_cos,
    Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

/-- The real value of `iooZeroOneHomeomorphReal.symm y` is `arctan y / π + 1/2`. -/
@[simp] theorem coe_iooZeroOneHomeomorphReal_symm (y : ℝ) :
    (iooZeroOneHomeomorphReal.symm y : ℝ) = Real.arctan y / Real.pi + 2⁻¹ := by
  simp [iooZeroOneHomeomorphReal]

/-- The homeomorphism `(s, t) ↦ tan(π(s - 1/2)) + i tan(π(t - 1/2))` from the open unit square to
the complex plane. -/
noncomputable def iooProdHomeomorphComplex : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1 ≃ₜ ℂ :=
  (iooZeroOneHomeomorphReal.prodCongr iooZeroOneHomeomorphReal).trans
    Complex.equivRealProdCLM.symm.toHomeomorph

/-- The first coordinate of the open unit square gives the real part, the second the imaginary
part. -/
@[simp]
theorem iooProdHomeomorphComplex_apply (p : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :
    iooProdHomeomorphComplex p =
      ⟨iooZeroOneHomeomorphReal p.1, iooZeroOneHomeomorphReal p.2⟩ := by
  apply Complex.ext <;> simp [iooProdHomeomorphComplex]

/-- The inverse of the homeomorphism from the open unit square to the plane acts on real and
imaginary parts separately. -/
@[simp]
theorem iooProdHomeomorphComplex_symm_apply (z : ℂ) :
    iooProdHomeomorphComplex.symm z =
      (iooZeroOneHomeomorphReal.symm z.re, iooZeroOneHomeomorphReal.symm z.im) := by
  simp [Homeomorph.symm_apply_eq]

end TauCeti
