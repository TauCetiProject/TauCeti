/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Linear operations in upper half-plane Hardy spaces

The Hardy norm is subadditive for exponents at least one and scales by the modulus of a
constant multiplier. In particular, the Hardy membership conditions are stable under the
corresponding linear operations.
-/

public section

open Complex MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {p : ℝ≥0∞} {F G : ℂ → ℂ}

/-- The Hardy norm is subadditive when the exponent is at least one. -/
theorem upperHalfPlaneHardyNorm_add_le (hp : 1 ≤ p) :
    upperHalfPlaneHardyNorm p (fun z ↦ F z + G z) ≤
      upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G := by
  apply upperHalfPlaneHardyNorm_le_iff.2
  intro y hy
  have h := eLpNorm_add_le (f := fun x : ℝ ↦ F (x + y * I))
    (g := fun x : ℝ ↦ G (x + y * I)) (μ := volume) hp
  exact h.trans (add_le_add (eLpNorm_le_upperHalfPlaneHardyNorm p hy)
    (eLpNorm_le_upperHalfPlaneHardyNorm p hy))

/-- Multiplication by a complex constant scales the Hardy norm by its extended norm. -/
@[simp]
theorem upperHalfPlaneHardyNorm_const_mul (c : ℂ) :
    upperHalfPlaneHardyNorm p (fun z ↦ c * F z) = ‖c‖ₑ * upperHalfPlaneHardyNorm p F := by
  simp only [upperHalfPlaneHardyNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  exact eLpNorm_const_smul c (fun x : ℝ ↦ F (x + y * I)) p volume

/-- The sum of two Hardy functions is a Hardy function for every exponent. -/
theorem MemUpperHalfPlaneHardy.add (hF : MemUpperHalfPlaneHardy p F)
    (hG : MemUpperHalfPlaneHardy p G) : MemUpperHalfPlaneHardy p (fun z ↦ F z + G z) := by
  refine MemUpperHalfPlaneHardy.of_eLpNorm_le (hF.differentiableOn.add hG.differentiableOn)
    (C := ENNReal.LpAddConst p * (upperHalfPlaneHardyNorm p F + upperHalfPlaneHardyNorm p G))
    (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.mpr ⟨hF.upperHalfPlaneHardyNorm_lt_top,
        hG.upperHalfPlaneHardyNorm_lt_top⟩)) ?_
  intro y hy
  have h := eLpNorm_add_le' (f := fun x : ℝ ↦ F (x + y * I))
    (g := fun x : ℝ ↦ G (x + y * I)) (μ := volume) p
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (eLpNorm_le_upperHalfPlaneHardyNorm p hy)
    (eLpNorm_le_upperHalfPlaneHardyNorm p hy)) zero_le)

/-- A complex constant multiple of a Hardy function is a Hardy function. -/
theorem MemUpperHalfPlaneHardy.const_mul (hF : MemUpperHalfPlaneHardy p F) (c : ℂ) :
    MemUpperHalfPlaneHardy p (fun z ↦ c * F z) := by
  refine (memUpperHalfPlaneHardy_iff _ _).2 ⟨hF.differentiableOn.const_mul c, ?_⟩
  rw [upperHalfPlaneHardyNorm_const_mul]
  exact ENNReal.mul_lt_top (eNorm_ne_top (x := c)).lt_top hF.upperHalfPlaneHardyNorm_lt_top

end TauCeti
