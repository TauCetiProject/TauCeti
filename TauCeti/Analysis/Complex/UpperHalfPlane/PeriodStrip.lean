/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Algebra.Order.ToIntervalMod

/-! # Canonical representatives in a period strip -/

public noncomputable section
open Asymptotics Filter UpperHalfPlane
open scoped Topology
namespace UpperHalfPlane

/-- The canonical translate of an upper-half-plane point whose real part lies in one period
strip.  It has the same imaginary part as the original point. -/
def periodStripRepresentative (w : ℝ) (z : ℍ) : ℍ :=
  (((-(Int.floor (z.re / w)) : ℤ) : ℝ) * w) +ᵥ z

@[simp]
theorem periodStripRepresentative_im (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z).im = z.im := by
  simp [periodStripRepresentative]

/-- The defining translate of the canonical representative. -/
theorem periodStripRepresentative_def (w : ℝ) (z : ℍ) :
    periodStripRepresentative w z = (((-⌊z.re / w⌋ : ℤ) : ℝ) * w) +ᵥ z :=
  (rfl)

@[simp]
theorem coe_periodStripRepresentative (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z : ℂ) = (((-⌊z.re / w⌋ : ℤ) : ℝ) * w : ℝ) + (z : ℂ) := by
  rw [periodStripRepresentative_def, coe_vadd]

/-- Its real part is the usual remainder after division by the width. -/
theorem periodStripRepresentative_re (w : ℝ) (z : ℍ) :
    (periodStripRepresentative w z).re = z.re - ⌊z.re / w⌋ * w := by
  simp only [periodStripRepresentative_def, vadd_re, Int.cast_neg]
  ring

/-- For positive width the representative lies in the half-open strip. -/
theorem periodStripRepresentative_re_mem (w : ℝ) (z : ℍ) (hw : 0 < w) :
    (periodStripRepresentative w z).re ∈ Set.Ico 0 w := by
  have hmod : toIcoMod hw 0 z.re = (periodStripRepresentative w z).re := by
    simp only [toIcoMod, toIcoDiv_eq_floor, sub_zero, zsmul_eq_mul,
      periodStripRepresentative_re]
  rw [← hmod]
  exact toIcoMod_mem_Ico' hw z.re

/-- A point already in the strip is fixed by the canonical representative. -/
@[simp]
theorem periodStripRepresentative_eq_self (w : ℝ) (z : ℍ) (hw : 0 < w)
    (hz : z.re ∈ Set.Ico 0 w) : periodStripRepresentative w z = z := by
  have hdiv : toIcoDiv hw 0 z.re = (0 : ℤ) :=
    (toIcoDiv_eq_iff hw).mpr (by simpa only [zero_smul, sub_zero, zero_add] using hz)
  rw [toIcoDiv_eq_floor, sub_zero] at hdiv
  simp only [periodStripRepresentative_def, hdiv, neg_zero, Int.cast_zero,
    zero_mul, zero_vadd]

/-- The representative differs by an integer multiple of the period. -/
theorem exists_int_periodStripRepresentative_eq_vadd (w : ℝ) (z : ℍ) :
    ∃ n : ℤ, periodStripRepresentative w z = ((n : ℝ) * w) +ᵥ z :=
  ⟨-⌊z.re / w⌋, periodStripRepresentative_def w z⟩

/-- On a fixed positive-width strip the norm is bounded by the imaginary part near infinity. -/
theorem periodStripRepresentative_isBigO_im (w : ℝ) (hw : 0 < w) :
    (fun z : ℍ ↦ (periodStripRepresentative w z : ℂ)) =O[atImInfty]
      fun z ↦ z.im := by
  have him : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im :=
    (atImInfty_mem _).mpr ⟨1, fun _ hz ↦ hz⟩
  refine IsBigO.of_bound (w + 1) (him.mono fun z hz ↦ ?_)
  have hre := periodStripRepresentative_re_mem w z hw
  rw [Real.norm_of_nonneg z.im_pos.le]
  calc
    ‖(periodStripRepresentative w z : ℂ)‖ ≤
        |(periodStripRepresentative w z).re| + |(periodStripRepresentative w z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = (periodStripRepresentative w z).re + z.im := by
      rw [abs_of_nonneg hre.1, periodStripRepresentative_im, abs_of_pos z.im_pos]
    _ ≤ w + z.im := by linarith [hre.2.le]
    _ ≤ (w + 1) * z.im := by nlinarith [hw.le]

end UpperHalfPlane
