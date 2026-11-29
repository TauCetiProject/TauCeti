/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Exponential estimates for square-integrable tails

The weight `exp(-rate * s)` has exact `L²` norm `exp(-rate * a) / √(2 * rate)`
on the half-line above `a`. Cauchy–Schwarz therefore bounds any integral dominated by
that weight times a square-integrable density, including integrals over a finite part
of the half-line.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

private theorem exp_neg_mul_sq (rate s : ℝ) :
    Real.exp (-rate * s) ^ 2 = Real.exp (-(2 * rate) * s) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- An exponentially decreasing weight is square-integrable on any right half-line. -/
theorem memLp_exp_neg_mul_Ioi {rate : ℝ} (hrate : 0 < rate) (a : ℝ) :
    MemLp (fun s : ℝ ↦ Real.exp (-rate * s)) 2 (volume.restrict (Ioi a)) := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (-rate * s) := by fun_prop
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  simp_rw [exp_neg_mul_sq]
  exact integrableOn_exp_mul_Ioi (by linarith : -(2 * rate) < 0) a

/-- The exact norm of an exponentially decreasing weight on a right half-line. -/
theorem lpNorm_exp_neg_mul_Ioi {rate : ℝ} (hrate : 0 < rate) (a : ℝ) :
    lpNorm (fun s : ℝ ↦ Real.exp (-rate * s)) 2 (volume.restrict (Ioi a)) =
      Real.exp (-rate * a) / Real.sqrt (2 * rate) := by
  rw [lpNorm_two_eq_sqrt_integral_norm_sq (memLp_exp_neg_mul_Ioi hrate a).aestronglyMeasurable]
  simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, exp_neg_mul_sq]
  rw [integral_exp_mul_Ioi (by linarith : -(2 * rate) < 0)]
  have hexp : Real.exp (-(2 * rate) * a) = Real.exp (-rate * a) ^ 2 :=
    (exp_neg_mul_sq rate a).symm
  rw [neg_div_neg_eq, hexp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Cauchy–Schwarz on a right half-line with the exact exponentially decaying weight. The same
bound applies on any measurable subset of the half-line. -/
theorem norm_setIntegral_le_lpNorm_exp_tail {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {rate a : ℝ} (hrate : 0 < rate)
    {S : Set ℝ} (hS : S ⊆ Ioi a) {f : ℝ → F} {g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioi a)))
    (hdom : ∀ᵐ s ∂volume.restrict S, ‖g s‖ ≤ Real.exp (-rate * s) * ‖f s‖) :
    ‖∫ s in S, g s‖ ≤
      (Real.exp (-rate * a) / Real.sqrt (2 * rate)) * lpNorm f 2 (volume.restrict (Ioi a)) := by
  have hw := memLp_exp_neg_mul_Ioi hrate a
  have hh := hw.integrable_mul hf.norm
  have hsub : volume.restrict S ≤ volume.restrict (Ioi a) := Measure.restrict_mono hS le_rfl
  have hpair := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hw : MemLp _ (ENNReal.ofReal 2) (volume.restrict (Ioi a)))
    (by simpa using hf.norm : MemLp (fun s ↦ ‖f s‖) (ENNReal.ofReal 2) (volume.restrict (Ioi a)))
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm] at hpair
  calc
    _ ≤ ∫ s in S, Real.exp (-rate * s) * ‖f s‖ :=
      norm_integral_le_of_norm_le (hh.mono_measure hsub) hdom
    _ ≤ ∫ s in Ioi a, Real.exp (-rate * s) * ‖f s‖ :=
      integral_mono_measure hsub (ae_of_all _ fun _ ↦ by positivity) hh
    _ ≤ _ := by
      rw [← lpNorm_exp_neg_mul_Ioi hrate a,
        lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
          hw.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
          hf.aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofNat, one_div, neg_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        using hpair

end TauCeti
