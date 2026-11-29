/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Horizontal contour shifts without poles

The integrals on the two edges of a horizontal strip agree when the integrand is holomorphic
inside, continuous on the closed strip, and decays uniformly along the vertical connectors.
Rotation by `i` reduces this to the vertical line shift with an empty pole set.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti.Contour

private theorem I_mul_line (r s : ℝ) : I * ((r : ℂ) + s * I) = (-s : ℝ) + r * I := by
  rw [mul_add, mul_left_comm I, I_mul_I, mul_neg_one, ofReal_neg, add_comm, mul_comm I]

/-- Integrable horizontal line integrals agree across a holomorphic strip when the values on both
vertical connectors go uniformly to zero. -/
theorem integral_horizontal_eq_of_norm_le {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hFc : ContinuousOn F {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hFd : DifferentiableOn ℂ F {z : ℂ | a < z.im ∧ z.im < b})
    (ha : Integrable fun x : ℝ ↦ F (x + a * I)) (hb : Integrable fun x : ℝ ↦ F (x + b * I))
    {B : ℝ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hbound : ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc a b,
      ‖F ((T : ℂ) + y * I)‖ ≤ B T ∧ ‖F ((-T : ℝ) + y * I)‖ ≤ B T) :
    (∫ x : ℝ, F (x + b * I)) = ∫ x : ℝ, F (x + a * I) := by
  let G : ℂ → ℂ := fun w ↦ F (I * w)
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hinteg (r : ℝ) (hr : Integrable fun x : ℝ ↦ F (x + r * I)) :
      Integrable fun y : ℝ ↦ G (r + y * I) := by
    simpa only [G, I_mul_line, Function.comp_def] using hneg.integrable_comp_of_integrable hr
  have hInt (r : ℝ) : (∫ y : ℝ, G (r + y * I)) = ∫ x : ℝ, F (x + r * I) := by
    simpa only [G, I_mul_line, Function.comp_def] using
      hneg.integral_comp measurableEmbedding_neg (fun x : ℝ ↦ F (x + r * I))
  have hcont : ContinuousOn G ({z : ℂ | a ≤ z.re ∧ z.re ≤ b} \ (↑(∅ : Finset ℂ) : Set ℂ)) :=
    hFc.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ by
      simpa only [I_mul_im, mem_ofPred_eq] using hw.1
  have hdiff : DifferentiableOn ℂ G ({z : ℂ | a < z.re ∧ z.re < b} \ (↑(∅ : Finset ℂ) : Set ℂ)) :=
    hFd.comp (differentiable_id.const_mul I).differentiableOn fun w hw ↦ by
      simpa only [I_mul_im, mem_ofPred_eq] using hw.1
  have h := integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le G hab ∅
    (by simp) hcont hdiff (by simp) (hinteg b hb) (hinteg a ha) hB ?_
  · simpa only [hInt, Finset.sum_empty, mul_zero, sub_eq_zero] using h
  · filter_upwards [hbound] with T hT y hy
    have h := hT y hy
    simpa only [G, sub_eq_add_neg, ← neg_mul, ← ofReal_neg, I_mul_line, neg_neg] using h.symm

end TauCeti.Contour
