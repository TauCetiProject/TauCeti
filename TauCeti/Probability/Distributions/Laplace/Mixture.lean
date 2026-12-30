/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Mixture

/-!
# Moments of Laplace mixtures

For a random location with a square-integrable probability law, adding Laplace noise of fixed
positive scale `b` preserves square integrability and the mean and increases variance by `2 b²`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {P : Measure ℝ} {b : ℝ} {L : Kernel ℝ ℝ}

/-- Mixing Laplace laws of fixed scale over square-integrable locations gives a
square-integrable law. For nonpositive scale the mixture is the zero measure. -/
theorem memLp_two_id_comp_laplaceMeasure [IsFiniteMeasure P] (hP : MemLp id 2 P)
    (hL : ∀ x, L x = laplaceMeasure x b) : MemLp id 2 (L ∘ₘ P) := by
  refine (Measure.memLp_two_bind_iff L.aemeasurable measurable_id.aestronglyMeasurable).2 ?_
  rcases le_or_gt b 0 with hb | hb
  · simp [hL, laplaceMeasure_of_nonpos hb]
  have h (x : ℝ) : MemLp id 2 (laplaceMeasure x b) :=
    memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable
      ((variance_id_laplaceMeasure hb x).trans_ne (by positivity))
  refine ⟨ae_of_all _ fun x ↦ by rw [hL]; exact h x, ?_⟩
  refine (hP.integrable_sq.add (integrable_const (2 * b ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
  have := isProbabilityMeasure_laplaceMeasure hb x
  have hv := variance_id_laplaceMeasure hb x
  rw [variance_eq_sub (h x)] at hv
  simp only [Pi.pow_apply, id_eq, integral_id_laplaceMeasure hb] at hv
  simp only [Pi.add_apply, id_eq, hL, Real.norm_eq_abs, sq_abs]
  linarith

/-- A Laplace mixture of positive fixed scale has the mean of its random location
whenever the mixture is integrable. -/
theorem integral_id_comp_laplaceMeasure (hb : 0 < b) (hL : ∀ x, L x = laplaceMeasure x b)
    (h : Integrable (fun y : ℝ ↦ y) (L ∘ₘ P)) : ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P := by
  rw [Measure.integral_bind L.aemeasurable h]
  simp only [hL, integral_id_laplaceMeasure hb]

/-- If the location has a square-integrable probability law, adding Laplace noise of positive
scale `b` increases its variance by exactly `2 b²`. -/
theorem variance_id_comp_laplaceMeasure [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hb : 0 < b) (hL : ∀ x, L x = laplaceMeasure x b) :
    variance id (L ∘ₘ P) = variance id P + 2 * b ^ 2 := by
  have : IsMarkovKernel L := ⟨fun x ↦ by rw [hL]; exact isProbabilityMeasure_laplaceMeasure hb x⟩
  rw [Kernel.variance_comp L (memLp_two_id_comp_laplaceMeasure hP hL)]
  have hmean : (fun x ↦ ∫ y, id y ∂L x) = id := by
    funext x
    simp only [hL, id_eq, integral_id_laplaceMeasure hb]
  rw [hmean, add_comm]
  simp [hL, variance_id_laplaceMeasure hb]

end TauCeti.Probability
