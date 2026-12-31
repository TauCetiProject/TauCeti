/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic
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

/-- A walk with centered Laplace increments releases a Laplace law centered at its input. -/
@[simp 1100]
theorem additiveWalk_laplaceMeasure_zero_apply (b x : ℝ) :
    (laplaceMeasure 0 b).additiveWalk x = laplaceMeasure x b := by
  rw [Measure.additiveWalk_apply]
  simpa only [add_comm x, zero_add] using laplaceMeasure_map_add_const 0 x b

/-- Mixing Laplace laws of fixed scale over square-integrable locations gives a
square-integrable law. For nonpositive scale the mixture is the zero measure. -/
theorem memLp_two_id_laplaceMeasure_comp [IsFiniteMeasure P] (hP : MemLp id 2 P)
    (hL : ∀ x, L x = laplaceMeasure x b) : MemLp id 2 (L ∘ₘ P) := by
  have heq : L = (laplaceMeasure 0 b).additiveWalk :=
    Kernel.ext fun x ↦ (hL x).trans (additiveWalk_laplaceMeasure_zero_apply b x).symm
  rw [heq, Measure.bind_additiveWalk]
  apply Measure.memLp_id_conv hP
  simpa only [asymmetricLaplaceMeasure_self, inv_inv] using
    memLp_id_asymmetricLaplaceMeasure 0 b⁻¹ b⁻¹

/-- A Laplace mixture of positive fixed scale has the mean of its random location
whenever the mixture is integrable. -/
theorem integral_id_laplaceMeasure_comp (hb : 0 < b) (hL : ∀ x, L x = laplaceMeasure x b)
    (h : Integrable (fun y : ℝ ↦ y) (L ∘ₘ P)) : ∫ y, y ∂(L ∘ₘ P) = ∫ x, x ∂P := by
  rw [Measure.integral_bind L.aemeasurable h]
  simp only [hL, integral_id_laplaceMeasure hb]

/-- If the location has a square-integrable probability law, adding Laplace noise of positive
scale `b` increases its variance by exactly `2 b²`. -/
theorem variance_id_laplaceMeasure_comp [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hb : 0 < b) (hL : ∀ x, L x = laplaceMeasure x b) :
    variance id (L ∘ₘ P) = variance id P + 2 * b ^ 2 := by
  have : IsMarkovKernel L := ⟨fun x ↦ by rw [hL]; exact isProbabilityMeasure_laplaceMeasure hb x⟩
  rw [Kernel.variance_comp L (memLp_two_id_laplaceMeasure_comp hP hL)]
  have hmean : (fun x ↦ ∫ y, id y ∂L x) = id := by
    funext x
    simp only [hL, id_eq, integral_id_laplaceMeasure hb]
  rw [hmean, add_comm]
  simp [hL, variance_id_laplaceMeasure hb]

end TauCeti.Probability
