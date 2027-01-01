/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Integrability of first-order Taylor remainders

If `f` has a Lipschitz derivative, then `f (x + h) - f x - Df(x) h` is `O(‖h‖²)`. So the Taylor
remainder along a square integrable increment `h = φ(z)` is integrable. The measure need not be
finite, and none of the three terms need be integrable by itself. The jump part of the generator
of a process with infinitely many small jumps is an integral of this kind.

## Main results

* `MeasureTheory.MemLp.integrable_add_sub_sub_fderiv`: integrability of
  `z ↦ f (x + φ z) - f x - Df(x) (φ z)` for `φ` in `L²`.
-/

public section

open scoped NNReal

namespace MeasureTheory

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {φ : α → E} {L : ℝ≥0}

/-- **Integrability of the Taylor remainder.** If `f` is differentiable with a Lipschitz
derivative and `φ` is square integrable, then `z ↦ f (x + φ z) - f x - Df(x) (φ z)` is
integrable. -/
theorem MemLp.integrable_add_sub_sub_fderiv (hφ : MemLp φ 2 μ) (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (fderiv ℝ f)) (x : E) :
    Integrable (fun z ↦ f (x + φ z) - f x - fderiv ℝ f x (φ z)) μ := by
  have hφm := hφ.aestronglyMeasurable
  refine ((hφ.integrable_norm_pow two_ne_zero).const_mul (L : ℝ)).mono' ?_
    (ae_of_all _ fun z ↦ ?_)
  · exact ((hf.continuous.comp_aestronglyMeasurable (hφm.const_add x)).sub
      aestronglyMeasurable_const).sub ((fderiv ℝ f x).continuous.comp_aestronglyMeasurable hφm)
  · simpa [sq, mul_assoc] using hL.norm_add_sub_sub_fderiv_le hf x (φ z)

end MeasureTheory
