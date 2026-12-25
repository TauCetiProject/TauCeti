/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.SpecialFunctions.Log.PosLog

/-!
# Integrability of the logarithm of a finite average

For a finite measure `μ` and finitely many nonnegative a.e.-measurable functions `g i` whose
logarithms are integrable, the logarithm of their average `(#s)⁻¹ ∑_{i ∈ s} g i` is integrable
(`MeasureTheory.integrable_log_inv_mul_sum`). It is dominated by `∑_{i ∈ s} |log (g i)| + log #s`
(`Real.abs_log_inv_mul_sum_le`), and no positivity of the `g i` is needed: a vanishing average has
logarithm `0`.
-/

public section

open Finset

namespace MeasureTheory

variable {ι α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **Integrability of the logarithm of a finite average.** For a finite measure `μ` and
nonnegative a.e.-measurable functions `g i` with `log (g i)` integrable for `i ∈ s`, the logarithm
of the average `(#s)⁻¹ ∑_{i ∈ s} g i` is integrable: its absolute value is at most
`∑_{i ∈ s} |log (g i)| + log #s`. -/
theorem integrable_log_inv_mul_sum [IsFiniteMeasure μ] (s : Finset ι) {g : ι → α → ℝ}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) (hg₀ : ∀ i ∈ s, ∀ᵐ x ∂μ, 0 ≤ g i x)
    (hlog : ∀ i ∈ s, Integrable (fun x ↦ Real.log (g i x)) μ) :
    Integrable (fun x ↦ Real.log ((#s : ℝ)⁻¹ * ∑ i ∈ s, g i x)) μ := by
  refine ((integrable_finsetSum s fun i hi ↦ (hlog i hi).abs).add
    (integrable_const (Real.log #s))).mono'
    ((Finset.aemeasurable_fun_sum s hg).const_mul _).log.aestronglyMeasurable ?_
  filter_upwards [(Filter.eventually_all_finset s).2 hg₀] with x hx
  simpa only [Real.norm_eq_abs, Pi.add_apply, Finset.sum_apply] using
    Real.abs_log_inv_mul_sum_le s hx

end MeasureTheory
