/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Base
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Testing the gas potential by integration against the source

Fubini transfers a test on the potential to the family of translated tests on
the kernel. All source dependence is through the translation and the outer integral.
-/

public section

open MeasureTheory Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {s : ℝ}
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}

/-- Absolute integrability of a test against the potential. -/
theorem integrable_gasKernelPotential_mul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) ρ) :
    Integrable (fun x ↦ gasKernelPotential s μ x * f x) ρ := by
  simpa only [gasKernelPotential_apply, integral_mul_const] using
    (integrable_gasKernel_sub_toReal_mul hs hμ hc hi hm).integral_prod_left

/-- Pairing a potential with a test amounts to pairing the kernel with all translates
of the test and then integrating against the source. -/
theorem integral_gasKernelPotential_mul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β * f x) ρ) :
    (∫ x, gasKernelPotential s μ x * f x ∂ρ) =
      ∫ a, (∫ z, (gasKernel s z).toReal * f (z + a) ∂ρ) ∂μ := by
  simp_rw [gasKernelPotential_apply, ← integral_mul_const]
  rw [integral_integral_swap (f := fun x a ↦ (gasKernel s (x - a)).toReal * f x)
    (integrable_gasKernel_sub_toReal_mul hs hμ hc hi hm)]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_add_right_eq_self (fun x ↦ (gasKernel s (x - a)).toReal * f x) a]
  simp only [add_sub_cancel_right]

end TauCeti
