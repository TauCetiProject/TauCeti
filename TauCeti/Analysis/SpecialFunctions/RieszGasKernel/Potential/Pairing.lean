/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.SpecialFunctions.RieszGasKernel.Potential.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Testing the gas potential by integration against the source

Fubini transfers a test on the potential to the family of translated tests on
the kernel. Tests can take values in any real normed space, including the complex numbers.
The integral identity uses the Bochner integral, which is zero for incomplete codomains.
-/

public section

open MeasureTheory Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure] {s : ℝ}
    {μ : Measure E} [IsFiniteMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- For `s < dim E` and a finite, compactly supported source `μ`, the product of its potential
with a continuous integrable test `f` is integrable for Haar measure `ρ`. When `s ≤ 0`,
the test must also have a finite absolute moment of order `β > 0` with `β ≥ -s`. -/
theorem integrable_gasKernelPotential_smul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    Integrable (fun x ↦ gasKernelPotential s μ x • f x) ρ := by
  have h := integrable_toReal_gasKernel_sub_smul hs hμ hc hi hm
  have hg :=
    (locallyIntegrable_gasKernelPotential_of_isCompact_support (ρ := ρ) hs hμ).aestronglyMeasurable
  refine h.integral_norm_prod_left.mono' (hg.smul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [gasKernelPotential_apply, norm_smul, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)

/-- For `s < dim E`, pairing the potential of a finite, compactly supported source `μ`
with a continuous integrable test `f` against Haar measure `ρ` equals the integral against
`μ` of the kernel paired with translates of `f`. When `s ≤ 0`, assume a finite absolute
moment of order `β > 0` with `β ≥ -s`. -/
theorem integral_gasKernelPotential_smul (hs : s < (finrank ℝ E : ℝ))
    (hμ : IsCompact μ.support) (hc : Continuous f) (hi : Integrable f ρ)
    (hm : 0 < s ∨ ∃ β : ℝ, 0 < β ∧ -s ≤ β ∧ Integrable (fun x ↦ ‖x‖ ^ β • f x) ρ) :
    (∫ x, gasKernelPotential s μ x • f x ∂ρ) =
      ∫ a, (∫ z, (gasKernel s z).toReal • f (z + a) ∂ρ) ∂μ := by
  by_cases hF : CompleteSpace F
  case neg => simp [integral_of_not_completeSpace hF]
  simp_rw [gasKernelPotential_apply, ← integral_smul_const]
  rw [integral_integral_swap (f := fun x a ↦ (gasKernel s (x - a)).toReal • f x)
    (integrable_toReal_gasKernel_sub_smul hs hμ hc hi hm)]
  apply integral_congr_ae
  filter_upwards with a
  rw [← integral_add_right_eq_self (fun x ↦ (gasKernel s (x - a)).toReal • f x) a]
  simp only [add_sub_cancel_right]

end TauCeti
