/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Haar convolution and Gelfand pairs on finite groups

On a finite group, convolution against a left-invariant probability measure agrees with
`TauCeti.normalizedConvolution`. The two formulas sum over different variables. The identity
`TauCeti.countingConvolution_apply_left` switches from the right factor to the left factor
without reversing the order of multiplication.

For a finite discrete group this identifies the analytic and algebraic Gelfand conditions
over ℂ. The comparison works for any nonzero finite left-invariant measure since its total
mass scales both convolution products equally.

See I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1, (1.1)–(1.3)
for the counting convention.
-/

public section

namespace MeasureTheory

open Measure TauCeti

variable {G 𝕜 : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [RCLike 𝕜]

/-- On a finite group, convolution against counting measure is counting convolution. -/
@[simp] theorem mconvolution_count (f g : G → 𝕜) :
    f ⋆ₘ[count] g = countingConvolution f g := by
  funext x
  rw [mconvolution_def, integral_count, countingConvolution_apply_left]

variable (μ : Measure G) [μ.IsMulLeftInvariant]

/-- The total mass of a finite left-invariant measure is the factor relating its convolution
to normalized convolution. -/
theorem mconvolution_eq_measureReal_smul_normalizedConvolution [IsFiniteMeasure μ]
    (f g : G → 𝕜) :
    f ⋆ₘ[μ] g = μ.real Set.univ • normalizedConvolution f g := by
  have : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  have : MeasurableInv G := ⟨measurable_of_countable _⟩
  have hμ := measure_eq_div_smul μ count (count_ne_zero Set.univ_nonempty)
    (measure_ne_top _ _)
  calc
    f ⋆ₘ[μ] g = (μ.real Set.univ / count.real (Set.univ : Set G)) • (f ⋆ₘ[count] g) := by
      funext x
      conv_lhs => rw [hμ]
      simp only [mconvolution_def, integral_smul_measure, ENNReal.toReal_div, measureReal_def,
        Pi.smul_apply]
    _ = μ.real Set.univ • normalizedConvolution f g := by
      funext x
      simp [Nat.card_eq_fintype_card, normalizedConvolution_apply, RCLike.real_smul_eq_coe_mul,
        div_eq_mul_inv, mul_assoc]

/-- On a finite group, Haar probability convolution is normalized convolution. -/
theorem mconvolution_eq_normalizedConvolution [IsProbabilityMeasure μ] (f g : G → 𝕜) :
    f ⋆ₘ[μ] g = normalizedConvolution f g := by
  simp [mconvolution_eq_measureReal_smul_normalizedConvolution]

/-- On a finite discrete group, the Gelfand condition for any nonzero finite left-invariant
measure is equivalent to commutativity of counting convolution on bi-invariant functions. -/
theorem Measure.isGelfandPair_iff_isGelfandPair_fintype [TopologicalSpace G]
    [DiscreteTopology G] [IsFiniteMeasure μ] [NeZero μ] (K : Subgroup G) :
    μ.IsGelfandPair K ↔ K.IsGelfandPair ℂ := by
  rw [Measure.isGelfandPair_iff, K.gelfand_iff_normalized (by positivity)]
  simp only [continuous_of_discreteTopology, HasCompactSupport.of_compactSpace, true_implies,
    mconvolution_eq_measureReal_smul_normalizedConvolution,
    (isUnit_iff_ne_zero.mpr (measureReal_univ_ne_zero (μ := μ))).smul_left_cancel]

end MeasureTheory
