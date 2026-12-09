/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure

/-!
# Weighted Bergman spaces of the upper half-plane

For a real exponent `α`, the weighted area measure `y ^ α dx dy` on the upper half-plane is
`TauCeti.upperHalfPlaneWeightedMeasure α`. Its weight is continuous and positive on the half-plane,
so it is a Bergman measure there (`TauCeti.isBergmanMeasure_upperHalfPlaneWeightedMeasure`), and
functions continuous on the half-plane are almost everywhere strongly measurable for it
(`TauCeti.aestronglyMeasurable_upperHalfPlaneWeightedMeasure`). Since
`y ^ α dx dy = y ^ (α + 2) · (y ^ (-2) dx dy)`, integrals against it are integrals over `ℍ` against
Mathlib's invariant measure `volume` (`TauCeti.lintegral_upperHalfPlaneWeightedMeasure`). Hence,
for every real `α`, the weighted Bergman space
`weightedBergmanSpace F upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure α)` of holomorphic
functions with values in a complex Banach space `F`, square integrable for `y ^ α dx dy`, is a
Banach space (`TauCeti.WeightedBergmanSpace.instCompleteSpace`) with continuous point evaluations
(`TauCeti.WeightedBergmanSpace.evalCLM`), whose elements are determined by their holomorphic
representatives on `ℍ` (`TauCeti.WeightedBergmanSpace.ext_upperHalfPlane`). For suitable `α`
these are the spaces on which the holomorphic discrete series of `PSL₂(ℝ)` is realised.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal UpperHalfPlane

namespace TauCeti

/-- The weighted area measure `y ^ α dx dy` on the upper half-plane, for a real exponent `α`. -/
def upperHalfPlaneWeightedMeasure (α : ℝ) : Measure ℂ :=
  weightedAreaMeasure upperHalfPlaneOpens fun z ↦ z.im ^ α

/-- The measure `y ^ α dx dy` on the upper half-plane is the weighted area measure on the
half-plane with weight `y ^ α`. -/
theorem upperHalfPlaneWeightedMeasure_def (α : ℝ) :
    upperHalfPlaneWeightedMeasure α = weightedAreaMeasure upperHalfPlaneOpens fun z ↦ z.im ^ α :=
  (rfl)

/-- The `y ^ α dx dy` measure of a measurable set `A` is the integral of `y ^ α` over the part of
`A` in the upper half-plane. -/
theorem upperHalfPlaneWeightedMeasure_apply (α : ℝ) {A : Set ℂ} (hA : MeasurableSet A) :
    upperHalfPlaneWeightedMeasure α A =
      ∫⁻ z in A ∩ UpperHalfPlane.upperHalfPlaneSet, ENNReal.ofReal (z.im ^ α) := by
  rw [upperHalfPlaneWeightedMeasure_def, weightedAreaMeasure_apply hA, coe_upperHalfPlaneOpens]

/-- **Weighted area integrals on the upper half-plane as hyperbolic integrals.** The integral of
any function against `y ^ α dx dy` is the integral over `ℍ`, against Mathlib's invariant measure
`y ^ (-2) dx dy`, of the function times `y ^ (α + 2)`. -/
theorem lintegral_upperHalfPlaneWeightedMeasure (α : ℝ) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z, h z ∂upperHalfPlaneWeightedMeasure α =
      ∫⁻ τ : ℍ, ENNReal.ofReal (τ.im ^ (α + 2)) * h τ := by
  rw [UpperHalfPlane.lintegral_eq_setLIntegral_inv_im_sq_mul, upperHalfPlaneWeightedMeasure_def,
    weightedAreaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (Complex.measurable_im.pow_const α).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), coe_upperHalfPlaneOpens]
  refine setLIntegral_congr_fun UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet
    fun w (hw : 0 < w.im) ↦ ?_
  have hpow : (w.im ^ 2)⁻¹ * w.im ^ (α + 2) = w.im ^ α := by
    rw [Real.rpow_add hw, Real.rpow_two]
    field_simp
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _)), hpow]

/-- A function continuous on the upper half-plane is almost everywhere strongly measurable for
`y ^ α dx dy`, which is concentrated on the upper half-plane. -/
theorem aestronglyMeasurable_upperHalfPlaneWeightedMeasure {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {α : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f UpperHalfPlane.upperHalfPlaneSet) :
    AEStronglyMeasurable f (upperHalfPlaneWeightedMeasure α) := by
  rw [upperHalfPlaneWeightedMeasure_def]
  exact aestronglyMeasurable_weightedAreaMeasure
    (coe_upperHalfPlaneOpens ▸ UpperHalfPlane.isOpen_upperHalfPlaneSet.measurableSet)
    (coe_upperHalfPlaneOpens ▸ hf)

/-- The measure `y ^ α dx dy` on the upper half-plane is a Bergman measure for the
upper half-plane. -/
instance isBergmanMeasure_upperHalfPlaneWeightedMeasure (α : ℝ) :
    IsBergmanMeasure upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure α) := by
  rw [upperHalfPlaneWeightedMeasure_def]
  exact isBergmanMeasure_weightedAreaMeasure
    (fun _ hz ↦ (Complex.continuous_im.continuousAt.rpow_const
      (Or.inl (mem_upperHalfPlaneOpens.1 hz).ne')).continuousWithinAt)
    fun _ hz ↦ Real.rpow_pos_of_pos (mem_upperHalfPlaneOpens.1 hz) α

namespace WeightedBergmanSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : Measure ℂ}

/-- The holomorphic representatives of a weighted Bergman space of the upper half-plane are
holomorphic on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem differentiableOn_representative_upperHalfPlane
    (u : weightedBergmanSpace F upperHalfPlaneOpens μ) :
    DifferentiableOn ℂ (representative u) UpperHalfPlane.upperHalfPlaneSet :=
  coe_upperHalfPlaneOpens ▸ differentiableOn_representative u

/-- Two elements of a weighted Bergman space of the upper half-plane are equal when their
holomorphic representatives agree on `ℍ`. -/
theorem ext_upperHalfPlane [IsBergmanMeasure upperHalfPlaneOpens μ]
    {u v : weightedBergmanSpace F upperHalfPlaneOpens μ}
    (h : ∀ τ : ℍ, representative u τ = representative v τ) : u = v :=
  ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    exact h z

end WeightedBergmanSpace

end TauCeti
