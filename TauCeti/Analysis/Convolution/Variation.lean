/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Pointwise variation of a mollification on the line

Convolution with a normalized bump `ρ` averages the translates of a function `H : ℝ → E` with
the weights `ρ`, so the variation of `ρ ⋆ H` on the line is at most the variation of `H`. The
variation of `H` may be taken along any set of full measure, since almost every translate of a
finite sequence of points lies in such a set.

## Main results

* `ContDiffBump.eVariationOn_normed_convolution_le`: mollification does not increase the
  pointwise variation.

The result is adapted from the proof of Lipschitz continuity in time of weak solutions of
conservation laws, `TauCeti.lintegral_sub_le_of_isWeakConservationLaw`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mollification does not increase pointwise variation**, even when the variation of `H` is taken
only along a set `S` of full measure. -/
theorem ContDiffBump.eVariationOn_normed_convolution_le (ρ : ContDiffBump (0 : ℝ)) {H : ℝ → E}
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := BoundedVariationOn.locallyIntegrable_of_ae_mem htop hS
  refine iSup_le ?_
  rintro ⟨n, a, ha, -⟩
  have hint (x : ℝ) : Integrable fun z ↦ ρ.normed volume z • H (x - z) :=
    (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hH x)
  have hmass : ∫⁻ z, ‖ρ.normed volume z‖ₑ = 1 := by
    simp_rw [Real.eNorm_of_nonneg (ρ.nonneg_normed _)]
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
      (.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]
  -- For almost every `z`, all the translates `a i - z` lie in `S`.
  have hz : ∀ᵐ z : ℝ, ∀ i, a i - z ∈ S :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (a i)).ae hS
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ Finset.range n, edist (ρ.normed volume z • H (a (i + 1) - z))
          (ρ.normed volume z • H (a i - z)) :=
        TauCeti.sum_edist_integral_le_lintegral (F := fun z x ↦ ρ.normed volume z • H (x - z))
          (fun i ↦ hint (a i)) n
    _ ≤ ∫⁻ z, ‖ρ.normed volume z‖ₑ * eVariationOn H S := by
        refine lintegral_mono_ae (hz.mono fun z hz ↦ ?_)
        simp_rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_right (eVariationOn.sum_le (u := fun i ↦ a i - z)
          (fun i j hij ↦ sub_le_sub_right (ha hij) z) hz) _
    _ = eVariationOn H S := by
        rw [lintegral_mul_const'' _ ρ.continuous_normed.aemeasurable.eNorm, hmass, one_mul]
