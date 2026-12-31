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
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.BoundedVariation.IntervalIntegral
import TauCeti.Analysis.Calculus.BumpFunction.LpNorm
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Variation

/-!
# Pointwise variation of convolution on the line

Convolution with a normalized bump `ρ` averages the translates of a function `H : ℝ → E` with
the weights `ρ`, so the variation of `ρ ⋆ H` on the line is at most the variation of `H`. The
variation of `H` may be taken along any set of full measure, since almost every translate of a
finite sequence of points lies in such a set.

## Main results

* `MeasureTheory.Integrable.eVariationOn_convolution_le`: convolution multiplies variation by
  at most the `L¹` norm of the kernel.
* `ContDiffBump.eVariationOn_normed_convolution_le`: mollification does not increase the
  pointwise variation.
-/

public section

open MeasureTheory Set
open scoped ENNReal Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with an integrable scalar kernel increases pointwise variation by at most
a factor of the kernel's `L¹` norm. The input variation may be taken on any full-measure set. -/
theorem MeasureTheory.Integrable.eVariationOn_convolution_le
    {k : ℝ → ℝ} {H : ℝ → E} {S : Set ℝ}
    (hk : Integrable k) (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      (∫⁻ z, ‖k z‖ₑ) * eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · by_cases hk0 : ∫⁻ z, ‖k z‖ₑ = 0
    · rw [← eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
        eLpNorm_eq_zero_iff one_ne_zero] at hk0
      rw [convolution_congr _ hk0 .rfl, zero_convolution, eVariationOn.constant_on (by simp)]
      exact zero_le
    rw [htop, ENNReal.mul_top hk0]
    exact le_top
  have hH := (BoundedVariationOn.locallyBoundedVariationOn htop).locallyIntegrable_of_ae_mem hS
  obtain ⟨y, hy⟩ := hS.exists
  have hb : ∀ᵐ z, ‖H z‖ ≤ ‖H y‖ + (eVariationOn H S).toReal := by
    filter_upwards [hS] with z hz
    refine (norm_le_norm_add_norm_sub' (H z) (H y)).trans ?_
    rw [← dist_eq_norm]
    exact add_le_add_right (BoundedVariationOn.dist_le htop hz hy) _
  have hint := convolutionExists_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) hk hH.aestronglyMeasurable hb
  refine iSup_le ?_
  rintro ⟨n, a, ha, -⟩
  -- For almost every `z`, all the translates `a i - z` lie in `S`.
  have hz : ∀ᵐ z : ℝ, ∀ i, a i - z ∈ S :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (a i)).ae hS
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ Finset.range n, edist (k z • H (a (i + 1) - z))
          (k z • H (a i - z)) :=
        TauCeti.sum_edist_integral_le_lintegral (g := fun i z ↦ k z • H (a i - z))
          (n := n) (fun i _ ↦ (hint (a i)).integrable)
    _ ≤ ∫⁻ z, ‖k z‖ₑ * eVariationOn H S := by
        refine lintegral_mono_ae (hz.mono fun z hz ↦ ?_)
        simp_rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_right (eVariationOn.sum_le (u := fun i ↦ a i - z)
          (fun i j hij ↦ sub_le_sub_right (ha hij) z) hz) _
    _ = _ := lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm

/-- **Mollification does not increase pointwise variation**, even when the variation of `H` is taken
only along a set `S` of full measure. -/
theorem ContDiffBump.eVariationOn_normed_convolution_le {c : ℝ} (ρ : ContDiffBump c) {H : ℝ → E}
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      eVariationOn H S := by
  have hmass : ∫⁻ z, ‖ρ.normed volume z‖ₑ = 1 := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm ρ.integrable_normed.aestronglyMeasurable] using
      ρ.eLpNorm_one_normed volume
  simpa only [hmass, one_mul] using
    ρ.integrable_normed.eVariationOn_convolution_le (H := H) hS
