/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.BoundedVariation.IntervalIntegral
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Convolution.Variation
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Pointwise variation and weak derivatives on the line

## Main results

* `TauCeti.lintegral_enorm_le_eVariationOn_of_mollifier_tests`: it suffices to test against
  rational translates of a shrinking sequence of mollifiers.
* `TauCeti.HasWeakLineDerivOn.lintegral_enorm_le_eVariationOn` bounds the integral of the
  norm of a weak derivative by the pointwise variation.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Convolution Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The `L¹` norm of a weak derivative is at most the pointwise variation**, taken along a set `S`
of full measure. Here `w` is the weak derivative of `-H`, tested against the translates of the
mollifiers by rational numbers only. -/
theorem lintegral_enorm_le_eVariationOn_of_mollifier_tests [CompleteSpace E] {w H : ℝ → E}
    {φ : ℕ → ContDiffBump (0 : ℝ)} {K : ℝ}
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, (φ n).rOut ≤ K * (φ n).rIn)
    (hw : LocallyIntegrable w)
    (h : ∀ (n : ℕ) (q : ℚ), ∫ y, (φ n).normed volume (q - y) • w y =
      ∫ y, deriv (fun y ↦ (φ n).normed volume (q - y)) y • H y)
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := (BoundedVariationOn.locallyBoundedVariationOn htop).locallyIntegrable_of_ae_mem hS
  let mollifier (n : ℕ) := (φ n).normed volume
  have hdif (n : ℕ) : ContDiff ℝ 1 (mollifier n) := (φ n).contDiff_normed
  have hcs (n : ℕ) : HasCompactSupport (mollifier n) := (φ n).hasCompactSupport_normed
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have hcw (n : ℕ) : Continuous (mollifier n ⋆[L, volume] w) :=
    (hcs n).continuous_convolution_left L (hdif n).continuous hw
  have hcH (n : ℕ) : Continuous (deriv (mollifier n) ⋆[L, volume] H) :=
    (hcs n).deriv.continuous_convolution_left L ((hdif n).continuous_deriv le_rfl) hH
  -- The identity holds at every point, by continuity.
  have hpt (n : ℕ) : mollifier n ⋆[L, volume] w = -(deriv (mollifier n) ⋆[L, volume] H) := by
    refine (hcw n).ext_on Rat.denseRange_cast (hcH n).neg ?_
    rintro _ ⟨q, rfl⟩
    simp only [convolution_eq_swap, Pi.neg_apply, L, ContinuousLinearMap.lsmul_apply]
    rw [h n q, ← integral_neg]
    congr with y
    rw [← neg_smul, deriv_comp_const_sub]
  have hn (n : ℕ) : ∫⁻ x, ‖(mollifier n ⋆[L, volume] w) x‖ₑ ≤ eVariationOn H S := by
    have hd (x : ℝ) : ‖(mollifier n ⋆[L, volume] w) x‖ₑ =
        ‖deriv (mollifier n ⋆[L, volume] H) x‖ₑ := by
      rw [hpt, Pi.neg_apply, eNorm_neg, ((hcs n).hasDerivAt_convolution_left
        L (hdif n) hH x).deriv]
    simp_rw [hd]
    exact (lintegral_enorm_deriv_le_eVariationOn_univ _).trans
      ((φ n).eVariationOn_normed_convolution_le hS)
  have hlim : ∀ᵐ x, Tendsto (fun n ↦ (mollifier n ⋆[L, volume] w) x) atTop (𝓝 (w x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hK hw
  rw [← eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable]
  refine Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦ ?_)
    (fun n ↦ (hcw n).aestronglyMeasurable) hw.aestronglyMeasurable hlim
  simpa only [eLpNorm_one_eq_lintegral_eNorm (hcw n).aestronglyMeasurable] using hn n

/-- The `L¹` norm of the weak derivative of `H` on the line is at most the pointwise variation
of `H` along any set of full measure. -/
theorem HasWeakLineDerivOn.lintegral_enorm_le_eVariationOn {H w : ℝ → E} {S : Set ℝ}
    (h : HasWeakLineDerivOn volume ⊤ H w 1) (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  have := h.completeSpace
  have hw : LocallyIntegrable w :=
    locallyIntegrableOn_univ.1 (by simpa using h.locallyIntegrableOn_deriv)
  suffices ∫⁻ x, ‖-w x‖ₑ ≤ eVariationOn H S by simpa only [eNorm_neg] using this
  refine lintegral_enorm_le_eVariationOn_of_mollifier_tests
    (φ := ContDiffBump.shrinking two_pos) (K := 2)
    (ContDiffBump.tendsto_rOut_shrinking two_pos)
    (.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn two_pos n).le)
    hw.neg ?_ hS
  intro n q
  let ρ := ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n
  have heq := (hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h
    (fun y ↦ ρ.normed volume (q - y)) (ρ.contDiff_normed_sub volume q)
    (ρ.hasCompactSupport_normed_sub volume q) (subset_univ _)
  simpa only [Pi.neg_apply, smul_neg, integral_neg, lineDeriv_one] using heq.symm

end TauCeti
