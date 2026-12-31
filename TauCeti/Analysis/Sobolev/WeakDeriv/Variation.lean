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
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.Lebesgue.EDist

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
    {φ : ℕ → ContDiffBump (0 : ℝ)}
    (h : ∀ (n : ℕ) (q : ℚ), ∫ y, (φ n).normed volume (q - y) • w y =
      ∫ y, deriv (fun y ↦ (φ n).normed volume (q - y)) y • H y)
    (hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (hw : LocallyIntegrable w)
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
  have hd : Directed (· ⊆ ·) (fun r : ℕ ↦ Metric.closedBall (0 : ℝ) r) :=
    Monotone.directed_le fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)
  rw [← setLIntegral_univ, ← Metric.iUnion_closedBall_nat (0 : ℝ),
    setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun r ↦ ?_
  have hlim := tendsto_setLIntegral_enorm_normed_convolution_sub hφ hw
    (isCompact_closedBall (0 : ℝ) r)
  suffices ∫⁻ x in Metric.closedBall (0 : ℝ) r, edist (0 : E) (w x) ≤ eVariationOn H S by
    simpa only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg] using this
  refine lintegral_edist_le_of_tendsto (l := atTop) (g := fun _ ↦ 0)
    (f := fun n ↦ mollifier n ⋆[L, volume] w)
    aestronglyMeasurable_const (.of_forall fun n ↦ (hcw n).aestronglyMeasurable) ?_ ?_
  · refine .of_forall fun n ↦ ?_
    simp only [eDist_eq_eNorm_sub, zero_sub, eNorm_neg]
    exact (setLIntegral_le_lintegral _ _).trans (hn n)
  · simpa only [eDist_eq_eNorm_sub] using hlim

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
    (φ := ContDiffBump.shrinking two_pos)
    ?_ (ContDiffBump.tendsto_rOut_shrinking two_pos) hw.neg hS
  intro n q
  let ρ := ContDiffBump.shrinking (c := (0 : ℝ)) two_pos n
  have heq := (hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).mp h
    (fun y ↦ ρ.normed volume (q - y)) (ρ.contDiff_normed_sub volume q)
    (ρ.hasCompactSupport_normed_sub volume q) (subset_univ _)
  simpa only [Pi.neg_apply, smul_neg, integral_neg, lineDeriv_one] using heq.symm

end TauCeti
