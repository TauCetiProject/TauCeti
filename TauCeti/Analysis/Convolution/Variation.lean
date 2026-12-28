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
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.BoundedVariation.IntervalIntegral
import TauCeti.Analysis.Calculus.BumpFunction.LpNorm
import TauCeti.MeasureTheory.Integral.Bochner.Variation
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Pointwise variation of convolution on the line

Convolution with a normalized bump `ρ` averages the translates of a function `H : ℝ → E` with
the weights `ρ`, so the variation of `ρ ⋆ H` on the line is at most the variation of `H`. The
variation of `H` may be taken along any set of full measure, since almost every translate of a
finite sequence of points lies in such a set.

## Main results

* `TauCeti.eVariationOn_convolution_le`: convolution multiplies variation by at most the
  `L¹` norm of the kernel.
* `ContDiffBump.eVariationOn_normed_convolution_le`: mollification does not increase the
  pointwise variation.
* `TauCeti.HasWeakLineDerivOn.lintegral_enorm_le_eVariationOn`: the `L¹` norm of a weak derivative
  is at most the pointwise variation.
* `TauCeti.lintegral_enorm_le_eVariationOn_of_mollifier_tests`: it suffices to test against
  rational translates of a shrinking sequence of mollifiers.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Convolution Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with an integrable scalar kernel increases pointwise variation by at most
a factor of the kernel's `L¹` norm. The input variation may be taken on any full-measure set. -/
theorem TauCeti.eVariationOn_convolution_le {k : ℝ → ℝ} {H : ℝ → E} {S : Set ℝ}
    (hk : Integrable k) (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      (∫⁻ z, ‖k z‖ₑ) * eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · by_cases hk0 : ∫⁻ z, ‖k z‖ₑ = 0
    · have hzero : k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H = fun _ ↦ 0 := by
        funext x
        apply integral_eq_zero_of_ae
        filter_upwards [(lintegral_eq_zero_iff' hk.aestronglyMeasurable.eNorm).1 hk0] with z hz
        simp only [Pi.zero_apply, eNorm_eq_zero] at hz
        simp [hz]
      rw [hzero, eVariationOn.constant_on (by simp)]
      exact zero_le
    rw [htop, ENNReal.mul_top hk0]
    exact le_top
  have hH := (BoundedVariationOn.locallyBoundedVariationOn htop).locallyIntegrable_of_ae_mem hS
  obtain ⟨y, hy⟩ := hS.exists
  have hint (x : ℝ) : Integrable fun z ↦ k z • H (x - z) := by
    have hx := quasiMeasurePreserving_sub_left volume x
    refine hk.smul_bdd (‖H y‖ + (eVariationOn H S).toReal)
      (hH.aestronglyMeasurable.comp_quasiMeasurePreserving hx) ?_
    filter_upwards [hx.ae hS] with z hz
    refine (norm_le_norm_add_norm_sub' (H (x - z)) (H y)).trans ?_
    rw [← dist_eq_norm]
    exact add_le_add_right (BoundedVariationOn.dist_le htop hz hy) _
  refine iSup_le ?_
  rintro ⟨n, a, ha, -⟩
  -- For almost every `z`, all the translates `a i - z` lie in `S`.
  have hz : ∀ᵐ z : ℝ, ∀ i, a i - z ∈ S :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (a i)).ae hS
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ Finset.range n, edist (k z • H (a (i + 1) - z))
          (k z • H (a i - z)) :=
        TauCeti.sum_edist_integral_le_lintegral (g := fun i z ↦ k z • H (a i - z))
          (fun i ↦ hint (a i)) n
    _ ≤ ∫⁻ z, ‖k z‖ₑ * eVariationOn H S := by
        refine lintegral_mono_ae (hz.mono fun z hz ↦ ?_)
        simp_rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_right (eVariationOn.sum_le (u := fun i ↦ a i - z)
          (fun i j hij ↦ sub_le_sub_right (ha hij) z) hz) _
    _ = _ := lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm

/-- **Mollification does not increase pointwise variation**, even when the variation of `H` is taken
only along a set `S` of full measure. -/
theorem ContDiffBump.eVariationOn_normed_convolution_le (ρ : ContDiffBump (0 : ℝ)) {H : ℝ → E}
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      eVariationOn H S := by
  have hmass : ∫⁻ z, ‖ρ.normed volume z‖ₑ = 1 := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm ρ.integrable_normed.aestronglyMeasurable] using
      ρ.eLpNorm_one_normed volume
  simpa only [hmass, one_mul] using
    (TauCeti.eVariationOn_convolution_le (H := H) ρ.integrable_normed hS)

namespace TauCeti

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
    (fun y ↦ ρ.normed volume (q - y)) (ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id))
    (ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft (q : ℝ))) (subset_univ _)
  simpa only [Pi.neg_apply, smul_neg, integral_neg, lineDeriv_one] using heq.symm

end TauCeti
