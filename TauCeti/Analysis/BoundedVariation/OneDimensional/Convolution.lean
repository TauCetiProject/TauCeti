/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.LpNorm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Pointwise variation of averages on the line

Averaging and mollification control the variation along sets of full measure.
Testing against rational translates of shrinking bumps suffices to bound the
integral of the norm of a weak derivative by this variation.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A function of bounded variation along a set `S` of full measure is locally integrable. -/
theorem locallyIntegrable_of_eVariationOn_ne_top {H : ℝ → E} {S : Set ℝ}
    (hS : ∀ᵐ x, x ∈ S) (hH : eVariationOn H S ≠ ∞) : LocallyIntegrable H := by
  obtain ⟨x₀, hx₀⟩ := hS.exists
  -- `H` is continuous along `S` outside a countable set `N`, as its variation function is.
  set N := {x ∈ S | ¬ContinuousWithinAt H S x}
  have hN : N.Countable := by
    have h := (variationOnFromTo.monotoneOn (BoundedVariationOn.locallyBoundedVariationOn hH)
      hx₀).countable_not_continuousWithinAt
    refine h.mono ?_
    rintro x ⟨hxS, hx⟩
    exact ⟨hxS, fun h' ↦
      hx ((BoundedVariationOn.continuousWithinAt_variationOnFromTo_iff hH hx₀ hxS).1 h')⟩
  have hc : ContinuousOn H (S \ N) := fun x hx ↦
    (not_not.1 fun h ↦ hx.2 ⟨hx.1, h⟩ : ContinuousWithinAt H S x).mono sdiff_subset
  have hm : AEStronglyMeasurable H volume :=
    hc.comp_aestronglyMeasurable aestronglyMeasurable_id (hS.and (hN.ae_notMem volume))
  refine (locallyIntegrable_const (‖H x₀‖ + (eVariationOn H S).toReal)).mono hm ?_
  filter_upwards [hS] with x hx
  refine ((norm_le_norm_add_norm_sub' (H x) (H x₀)).trans ?_).trans (le_abs_self _)
  gcongr
  rw [← dist_eq_norm]
  exact BoundedVariationOn.dist_le hH hx hx₀

/-- **Mollification does not increase pointwise variation**, even when the variation of `H` is taken
only along a set `S` of full measure. -/
theorem _root_.ContDiffBump.eVariationOn_normed_convolution_le
    (ρ : ContDiffBump (0 : ℝ)) {H : ℝ → E}
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    eVariationOn (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) univ ≤
      eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := locallyIntegrable_of_eVariationOn_ne_top hS htop
  refine iSup_le ?_
  rintro ⟨n, a, ha, -⟩
  have hint (x : ℝ) : Integrable fun z ↦ ρ.normed volume z • H (x - z) :=
    (ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hH x)
  have hmass : ∫⁻ z, ‖ρ.normed volume z‖ₑ = 1 := by
    rw [← eLpNorm_one_eq_lintegral_eNorm ρ.continuous_normed.aestronglyMeasurable,
      ρ.eLpNorm_one_normed]
  -- For almost every `z`, all the translates `a i - z` lie in `S`.
  have hz : ∀ᵐ z : ℝ, ∀ i, a i - z ∈ S :=
    ae_all_iff.2 fun i ↦ (quasiMeasurePreserving_sub_left volume (a i)).ae hS
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ Finset.range n, edist (ρ.normed volume z • H (a (i + 1) - z))
          (ρ.normed volume z • H (a i - z)) :=
        sum_edist_integral_le_lintegral (F := fun z x ↦ ρ.normed volume z • H (x - z))
          (fun i ↦ hint (a i)) n
    _ ≤ ∫⁻ z, ‖ρ.normed volume z‖ₑ * eVariationOn H S := by
        refine lintegral_mono_ae (hz.mono fun z hz ↦ ?_)
        simp_rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ← Finset.mul_sum]
        exact mul_le_mul_right (eVariationOn.sum_le (u := fun i ↦ a i - z)
          (fun i j hij ↦ sub_le_sub_right (ha hij) z) hz) _
    _ = eVariationOn H S := by
        rw [lintegral_mul_const'' _ ρ.continuous_normed.aemeasurable.eNorm, hmass, one_mul]

/-- **The `L¹` norm of a weak derivative is at most the pointwise variation**, taken along a set `S`
of full measure. Here `w` is the weak derivative of `-H`, tested against the translates of the
mollifiers by rational numbers only. -/
theorem lintegral_enorm_le_eVariationOn_of_mollifier [CompleteSpace E] {w H : ℝ → E}
    (ρ : ℕ → ContDiffBump (0 : ℝ)) {K : ℝ}
    (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, (ρ n).rOut ≤ K * (ρ n).rIn)
    (hw : LocallyIntegrable w)
    (h : ∀ (n : ℕ) (q : ℚ), ∫ y, (ρ n).normed volume (q - y) • w y =
      ∫ y, deriv (fun y ↦ (ρ n).normed volume (q - y)) y • H y)
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  by_cases htop : eVariationOn H S = ∞
  · exact htop ▸ le_top
  have hH := locallyIntegrable_of_eVariationOn_ne_top hS htop
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  let mollifier (n : ℕ) := (ρ n).normed volume
  have hc (n : ℕ) : ContDiff ℝ 1 (mollifier n) := (ρ n).contDiff_normed
  have hcw (n : ℕ) : Continuous (mollifier n ⋆[L, volume] w) :=
    (ρ n).hasCompactSupport_normed.continuous_convolution_left L
      (hc n).continuous hw
  have hcH (n : ℕ) : Continuous (deriv (mollifier n) ⋆[L, volume] H) :=
    (ρ n).hasCompactSupport_normed.deriv.continuous_convolution_left L
      ((hc n).continuous_deriv le_rfl) hH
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
      rw [hpt, Pi.neg_apply, eNorm_neg, ((ρ n).hasCompactSupport_normed.hasDerivAt_convolution_left
        L (hc n) hH x).deriv]
    simp_rw [hd]
    exact (lintegral_enorm_deriv_le_eVariationOn_univ _).trans
      ((ρ n).eVariationOn_normed_convolution_le hS)
  have hlim : ∀ᵐ x, Tendsto (fun n ↦ (mollifier n ⋆[L, volume] w) x) atTop (𝓝 (w x)) := by
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ hK hw
  rw [← eLpNorm_one_eq_lintegral_eNorm hw.aestronglyMeasurable]
  exact Lp.eLpNorm_le_of_ae_tendsto (f := fun n ↦ mollifier n ⋆[L, volume] w)
    (.of_forall fun n ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm (hcw n).aestronglyMeasurable]
      exact hn n)
    (fun n ↦ (hcw n).aestronglyMeasurable) hw.aestronglyMeasurable hlim

/-- The integral of the norm of the weak derivative of `-H`, tested against all compactly
supported `C¹` functions, is bounded by the variation of `H` on any set of full measure. -/
theorem lintegral_enorm_le_eVariationOn [CompleteSpace E] {w H : ℝ → E}
    (hw : LocallyIntegrable w)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ y, ψ y • w y = ∫ y, deriv ψ y • H y)
    {S : Set ℝ} (hS : ∀ᵐ x, x ∈ S) :
    ∫⁻ x, ‖w x‖ₑ ≤ eVariationOn H S := by
  let ρ := ContDiffBump.shrinking (c := (0 : ℝ)) zero_lt_two
  refine lintegral_enorm_le_eVariationOn_of_mollifier ρ
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_two)
    (.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_two n).le)
    hw (fun n q ↦ h _ ?_ ?_) hS
  · exact ((ρ n).contDiff_normed (n := 1)).comp (contDiff_const.sub contDiff_id)
  · exact (ρ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft (q : ℝ))

variable {v : ℝ → ℝ → E}

/-- The time integral `x ↦ ∫ₛᵗ v τ x dτ`, along the set of the points `x` where the integral
converges, has variation at most `V (t - s)` if almost every slice `v τ` has variation at most
`V`. -/
theorem eVariationOn_integral_slice_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) {V : ℝ≥0∞}
    (hV : ∀ᵐ τ ∂(volume.restrict (Ioi 0)), eVariationOn (v τ) univ ≤ V) :
    eVariationOn (fun x ↦ ∫ τ in Ioc s t, v τ x)
      {x | Integrable (fun τ ↦ v τ x) (volume.restrict (Ioc s t))} ≤
        V * ENNReal.ofReal (t - s) := by
  refine iSup_le ?_
  rintro ⟨n, a, ha, haS⟩
  refine (sum_edist_integral_le_lintegral (F := fun τ x ↦ v τ x) haS n).trans ?_
  have hV' : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), eVariationOn (v τ) univ ≤ V :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)) le_rfl) hV
  calc
    _ ≤ ∫⁻ _ in Ioc s t, V := lintegral_mono_ae (hV'.mono fun τ hτ ↦
        (eVariationOn.sum_le ha fun i ↦ mem_univ (a i)).trans hτ)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc]

end TauCeti
