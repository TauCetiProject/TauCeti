/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Strong local compactness of Lipschitz functions

Uniform square-integral bounds with respect to an additive Haar measure for a locally Lipschitz
function and its derivative on an open domain give a bounded sequence in the first-order Sobolev
space.
On an open set whose closure is compact and contained in that domain, a subsequence
converges strongly in `L²`, with convergence of the actual squared error integrals.

`LocallyLipschitzOn.hasWeakFDerivOn_fderiv` identifies the classical derivative as the
weak derivative. `W1p.isCompactOperator_value_restrictL` supplies local Rellich compactness,
and `IsCompactOperator.exists_subseq_tendsto` extracts the convergent subsequence.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- On a relatively compact subdomain, uniform square-integral bounds for locally Lipschitz
heights and their derivatives give strong convergence in `L²` along one subsequence, for any
additive Haar measure. -/
theorem exists_subseq_tendsto_Lp_two_of_locallyLipschitzOn_of_lintegral_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω U : Opens E} (hUc : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω)
    (u : ℕ → E → ℝ) (hu : ∀ i, LocallyLipschitzOn (Ω : Set E) (u i))
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ i, (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖u i x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (C ^ 2))
    (h₁ : ∀ i, (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖fderiv ℝ (u i) x‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (C ^ 2)) :
    ∃ (s : ℕ → ℕ) (uLim : Lp ℝ 2 (μ.restrict (U : Set E)))
      (v : ℕ → Lp ℝ 2 (μ.restrict (U : Set E))),
        StrictMono s ∧ (∀ i, v i =ᵐ[μ.restrict (U : Set E)] u (s i)) ∧
        Tendsto v atTop (𝓝 uLim) ∧
        Tendsto (fun i ↦ ∫⁻ x in (U : Set E), ENNReal.ofReal (‖u (s i) x - uLim x‖ ^ 2) ∂μ)
          atTop (𝓝 0) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hu₀ (i : ℕ) := memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    ((hu i).continuousOn.aestronglyMeasurable (μ := μ) Ω.isOpen.measurableSet) hC (h₀ i)
  have hu₁ (i : ℕ) := memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    ((measurable_fderiv ℝ (u i)).aestronglyMeasurable (μ := μ.restrict Ω)) hC (h₁ i)
  have hweak (i : ℕ) : HasWeakFDerivOn μ Ω (u i) (fderiv ℝ (u i)) :=
    (hu i).hasWeakFDerivOn_fderiv
  choose v hv₀ hv₁ using fun i ↦
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (hu₀ i).1 (hu₁ i).1 (hweak i)
  have hv (i : ℕ) : ‖v i‖ ≤ 2 * C := by
    have H := (W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq (hv₀ i) (hv₁ i)).trans
      (add_le_add (hu₀ i).2 (hu₁ i).2)
    rw [← ENNReal.ofReal_add hC hC, ← ofReal_norm] at H
    exact (by simpa only [two_mul] using (ENNReal.ofReal_le_ofReal_iff (add_nonneg hC hC)).mp H)
  let hU : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ)
  let A : W1p μ Ω 2 →L[ℝ] Lp ℝ 2 (μ.restrict U) :=
    (W1p.value (mu := μ) (Omega := U)).comp (W1p.restrictL hU)
  have hA : IsCompactOperator A := W1p.isCompactOperator_value_restrictL hUc hUΩ
  obtain ⟨w, s, hs, hlim⟩ := hA.exists_subseq_tendsto hv
  have ha (i : ℕ) : A (v (s i)) =ᵐ[μ.restrict U] u (s i) := by
    simp only [A, ContinuousLinearMap.comp_apply]
    exact (W1p.value_restrictL_ae hU (v (s i))).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) (hv₀ (s i)))
  exact ⟨s, w, fun i ↦ A (v (s i)), hs, ha, hlim,
    tendsto_lintegral_norm_sub_sq_of_tendsto_Lp_two ha hlim⟩

end TauCeti
