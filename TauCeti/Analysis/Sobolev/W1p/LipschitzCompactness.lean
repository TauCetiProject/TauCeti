/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Strong local compactness of Lipschitz functions

Uniform square-integral bounds for a function and its derivative give a bounded
sequence in the native first-order Sobolev space. Local Rellich compactness
then yields strong convergence of the actual functions on a smaller open set.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

private theorem memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (C ^ 2)) :
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have hs : eLpNorm f 2 μ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
    rw [eLpNorm_two_sq_eq_lintegral hf, ← ENNReal.ofReal_pow hC]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h
  have he : eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_le_rpow_iff (by norm_num)] at hs
    exact hs
  exact ⟨memLp_iff.mpr (he.trans_lt ENNReal.ofReal_lt_top), he⟩

/-- On a relatively compact subdomain, uniformly bounded squared value and derivative
integrals of Lipschitz heights give strong convergence in `L²` along one subsequence. -/
theorem exists_subseq_tendsto_Lp_two_of_lipschitz_sqEnergy_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω U : Opens E} (hUc : IsCompact (closure (U : Set E)))
    (hUΩ : closure (U : Set E) ⊆ Ω)
    (u : ℕ → E → ℝ) (L : ℕ → ℝ≥0) (hu : ∀ i, LipschitzWith (L i) (u i))
    {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ i, (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖u i x‖ ^ 2)) ≤
      ENNReal.ofReal (C ^ 2))
    (h₁ : ∀ i, (∫⁻ x in (Ω : Set E), ENNReal.ofReal (‖fderiv ℝ (u i) x‖ ^ 2)) ≤
      ENNReal.ofReal (C ^ 2)) :
    ∃ (s : ℕ → ℕ) (uLim : Lp ℝ 2 (volume.restrict (U : Set E)))
      (v : ℕ → Lp ℝ 2 (volume.restrict (U : Set E))),
        StrictMono s ∧ (∀ i, v i =ᵐ[volume.restrict (U : Set E)] u (s i)) ∧
        Tendsto v atTop (𝓝 uLim) ∧
        Tendsto (fun i ↦ ∫⁻ x in (U : Set E), ENNReal.ofReal (‖u (s i) x - uLim x‖ ^ 2))
          atTop (𝓝 0) := by
  let μ : Measure E := volume
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hu₀ (i : ℕ) := memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    ((hu i).continuous.aestronglyMeasurable (μ := μ.restrict Ω)) hC (h₀ i)
  have hu₁ (i : ℕ) := memLp_two_and_eLpNorm_le_of_lintegral_sq_le
    ((measurable_fderiv ℝ (u i)).aestronglyMeasurable (μ := μ.restrict Ω)) hC (h₁ i)
  have hweak (i : ℕ) : HasWeakFDerivOn μ Ω (u i) (fderiv ℝ (u i)) :=
    (hu i).locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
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
  have ha (i : ℕ) : A (v (s i)) =ᵐ[μ.restrict U] u (s i) :=
    (W1p.value_restrictL_ae hU (v (s i))).trans
      ((hv₀ (s i)).filter_mono (ae_mono (Measure.restrict_mono_set μ hU)))
  refine ⟨s, w, fun i ↦ A (v (s i)), hs, ha, hlim, ?_⟩
  have he (i : ℕ) : (∫⁻ x in (U : Set E), ENNReal.ofReal (‖u (s i) x - w x‖ ^ 2)) =
      ENNReal.ofReal (‖A (v (s i)) - w‖ ^ 2) := by
    have heq : (fun x ↦ u (s i) x - w x) =ᵐ[μ.restrict U]
        (A (v (s i)) - w : Lp ℝ 2 (μ.restrict U)) := by
      exact ((ha i).symm.sub Filter.EventuallyEq.rfl).trans
        (Lp.coeFn_sub (A (v (s i))) w).symm
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.eNorm_def,
      eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable (A (v (s i)) - w))]
    exact lintegral_congr_ae (heq.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  simp_rw [he]
  have hnorm : Tendsto (fun i ↦ ‖A (v (s i)) - w‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hw : Tendsto (fun _ : ℕ ↦ w) atTop (𝓝 w) := tendsto_const_nhds
    simpa using (hlim.sub hw).norm.pow 2
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp hnorm

end TauCeti
