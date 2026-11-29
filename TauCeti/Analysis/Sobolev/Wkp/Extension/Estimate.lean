/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Extension

/-!
# The graph norm of extension by zero across an artificial boundary

When a Sobolev function vanishes off a closed set, extension across the part of the boundary
away from that set preserves the graph norm. Localizing the extension to any open set that
avoids the supported part of the boundary can only decrease the norm.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] in
private theorem norm_lp_le_of_ae_eq_indicator {F : Type*} [NormedAddCommGroup F]
    {u : Lp F p (μ.restrict Ω)} {w : Lp F p (μ.restrict V)}
    (hw : (w : E → F) =ᵐ[μ.restrict V] (Ω : Set E).indicator u) :
    ‖w‖ ≤ ‖u‖ := by
  rw [Lp.norm_def w, Lp.norm_def u, eLpNorm_congr_ae hw,
    eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict Ω.isOpen.measurableSet]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))

omit [FiniteDimensional ℝ E] in
private theorem norm_one_le_of_value_gradient_ae_eq_indicator {u : W1p μ Ω p} {w : W1p μ V p}
    (hw : W1p.value w =ᵐ[μ.restrict V] (Ω : Set E).indicator (W1p.value u))
    (hg : W1p.gradient w =ᵐ[μ.restrict V] (Ω : Set E).indicator (W1p.gradient u)) :
    ‖w‖ ≤ ‖u‖ := by
  change ‖(w : Sobolev1JetLp μ V p)‖ ≤ ‖(u : Sobolev1JetLp μ Ω p)‖
  apply norm_lp_le_of_ae_eq_indicator
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient w, hw, hg,
    ae_restrict_of_ae ((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (W1p.coe_ae_eq_toLp_value_gradient u))] with x hjet hval hgrad hu
  rw [hjet, hval, hgrad]
  by_cases hx : x ∈ (Ω : Set E)
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, hu hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

/-- Extension by zero, restricted to an open set that crosses the boundary only off the
closed support, does not increase the Sobolev graph norm. The estimate holds also for
`p = ∞` and for open sets that intersect without either containing the other. -/
theorem norm_le_of_value_ae_eq_indicator_of_isClosed (hK : IsClosed K)
    (hKV : (V : Set E) ∩ K ⊆ Ω) (k : ℕ) {u : Wkp μ Ω p k} {w : Wkp μ V p k}
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → value k u x = 0)
    (hw : value k w =ᵐ[μ.restrict V] (Ω : Set E).indicator (value k u)) :
    ‖w‖ ≤ ‖u‖ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [value_zero u, value_zero w] at hw
    exact norm_lp_le_of_ae_eq_indicator hw
  | one =>
    have hgrad := iteratedGradient_ae_eq_indicator_of_isClosed hK hKV 0 hu hw
    rw [iteratedGradient_zero u, iteratedGradient_zero w] at hgrad
    rw [value_one u, value_one w] at hw
    exact norm_one_le_of_value_gradient_ae_eq_indicator hw hgrad
  | more k _ ih =>
    have hgrad := norm_lp_le_of_ae_eq_indicator
      (iteratedGradient_ae_eq_indicator_of_isClosed hK hKV (k + 1) hu hw)
    have hlow : ‖lowerOrder (k + 1) w‖ ≤ ‖lowerOrder (k + 1) u‖ :=
      ih (u := lowerOrder (k + 1) u) (w := lowerOrder (k + 1) w)
        (by rwa [← value_succ]) (by rwa [← value_succ, ← value_succ])
    have hsq : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k w,
        norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hlow 2)
        (pow_le_pow_left₀ (norm_nonneg _) hgrad 2)
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- If the target domain contains the source, extension by zero across the artificial boundary
preserves the full Sobolev norm. No vanishing condition on the part of the boundary that
remains outside the target is needed. -/
theorem norm_eq_of_value_ae_eq_indicator_of_isClosed (hΩV : Ω ≤ V) (hK : IsClosed K)
    (hKV : (V : Set E) ∩ K ⊆ Ω) (k : ℕ) {u : Wkp μ Ω p k} {w : Wkp μ V p k}
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → value k u x = 0)
    (hw : value k w =ᵐ[μ.restrict V] (Ω : Set E).indicator (value k u)) :
    ‖w‖ = ‖u‖ := by
  refine le_antisymm (norm_le_of_value_ae_eq_indicator_of_isClosed hK hKV k hu hw) ?_
  have hres : restrictL hΩV k w = u := by
    refine ext k (Lp.ext ?_)
    filter_upwards [value_restrictL_ae hΩV k w,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hw,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h₁ h₂ hx
    rw [h₁, h₂, indicator_of_mem hx]
  rw [← hres]
  exact norm_restrictL_le hΩV k w

/-- A Sobolev function supported away from the boundary crossed into a larger open set has
an extension by zero of the same Sobolev norm. -/
theorem exists_value_ae_eq_indicator_and_norm_eq_of_isClosed (hΩV : Ω ≤ V) (hK : IsClosed K)
    (hKV : (V : Set E) ∩ K ⊆ Ω) (k : ℕ) (u : Wkp μ Ω p k)
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → value k u x = 0) :
    ∃ w : Wkp μ V p k,
      value k w =ᵐ[μ.restrict V] (Ω : Set E).indicator (value k u) ∧ ‖w‖ = ‖u‖ := by
  obtain ⟨w, hw⟩ := exists_value_ae_eq_indicator_of_isClosed hK hKV k u hu
  exact ⟨w, hw, norm_eq_of_value_ae_eq_indicator_of_isClosed hΩV hK hKV k hu hw⟩

end TauCeti.Wkp
