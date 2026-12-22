/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Restrictions of `Lᵖ` classes and tightness

The restriction `LpToLpRestrictCLM` of an `Lᵖ` class `g` to a set `s` has norm the `Lᵖ` seminorm
of `g` on `s` (`MeasureTheory.Lp.norm_LpToLpRestrictCLM_eq`); restriction does not increase
the norm (`MeasureTheory.norm_Lp_toLp_restrict_le`). In `L²` its squared norm is `∫_s ‖g‖²`,
and the norm of `g` is at most the sum of the norms of its restrictions to `s` and to `sᶜ`.

For functions of a parameter `t` with values in `Lᵖ`, these give a criterion for convergence in
`L²(τ; L²)` that is used in compactness arguments on unbounded domains, where compactness is only
available on balls. The restrictions of a fixed `g ∈ L^q(τ; Lᵖ)` to the complements of balls tend
to zero (`TauCeti.tendsto_eLpNorm_LpToLpRestrictCLM_compl_ball`). So if `gₙ → g₀` in
`L²(τ; L²(B))` on every ball `B` and the tails `∫_{Bᶜ} ‖gₙ‖²` are uniformly small, then `gₙ → g₀`
in `L²(τ; L²)` (`TauCeti.tendsto_eLpNorm_sub_of_forall_tendsto_restrict`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α F 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [NormedRing 𝕜]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The norm of the restriction of `g ∈ Lᵖ` to `s` is the `Lᵖ` seminorm of `g` on `s`. -/
theorem norm_LpToLpRestrictCLM_eq (s : Set α) (g : Lp F p μ) :
    ‖LpToLpRestrictCLM α F 𝕜 μ p s g‖ = (eLpNorm g p (μ.restrict s)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s g)]

/-- The squared norm of the restriction of `g ∈ L²` to `s` is `∫_s ‖g‖²`. -/
theorem norm_LpToLpRestrictCLM_sq (s : Set α) (g : Lp F 2 μ) :
    ‖LpToLpRestrictCLM α F 𝕜 μ 2 s g‖ ^ 2 = ∫ x in s, ‖g x‖ ^ 2 ∂μ :=
  Lp.norm_sq_eq_integral_of_ae_eq (LpToLpRestrictCLM_coeFn 𝕜 s g)

/-- The norm of `g ∈ L²` is at most the sum of the norms of its restrictions to `s` and to
`sᶜ`. -/
theorem norm_le_norm_LpToLpRestrictCLM_add_norm_LpToLpRestrictCLM_compl {s : Set α}
    (hs : MeasurableSet s) (g : Lp F 2 μ) :
    ‖g‖ ≤ ‖LpToLpRestrictCLM α F 𝕜 μ 2 s g‖ + ‖LpToLpRestrictCLM α F 𝕜 μ 2 sᶜ g‖ := by
  have h := integral_add_compl hs ((Lp.memLp g).integrable_norm_pow two_ne_zero)
  rw [← norm_LpToLpRestrictCLM_sq (𝕜 := 𝕜), ← norm_LpToLpRestrictCLM_sq (𝕜 := 𝕜),
    Lp.integral_norm_sq_eq_norm_sq] at h
  nlinarith [norm_nonneg g, norm_nonneg (LpToLpRestrictCLM α F 𝕜 μ 2 s g),
    norm_nonneg (LpToLpRestrictCLM α F 𝕜 μ 2 sᶜ g)]

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

variable {α F 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [NormedRing 𝕜]
  [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {T : Type*} [MeasurableSpace T] {τ : Measure T}

/-- **The spatial tail of a fixed function vanishes.** For finite exponents `p` and `q` and
`g ∈ L^q(τ; Lᵖ(μ; F))`, the restrictions of `g` to the complements of the balls `B(x₀, R)` tend to
zero in `L^q(τ; Lᵖ(μ; F))` as `R → ∞`. -/
theorem tendsto_eLpNorm_LpToLpRestrictCLM_compl_ball [PseudoMetricSpace α] [OpensMeasurableSpace α]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hq : q ≠ ∞) {g : T → Lp F p μ} (hg : MemLp g q τ)
    (x₀ : α) :
    Tendsto (fun R : ℝ ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM α F 𝕜 μ p (Metric.ball x₀ R)ᶜ (g t)) q τ) atTop (𝓝 0) := by
  have hm (R : ℝ) : AEStronglyMeasurable (fun t ↦
      LpToLpRestrictCLM α F 𝕜 μ p (Metric.ball x₀ R)ᶜ (g t)) τ :=
    (LpToLpRestrictCLM α F 𝕜 μ p _).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hb (R : ℝ) (t : T) :
      ‖‖LpToLpRestrictCLM α F 𝕜 μ p (Metric.ball x₀ R)ᶜ (g t)‖‖ₑ ≤ ‖g t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_norm]
    exact ENNReal.ofReal_le_ofReal (norm_Lp_toLp_restrict_le _ _)
  have hlim (t : T) : Tendsto (fun R : ℝ ↦
      ‖LpToLpRestrictCLM α F 𝕜 μ p (Metric.ball x₀ R)ᶜ (g t)‖) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_restrict_compl_ball hp (Lp.memLp (g t)) x₀)
    rw [ENNReal.toReal_zero] at h
    exact h.congr fun R ↦ (Lp.norm_LpToLpRestrictCLM_eq _ _).symm
  have h := tendsto_eLpNorm_sub_of_ae_tendsto (l := atTop) (C := 1) hq
    (f := fun R t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ p (Metric.ball x₀ R)ᶜ (g t)‖) (g := 0)
    (.of_forall fun R ↦ (hm R).norm) hg (.of_forall fun R ↦ .of_forall fun t ↦ by
      simpa using hb R t) (.of_forall hlim)
  refine h.congr fun R ↦ ?_
  rw [sub_zero]
  exact eLpNorm_norm _ (hm R)

/-- For a finite measure `τ` and `η > 0`, there is `δ > 0` with `τ(T)^{1/2} √δ ≤ η`. -/
private theorem exists_rpow_mul_ofReal_sqrt_le (τ : Measure T) [IsFiniteMeasure τ] {η : ℝ≥0∞}
    (hη : 0 < η) :
    ∃ δ : ℝ, τ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal √δ ≤ η ∧ δ ∈ Ioi 0 := by
  have hc : Tendsto (fun δ : ℝ ↦ τ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal √δ) (𝓝 0)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := τ univ ^ (2 : ℝ≥0∞).toReal⁻¹)
      (ENNReal.tendsto_ofReal (Real.continuous_sqrt.tendsto 0))
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (measure_ne_top τ univ)))
    simpa using h
  exact (((hc.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds hη)).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists

/-- **Local convergence and uniform tightness give global convergence.** Let `gₙ, g₀` be functions
on a finite measure space with values in `L²(μ; F)`, `g₀ ∈ L²(τ; L²(μ; F))`. If `gₙ → g₀` in
`L²(τ; L²(B(x₀, R); F))` for every radius `R`, and the tails `∫_{d(x, x₀) ≥ R} ‖gₙ‖²` are at most
any `ε > 0` almost everywhere, uniformly in `n`, for every large enough `R`, then `gₙ → g₀` in
`L²(τ; L²(μ; F))`. -/
theorem tendsto_eLpNorm_sub_of_forall_tendsto_restrict [PseudoMetricSpace α]
    [OpensMeasurableSpace α] [IsFiniteMeasure τ] {g : ℕ → T → Lp F 2 μ} {g₀ : T → Lp F 2 μ}
    (hg : ∀ n, AEStronglyMeasurable (g n) τ) (hg₀ : MemLp g₀ 2 τ) (x₀ : α)
    (hloc : ∀ R : ℝ, Tendsto (fun n ↦ eLpNorm (fun t ↦
      LpToLpRestrictCLM α F 𝕜 μ 2 (Metric.ball x₀ R) (g n t - g₀ t)) 2 τ) atTop (𝓝 0))
    (htight : ∀ ε > 0, ∀ᶠ R in atTop, ∀ n, ∀ᵐ t ∂τ,
      ∫ x in (Metric.ball x₀ R)ᶜ, ‖g n t x‖ ^ 2 ∂μ ≤ ε) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ g n t - g₀ t) 2 τ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  -- A level `δ > 0` of tightness whose contribution `τ(T)^{1/2} √δ` is at most `η / 3`.
  obtain ⟨δ, hδη, hδ⟩ := exists_rpow_mul_ofReal_sqrt_le τ hη3
  -- A radius `R` beyond which the tails of every `gₙ` are at most `δ` and the tail of `g₀` is at
  -- most `η / 3`.
  obtain ⟨R, hRg, hR₀⟩ := ((htight δ hδ).and
    ((tendsto_eLpNorm_LpToLpRestrictCLM_compl_ball (𝕜 := 𝕜) ENNReal.ofNat_ne_top
      ENNReal.ofNat_ne_top hg₀ x₀).eventually (eventually_le_nhds hη3))).exists
  filter_upwards [(hloc R).eventually (eventually_le_nhds hη3)] with n hn
  set B := Metric.ball x₀ R
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hm₁ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM α F 𝕜 μ 2 B (g n t - g₀ t)) τ :=
    (LpToLpRestrictCLM α F 𝕜 μ 2 B).continuous.comp_aestronglyMeasurable
      ((hg n).sub hg₀.aestronglyMeasurable)
  have hm₂ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g n t)) τ :=
    (LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ).continuous.comp_aestronglyMeasurable (hg n)
  have hm₃ : AEStronglyMeasurable (fun t ↦ LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g₀ t)) τ :=
    (LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ).continuous.comp_aestronglyMeasurable
      hg₀.aestronglyMeasurable
  calc eLpNorm (fun t ↦ g n t - g₀ t) 2 τ
      ≤ eLpNorm ((fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 B (g n t - g₀ t)‖) +
          (fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g n t)‖) +
          fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g₀ t)‖) 2 τ := by
        refine eLpNorm_mono_real ((hg n).sub hg₀.aestronglyMeasurable) fun t ↦ ?_
        simp only [Pi.add_apply]
        refine (Lp.norm_le_norm_LpToLpRestrictCLM_add_norm_LpToLpRestrictCLM_compl (𝕜 := 𝕜) hB
          _).trans ?_
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        rw [map_sub (LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ)]
        exact norm_sub_le _ _
    _ ≤ eLpNorm (fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 B (g n t - g₀ t)‖) 2 τ +
          eLpNorm (fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g n t)‖) 2 τ +
          eLpNorm (fun t ↦ ‖LpToLpRestrictCLM α F 𝕜 μ 2 Bᶜ (g₀ t)‖) 2 τ :=
        (eLpNorm_add_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    _ ≤ η / 3 + η / 3 + η / 3 := by
        refine add_le_add (add_le_add ((eLpNorm_norm _ hm₁).le.trans hn) ?_)
          ((eLpNorm_norm _ hm₃).le.trans hR₀)
        refine (eLpNorm_le_of_ae_bound hm₂.norm ?_).trans hδη
        filter_upwards [hRg n] with t ht
        rw [norm_norm]
        simpa only [abs_norm] using
          Real.abs_le_sqrt ((Lp.norm_LpToLpRestrictCLM_sq _ _).trans_le ht)
    _ = η := ENNReal.add_thirds η

end TauCeti
