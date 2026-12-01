/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.DensityEstimates
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Squared tilt at the reduced boundary

At a reduced point `x` the mean deviation of the outer normal converges to zero.
Projection of its unit normal onto the normal hyperplane at another point is bounded in
squared norm by the deviation of the two normals. The same tilt vanishes when divided by
the codimension-one power of the radius, using the upper density estimate.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem enorm_starProjection_orthogonal_span_singleton_sq_le [CompleteSpace E]
    {v : E} (hv : ‖v‖ ≤ 1) (w : E) :
    ‖((ℝ ∙ w)ᗮ).starProjection v‖ₑ ^ 2 ≤ ‖w - v‖ₑ := by
  let P := (ℝ ∙ w)ᗮ
  have hw : P.starProjection w = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff P).mpr
      ((ℝ ∙ w).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self w))
  have h₁ : ‖P.starProjection v‖ ≤ 1 := (P.norm_starProjection_apply_le v).trans hv
  have h₂ : ‖P.starProjection v‖ ≤ ‖w - v‖ := by
    simpa only [map_sub, hw, zero_sub, norm_neg] using P.norm_starProjection_apply_le (w - v)
  change ‖P.starProjection v‖ₑ ^ 2 ≤ ‖w - v‖ₑ
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖P.starProjection v‖ ^ 2 = ‖P.starProjection v‖ * ‖P.starProjection v‖ := pow_two _
    _ ≤ ‖P.starProjection v‖ * 1 := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
    _ ≤ ‖w - v‖ := by simpa only [mul_one] using h₂

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Opens E} {A : Set E} {x : E}

/-- The mean squared projection of the normal at a reduced point onto nearby normal
hyperplanes tends to zero. -/
theorem tendsto_setLIntegral_enorm_outerNormal_projection_sq_div
    (hx : x ∈ reducedBoundary μ Ω A) :
    Tendsto (fun ρ =>
      (∫⁻ y : Ω in ((↑) : Ω → E) ⁻¹' closedBall x ρ,
        ‖((ℝ ∙ outerNormal μ Ω A y)ᗮ).starProjection (outerNormal μ Ω A x)‖ₑ ^ 2
          ∂variationMeasure μ Ω (A.indicator 1)) /
        variationMeasure μ Ω (A.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x ρ))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setLIntegral_enorm_outerNormal_sub_div hx) (.of_forall fun _ ↦ zero_le) ?_
  exact .of_forall fun ρ ↦ ENNReal.div_le_div_right (lintegral_mono fun (y : Ω) ↦
    enorm_starProjection_orthogonal_span_singleton_sq_le
      (norm_outerNormal hx).le (outerNormal μ Ω A y)) _

/-- At every reduced point, the squared normal-projection integral over the closed ball
is little-o of the codimension-one power of its radius. -/
theorem tendsto_setLIntegral_enorm_outerNormal_projection_sq_div_pow [μ.IsAddHaarMeasure]
    (hx : x ∈ reducedBoundary μ Ω A) :
    Tendsto (fun ρ =>
      (∫⁻ y : Ω in ((↑) : Ω → E) ⁻¹' closedBall x ρ,
        ‖((ℝ ∙ outerNormal μ Ω A y)ᗮ).starProjection (outerNormal μ Ω A x)‖ₑ ^ 2
          ∂variationMeasure μ Ω (A.indicator 1)) /
        ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)))
      (𝓝[>] 0) (𝓝 0) := by
  let lam := variationMeasure μ Ω (A.indicator 1)
  let B (ρ : ℝ) := ((↑) : Ω → E) ⁻¹' closedBall x ρ
  let T (ρ : ℝ) := ∫⁻ y : Ω in B ρ,
    ‖((ℝ ∙ outerNormal μ Ω A y)ᗮ).starProjection (outerNormal μ Ω A x)‖ₑ ^ 2 ∂lam
  let D (ρ : ℝ) := ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1))
  let C := (2 : ℝ≥0∞) * ENNReal.ofReal (Module.finrank ℝ E * μ.real (ball 0 1))
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hmean : Tendsto (fun ρ ↦ T ρ / lam (B ρ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_setLIntegral_enorm_outerNormal_projection_sq_div hx
  have hupper : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), lam (B ρ) ≤ C * D ρ := by
    filter_upwards [eventually_variationMeasure_closedBall_le hx (t := 2) (by norm_num)]
      with ρ hρ
    rw [show (Module.finrank ℝ E : ℝ) * ρ ^ (Module.finrank ℝ E - 1) * μ.real (ball 0 1) =
      (Module.finrank ℝ E * μ.real (ball 0 1)) * ρ ^ (Module.finrank ℝ E - 1) by ring,
      ENNReal.ofReal_mul (by positivity)] at hρ
    simpa only [C, D, B, lam, mul_assoc, ENNReal.coe_ofNat] using hρ
  have hlim : Tendsto (fun ρ ↦ T ρ / lam (B ρ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hmean (Or.inr hC)
  change Tendsto (fun ρ ↦ T ρ / D ρ) (𝓝[>] 0) (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hupper, self_mem_nhdsWithin] with ρ hρ (hρ₀ : 0 < ρ)
  have hfin : lam (B ρ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hρ
  have hne : lam (B ρ) ≠ 0 := variationMeasure_preimage_closedBall_ne_zero hx hρ₀
  calc
    T ρ / D ρ = (T ρ / lam (B ρ) * lam (B ρ)) / D ρ := by
      rw [ENNReal.div_mul_cancel hne hfin]
    _ = T ρ / lam (B ρ) * (lam (B ρ) / D ρ) := by simp only [div_eq_mul_inv, mul_assoc]
    _ ≤ T ρ / lam (B ρ) * C := by
      gcongr
      exact ENNReal.div_le_of_le_mul hρ

end TauCeti
