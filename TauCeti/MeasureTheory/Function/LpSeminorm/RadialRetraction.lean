/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction.Measurable
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Radial retraction at a random radius

Radially retracting a random vector to a nonnegative measurable radius preserves membership
in Lᵖ. If two families converge in Lᵖ to limits whose norms are ordered, retracting the
second family to the norm of the first changes it by an Lᵖ error tending to zero.
This permits norm constraints at a limiting time to be imposed at finite cutoffs.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}

/-- Retraction to a nonnegative random radius preserves Lᵖ membership. -/
theorem MemLp.radialRetraction {r : Ω → ℝ} {g : Ω → E} (hg : MemLp g p μ)
    (hr : AEStronglyMeasurable r μ) (hr₀ : ∀ᵐ ω ∂μ, 0 ≤ r ω) :
    MemLp (fun ω ↦ TauCeti.radialRetraction (r ω) (g ω)) p μ := by
  refine hg.norm.mono' (hr.radialRetraction hg.aestronglyMeasurable) ?_
  filter_upwards [hr₀] with ω hω
  exact TauCeti.norm_radialRetraction_le_norm hω _

end MeasureTheory

namespace TauCeti

variable {Ω E F : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] {p : ℝ≥0∞}

/-- If the limiting norms are ordered, the Lᵖ clipping error is bounded by the sum of
the two Lᵖ approximation errors. The vectors may take values in different spaces. -/
theorem eLpNorm_sub_radialRetraction_norm_le {f u : Ω → F} {g v : Ω → E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hvu : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ ‖u ω‖) (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ g ω - radialRetraction ‖f ω‖ (g ω)) p μ ≤
      eLpNorm (g - v) p μ + eLpNorm (f - u) p μ := by
  by_cases hgv : AEStronglyMeasurable (g - v) μ
  · by_cases hfu : AEStronglyMeasurable (f - u) μ
    · have hg : AEStronglyMeasurable g μ := by
        simpa only [sub_add_cancel] using hgv.add hv
      have hf : AEStronglyMeasurable f μ := by
        simpa only [sub_add_cancel] using hfu.add hu
      calc
        _ ≤ eLpNorm (fun ω ↦ ‖g ω - v ω‖ + ‖f ω - u ω‖) p μ := by
          apply eLpNorm_mono_ae_real (hg.sub (hf.norm.radialRetraction hg))
          filter_upwards [hvu] with ω hω
          simp only [Pi.sub_apply]
          rw [norm_sub_radialRetraction (norm_nonneg _)]
          exact max_le (by
            have := norm_sub_norm_le (g ω) (v ω)
            have := norm_sub_norm_le (u ω) (f ω)
            rw [norm_sub_rev (u ω)] at this
            linarith) (by positivity)
        _ ≤ eLpNorm (fun ω ↦ ‖g ω - v ω‖) p μ +
            eLpNorm (fun ω ↦ ‖f ω - u ω‖) p μ := eLpNorm_add_le hp
        _ = _ := by
          rw [eLpNorm_norm (fun ω ↦ g ω - v ω) (hg.sub hv),
            eLpNorm_norm (fun ω ↦ f ω - u ω) (hf.sub hu)]
          simp only [Pi.sub_def]
    · simp [eLpNorm_of_not_aestronglyMeasurable hfu]
  · simp [eLpNorm_of_not_aestronglyMeasurable hgv]

/-- Convergent Lᵖ approximations to vectors with ordered limiting norms have vanishing
radial clipping error, for every exponent at least one, including infinity. -/
theorem tendsto_eLpNorm_sub_radialRetraction_norm {ι : Type*} {l : Filter ι}
    {f : ι → Ω → F} {g : ι → Ω → E} {u : Ω → F} {v : Ω → E}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hvu : ∀ᵐ ω ∂μ, ‖v ω‖ ≤ ‖u ω‖) (hp : 1 ≤ p)
    (hflim : Tendsto (fun i ↦ eLpNorm (f i - u) p μ) l (𝓝 0))
    (hglim : Tendsto (fun i ↦ eLpNorm (g i - v) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun ω ↦ g i ω - radialRetraction ‖f i ω‖ (g i ω)) p μ)
      l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hglim.add hflim) (fun _ ↦ bot_le)
  exact fun i ↦ eLpNorm_sub_radialRetraction_norm_le hu hv hvu hp

end TauCeti
