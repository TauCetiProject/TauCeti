/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Frullani's integral for a cutoff

Let `g : ℝ → ℝ` be continuous, equal to one near `0` and to zero near `∞`. For `r > 0` the
integrand `ρ⁻¹ (g ρ - g (r ρ))` vanishes near `0` and near `∞`, so it is integrable on `(0, ∞)`, and
Mathlib's `Frullani.integral_Ioi_eq` evaluates its integral as `log r`. This is the logarithm in the
scaling of a cutoff function, which appears when a distribution is renormalized by a cutoff.

## Main results

* `TauCeti.integral_Ioi_inv_mul_sub_comp_mul_eq_log`: `∫₀^∞ (g ρ - g (r ρ)) dρ / ρ = log r`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- **Frullani's integral for a cutoff.** If `g : ℝ → ℝ` is continuous, equal to one near `0` and
zero near `∞`, then `∫₀^∞ (g ρ - g (r ρ)) dρ / ρ = log r` for `r > 0`. -/
theorem integral_Ioi_inv_mul_sub_comp_mul_eq_log {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ᶠ ρ in 𝓝 0, g ρ = 1) (hg1 : ∀ᶠ ρ in atTop, g ρ = 0) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in Ioi 0, ρ⁻¹ * (g ρ - g (r * ρ)) = Real.log r := by
  have hint : IntegrableOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Ioi 0) := by
    have hr0 : Tendsto (fun ρ ↦ r * ρ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul r).tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg0.and (hr0.eventually hg0))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hg1.and
      ((tendsto_id.const_mul_atTop hr).eventually hg1))
    -- The integrand is supported in `[δ, R]`.
    have hc : ContinuousOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Icc δ R) :=
      (continuousOn_inv₀.mono fun ρ (hρ : ρ ∈ Icc δ R) ↦ (hδ.trans_le hρ.1).ne').mul (by fun_prop)
    refine hc.integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi
      fun ρ (hρ : ρ ∈ Ioi 0 \ Icc δ R) ↦ ?_
    rcases lt_or_ge ρ δ with h | h
    · have h' := hball ρ (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg (mem_Ioi.1 hρ.1).le]
        exact h)
      rw [h'.1, h'.2, sub_self, mul_zero]
    · have h' := hR ρ (not_lt.1 fun hlt ↦ hρ.2 ⟨h, hlt.le⟩)
      simp only [id] at h'
      rw [h'.1, h'.2, sub_self, mul_zero]
  have h := Frullani.integral_Ioi_eq (f := g) (a := 1) (b := r) (L := 1) (R := 0)
    (hg.locallyIntegrable.locallyIntegrableOn _) one_pos hr
    ((tendsto_const_nhds.congr' (hg0.mono fun _ h ↦ h.symm)).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hg1.mono fun _ h ↦ h.symm)) (by simpa using hint)
  simpa using h

end TauCeti
