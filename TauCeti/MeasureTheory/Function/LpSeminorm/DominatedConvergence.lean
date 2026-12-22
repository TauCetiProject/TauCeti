/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Dominated convergence for `Lᵖ` seminorms of `[0, ∞]`-valued functions

For a finite exponent `p`, if functions `e t : Ω → ℝ≥0∞` are dominated almost everywhere by a fixed
function `G` with `eLpNorm G p μ < ∞` and converge almost everywhere to `g` along a countably
generated filter, then their `Lᵖ` seminorms converge to that of `g`
(`TauCeti.tendsto_eLpNorm_of_ae_tendsto`). This is the `ℝ≥0∞`-valued companion of
`TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto`, which needs a group as codomain to form the
differences `f n - g`; here the seminorms themselves converge, as for maximal functions.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {Ω κ : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ≥0∞}

/-- **Dominated convergence for nonnegative functions in `Lᵖ`.** For a finite exponent, functions
dominated by a fixed function of finite `Lᵖ` seminorm that converge almost everywhere have
converging `Lᵖ` seminorms. -/
theorem tendsto_eLpNorm_of_ae_tendsto {l : Filter κ}
    [l.IsCountablyGenerated] (hp : p ≠ ∞) {e : κ → Ω → ℝ≥0∞} {g G : Ω → ℝ≥0∞}
    (he : ∀ t, AEMeasurable (e t) μ) (hG : eLpNorm G p μ < ∞)
    (hle : ∀ t, ∀ᵐ ω ∂μ, e t ω ≤ G ω) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ e t ω) l (𝓝 (g ω))) :
    Tendsto (fun t ↦ eLpNorm (e t) p μ) l (𝓝 (eLpNorm g p μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hg : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae l he hlim
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hg.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun t ↦
      (eLpNorm_exponent_zero (he t).aestronglyMeasurable).symm
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg.aestronglyMeasurable]
  refine Tendsto.congr (fun t ↦
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (he t).aestronglyMeasurable).symm) ?_
  refine Tendsto.ennrpow_const (1 / p.toReal) ?_
  exact tendsto_lintegral_filter_of_dominated_convergence' (fun ω ↦ G ω ^ p.toReal)
    (.of_forall fun t ↦ (he t).eNorm.pow_const _)
    (.of_forall fun t ↦ (hle t).mono fun _ hω ↦ ENNReal.rpow_le_rpow hω hr.le)
    (by simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hG).ne)
    (hlim.mono fun ω hω ↦ hω.eNorm.ennrpow_const p.toReal)

end TauCeti
