/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Fatou bounds for pointwise lower limits

A nonnegative measurable function dominated almost everywhere by the lower limit of a sequence
has `Lᵖ` seminorm at most the lower limit of the sequence's seminorms. This includes `p = ∞`
and applies when a maximal function is bounded by the lower limit of truncated maximal functions,
even though the truncated maximal functions themselves need not converge.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Fatou's inequality with domination.** If `H ≤ liminf h n` almost everywhere, then its
`Lᵖ` seminorm is at most `liminf ‖h n‖_p`, including at `p = ∞`. -/
theorem eLpNorm_le_liminf_of_ae_le_liminf {p : ℝ≥0∞} {h : ℕ → Ω → ℝ≥0∞} {H : Ω → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hH : AEMeasurable H μ)
    (hle : ∀ᵐ ω ∂μ, H ω ≤ liminf (fun n ↦ h n ω) atTop) :
    eLpNorm H p μ ≤ liminf (fun n ↦ eLpNorm (h n) p μ) atTop := by
  simp_rw [liminf_eq_iSup_iInf_of_nat] at hle ⊢
  refine (eLpNorm_mono_eNorm_ae (g := fun ω ↦ ⨆ n, ⨅ k ≥ n, h k ω)
    hH.aestronglyMeasurable (by
      simpa only [eNorm_eq_self] using hle)).trans ?_
  rw [eLpNorm_iSup_eq_iSup_eLpNorm
    (fun n ↦ .iInf fun k ↦ .iInf fun _ ↦ hh k) (ae_of_all _ fun ω a b hab ↦ ?_)]
  · refine iSup_le fun n ↦ le_iSup_of_le n (le_iInf fun k ↦ le_iInf fun hnk ↦ ?_)
    exact eLpNorm_mono_eNorm_ae (AEMeasurable.iInf fun k ↦ .iInf fun _ ↦ hh k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simpa only [eNorm_eq_self] using iInf_le_of_le k (iInf_le_of_le hnk le_rfl))
  · exact le_iInf fun k ↦ le_iInf fun hbk ↦
      iInf_le_of_le k (iInf_le_of_le (hab.trans hbk) le_rfl)

end MeasureTheory
