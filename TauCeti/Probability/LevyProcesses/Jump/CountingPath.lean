/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Jump.Measure
public import TauCeti.Probability.Process.SimpleCountingPath
import TauCeti.MeasureTheory.Measure.Count.Enumeration

/-!
# The jump measure of a simple counting path

A simple counting path `ℝ≥0 → ℕ` jumps by exactly `1` at each of its discontinuities. So at an
outcome where a process has a simple counting path, its jump measure is the sum of the unit masses
at the points `(τ, 1)`, over the discontinuities `τ` of the path
(`TauCeti.levyJumpMeasure_of_isSimpleCountingPath`). For a Poisson process with simple counting
paths, these `τ` are the arrival times.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, §9.
-/

public section

open Filter MeasureTheory Set TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*}

/-- At an outcome where the process `K` has a simple counting path, its jump measure is the sum of
the unit masses at the points `(τ, 1)`, over the discontinuities `τ` of the path. -/
theorem levyJumpMeasure_of_isSimpleCountingPath {K : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hK : IsSimpleCountingPath (K · ω)) :
    levyJumpMeasure (fun t ω ↦ (K t ω : ℝ)) ω =
      Measure.sum fun τ : {τ : ℝ≥0 // ¬ ContinuousAt (K · ω) τ} ↦
        Measure.dirac ((τ : ℝ≥0), (1 : ℝ)) := by
  have hcast {s : ℝ≥0} (hs : ¬ ContinuousAt (K · ω) s) :
      (K s ω : ℝ) - Function.leftLim (fun t ↦ (K t ω : ℝ)) s = 1 := by
    have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ hK.continuousAt_zero)
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs0⟩
    have hlim : Function.leftLim (fun t ↦ (K t ω : ℝ)) s = (Function.leftLim (K · ω) s : ℕ) :=
      leftLim_eq_of_tendsto <|
        (continuous_of_discreteTopology.tendsto _).comp (hK.monotone.tendsto_leftLim s)
    rw [hlim, ← hK.leftLim_add_one_eq_of_not_continuousAt hs]
    simp
  ext A hA
  rw [levyJumpMeasure_apply hK.isCadlag_natCast hA, sum_dirac_apply _ hA,
    ← Subtype.val_injective.encard_image]
  congr 2
  ext s
  by_cases hs : ContinuousAt (K · ω) s
  · have hcont : ContinuousAt (fun t ↦ (K t ω : ℝ)) s :=
      continuous_of_discreteTopology.continuousAt.comp hs
    have hs' := hcont.continuousWithinAt.leftLim_eq
    simp [hs, hs']
  · have hne : Function.leftLim (fun t ↦ (K t ω : ℝ)) s ≠ K s ω := fun h ↦ by
      simpa [h] using hcast hs
    simp [hs, hne, hcast hs]

end TauCeti
