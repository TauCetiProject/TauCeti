/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Topology

/-!
# Zero sets of functions analytic on lines

A measurable zero set has measure zero if the function is nonzero at zero and
analytic on each line through zero. The result does not require joint analyticity.

Apply the one-dimensional zero set theorem on each line through zero.
Fubini's theorem gives a nonzero scalar for which the dilated function
is nonzero almost everywhere. Scale back by its inverse.
-/

public section

open Set Filter Topology

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Suppose a function is analytic on lines from zero and is nonzero at zero.
If its zero set is measurable, then the function is nonzero almost everywhere. -/
theorem ae_ne_zero_of_analytic_lines {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F}
    (hc : MeasurableSet {x | f x = 0}) (hf : f 0 ≠ 0)
    (ha : ∀ u, AnalyticOnNhd ℝ (fun t : ℝ ↦ f (t • u)) univ) :
    ∀ᵐ u ∂μ, f u ≠ 0 := by
  have he (u) : ∀ᵐ t : ℝ ∂volume, f (t • u) ≠ 0 := by
    rcases (ha u).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
      with h | h
    · exact (hf (by simpa using h (mem_univ (0 : ℝ)))).elim
    simpa using h.filter_mono
      (ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ)
  have hm : MeasurableSet {p : E × ℝ | f (p.2 • p.1) ≠ 0} :=
    hc.compl.preimage (measurable_snd.smul measurable_fst)
  have hs : ∀ᵐ t : ℝ ∂volume, ∀ᵐ u ∂μ, f (t • u) ≠ 0 :=
    (Measure.ae_ae_comm hm).mp (Eventually.of_forall he)
  obtain ⟨t, ht, ht'⟩ := (hs.and (volume.ae_ne 0)).exists
  simpa only [smul_inv_smul₀ ht'] using
    (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht')).ae ht

end MeasureTheory
