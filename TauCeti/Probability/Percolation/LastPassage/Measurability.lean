/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import TauCeti.Probability.Percolation.LastPassage.Basic

/-!
# Last passage through random continuous lines

The theorem `aemeasurable_value` gives almost everywhere measurability of the last passage
value when every line has almost everywhere measurable observations at each fixed time
in the traversal interval and almost surely continuous paths there. In particular,
Brownian last passage values admit measurable versions.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.LastPassage

/-- Almost everywhere measurable fixed-time observations and almost surely continuous paths
on the traversal interval give an almost everywhere measurable last passage value. -/
theorem aemeasurable_value {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {x y : ℝ} {X : Ω → Fin (n + 1) → ℝ → ℝ}
    (hm : ∀ i t, t ∈ Icc x y → AEMeasurable (fun ω ↦ X ω i t) μ)
    (hc : ∀ᵐ ω ∂μ, ∀ i, ContinuousOn (X ω i) (Icc x y)) :
    AEMeasurable (fun ω ↦ value (X ω) x y) μ := by
  rcases le_or_gt x y with hxy | hyx
  · have : Nonempty (jumpTimes n x y) := (jumpTimes_nonempty_iff.mpr hxy).to_subtype
    obtain ⟨s, hs⟩ := exists_dense_seq (jumpTimes n x y)
    let w (k : ℕ) (ω : Ω) := pathWeight (X ω) (s k)
    have hw (k : ℕ) : AEMeasurable (w k) μ := by
      simp only [w, pathWeight_def]
      exact Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hm i _ (mem_Icc_of_mem_jumpTimes (s k).property i.succ)).sub
          (hm i _ (mem_Icc_of_mem_jumpTimes (s k).property i.castSucc))
    refine (AEMeasurable.iSup hw).congr ?_
    filter_upwards [hc] with ω hω
    rw [value_def, sSup_image']
    have he := hs.ciSup' (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_pathWeight hω))
    rw [iSup_range'] at he
    exact he
  · simp only [value_of_lt _ hyx]
    exact aemeasurable_const

end TauCeti.LastPassage
