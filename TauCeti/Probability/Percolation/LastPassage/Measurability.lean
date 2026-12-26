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

For processes such as Brownian motion the sample paths need only be continuous almost surely.
A single dense sequence of admissible switching times works for every continuous realization,
so countably many fixed-time observations suffice to compute the value almost surely.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.LastPassage

/-- Fixed-time measurability and almost sure continuity on the traversal interval suffice
for almost everywhere measurability of the last passage value. -/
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
    have hle (k : ℕ) : w k ω ≤ value (X ω) x y :=
      pathWeight_le_value (s k).property (bddAbove_image_pathWeight hω)
    have hb : BddAbove (range fun k ↦ w k ω) := ⟨_, forall_mem_range.mpr hle⟩
    refine le_antisymm (ciSup_le hle) (value_le hxy fun τ hτ ↦ ?_)
    exact hs.induction_on (p := fun t ↦ pathWeight (X ω) t.val ≤ ⨆ k, w k ω) ⟨τ, hτ⟩
      (isClosed_le (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pathWeight hω))
        continuous_const) (fun k ↦ le_ciSup hb k)
  · simp only [value_of_lt _ hyx]
    exact aemeasurable_const

end TauCeti.LastPassage
