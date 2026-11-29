/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Basic
import TauCeti.Analysis.BoundedVariation.Weighted.ZeroPerimeter

/-!
# Weighted clusters of zero perimeter

For a continuously differentiable weight, a cluster of zero perimeter has a conull cell.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : E → ℝ} {q : ℕ}

/-- A cluster of zero perimeter has a conull cell. -/
theorem Cluster.exists_cell_ae_eq_univ_of_perimeter_eq_zero (Ω : Cluster W q)
    (hW : ContDiff ℝ 1 W) (hΩ : Ω.perimeter = 0) :
    ∃ i, Ω.cell i =ᵐ[volume] Set.univ := by
  have hsum : ∑ i, weightedPerimeter W ⊤ (Ω.cell i) = 0 := by
    simpa [Cluster.perimeter_def, ENNReal.div_eq_zero_iff] using hΩ
  obtain ⟨i, hi⟩ := Ω.exists_weightedMeasure_cell_ne_zero hW.continuous.aemeasurable
  have hper : weightedPerimeter W ⊤ (Ω.cell i) = 0 :=
    nonpos_iff_eq_zero.1 <| (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq
      hsum
  rcases volume_eq_zero_or_volume_compl_eq_zero_of_weightedPerimeter_eq_zero
    hW (Ω.nullMeasurableSet_cell i) hper with hn | hc
  · exact (hi (weightedMeasure_absolutelyContinuous hn)).elim
  · exact ⟨i, ae_eq_univ.2 hc⟩

end TauCeti
