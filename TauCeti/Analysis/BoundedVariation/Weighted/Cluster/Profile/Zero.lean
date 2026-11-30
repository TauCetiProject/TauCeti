/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Existence
public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.ZeroPerimeter

/-!
# Zero values of the weighted cluster profile

For a finite `C¹` weight, a zero profile value is attained by the compactness theorem.
On the probability simplex this identifies the zero set of the profile with its vertices.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {W : E → ℝ} {q : ℕ}

/-- For a finite `C¹` weight and a nonnegative mass vector, the profile vanishes exactly
when one coordinate equals the total mass and all other coordinates vanish. -/
theorem isoperimetricProfile_eq_zero_iff (hW : ContDiff ℝ 1 W)
    [IsFiniteMeasure (weightedMeasure W)] {v : Fin q → ℝ} (hv : ∀ i, 0 ≤ v i) :
    isoperimetricProfile W q v = 0 ↔
      ∃ i, v = Pi.single i ((weightedMeasure W).real univ) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ isoperimetricProfile_pi_single hW i⟩
  obtain ⟨Ω, hΩ, hp⟩ :=
    exists_cluster_perimeter_eq_isoperimetricProfile_of_ne_top hW (h.trans_ne ENNReal.zero_ne_top)
  obtain ⟨i, hi⟩ := Ω.exists_cell_ae_eq_univ_of_perimeter_eq_zero hW (hp.trans h)
  refine ⟨i, funext fun j ↦ ?_⟩
  have hj := congrArg ENNReal.toReal (hΩ j)
  rw [ENNReal.toReal_ofReal (hv j)] at hj
  rcases eq_or_ne j i with rfl | hji
  · rw [← hj, Pi.single_eq_same, measureReal_def,
      measure_congr (weightedMeasure_absolutelyContinuous.ae_le hi)]
  · have hnull : volume (Ω.cell j) = 0 := by
      refine measure_mono_null ?_ (ae_eq_univ.1 hi)
      exact fun x hx hxi ↦ Set.disjoint_left.1 (Ω.pairwise_disjoint hji) hx hxi
    rw [← hj, weightedMeasure_absolutelyContinuous hnull, ENNReal.toReal_zero,
      Pi.single_eq_of_ne hji]

end TauCeti
