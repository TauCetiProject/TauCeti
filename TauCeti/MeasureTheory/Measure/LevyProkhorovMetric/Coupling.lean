/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Lévy–Prokhorov distance and couplings

On a single space, a coupling of two measures bounds their Lévy–Prokhorov edistance: by `δ`, if it
gives mass at most `δ` to the pairs of points at distance at least `δ`, and by the mass that it
gives to the pairs of distinct points.

## Main results

* `TauCeti.IsCoupling.levyProkhorovEDist_le_of_measure_setOf_le`: the Lévy–Prokhorov edistance is
  at most `δ` if some coupling gives mass at most `δ` to the pairs at distance at least `δ`.
* `TauCeti.IsCoupling.levyProkhorovEDist_le_measure_compl_diagonal`: the Lévy–Prokhorov edistance
  is at most the mass of the complement of the diagonal under any coupling.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  {π : Measure (X × X)}

/-- If a coupling of two measures on a single space gives outer mass at most `δ` to the pairs of
points at distance at least `δ`, then the Lévy–Prokhorov edistance of the measures is at most `δ`.
This is the easy half of Strassen's comparison of the Prokhorov distance with couplings. -/
theorem IsCoupling.levyProkhorovEDist_le_of_measure_setOf_le (hπ : IsCoupling π μ ν) {δ : ℝ≥0∞}
    (h : π {z | δ ≤ edist z.1 z.2} ≤ δ) : levyProkhorovEDist μ ν ≤ δ := by
  refine levyProkhorovEDist_le_of_forall _ _ _ fun ε B hδε hε hB ↦ ⟨?_, ?_⟩
  · refine (hπ.measure_le_of_measure_setOf_le h hB).trans (add_le_add (measure_mono ?_) hδε.le)
    rintro y ⟨x, hx, hxy⟩
    rw [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hε.ne]
    exact ⟨x, hx, edist_comm x y ▸ hxy.trans hδε⟩
  · refine (hπ.measure_le_of_measure_setOf_le_right h hB).trans
      (add_le_add (measure_mono ?_) hδε.le)
    rintro x ⟨y, hy, hxy⟩
    rw [mem_thickening_iff_exists_edist_lt, ENNReal.ofReal_toReal hε.ne]
    exact ⟨y, hy, hxy.trans hδε⟩

/-- On a single space, the Lévy–Prokhorov edistance of two measures is at most the outer mass that
any coupling of them gives to the pairs of distinct points. -/
theorem IsCoupling.levyProkhorovEDist_le_measure_compl_diagonal (hπ : IsCoupling π μ ν) :
    levyProkhorovEDist μ ν ≤ π (diagonal X)ᶜ := by
  refine le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_
  have hsub : {z : X × X | δ ≤ edist z.1 z.2} ⊆ (diagonal X)ᶜ := fun z hz hzd ↦ by
    rw [mem_ofPred_eq, mem_diagonal_iff.1 hzd, edist_self] at hz
    exact (pos_of_gt hδ).not_ge hz
  exact hπ.levyProkhorovEDist_le_of_measure_setOf_le ((measure_mono hsub).trans hδ.le)

end TauCeti
