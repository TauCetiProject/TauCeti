/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CellAverage

/-!
# Cell averages and refinement of the cells

The operator `TauCeti.cellAverageLp` replaces an `Lᵖ` function on each of finitely many cells of
finite measure by its average, and by zero outside the cells. Let the cells of each family be
pairwise disjoint. Then the range of the operator consists of the functions that are constant on
each cell and zero outside the cells. If the cells `t j` refine the cells `s i`, which means that
every `s i` is a union of cells `t j`, then averaging over both families, in any order, is averaging
over the coarse cells `s i`.

## Main results

* `TauCeti.mem_range_cellAverageLp_iff`: the range of the averaging operator.
* `TauCeti.cellAverageLp_cellAverageLp_of_refines` and
  `TauCeti.cellAverageLp_cellAverageLp_of_refines'`: averaging over fine and coarse cells.
* `TauCeti.norm_cellAverageLp_le_of_refines`: refining the cells increases the norm of the average.
* `TauCeti.range_cellAverageLp_le_of_refines`: refining the cells enlarges the range.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α ι κ E 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ] {s : ι → Set α}
  {t : κ → Set α} {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The range of the cell averaging operator.** For pairwise disjoint cells it consists of the
functions that are constant on each cell and zero outside the cells. -/
theorem mem_range_cellAverageLp_iff (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    f ∈ (cellAverageLp 𝕜 p μ hs hμs : Lp E p μ →L[𝕜] Lp E p μ).range ↔
      ∃ c : ι → E, f = ∑ i, indicatorConstLp p (hs i) (hμs i) (c i) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, cellAverageLp_apply hs hμs g⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ i, indicatorConstLp p (hs i) (hμs i) (c i), ?_⟩
    simp [map_sum, cellAverageLp_indicatorConstLp hd]

/-- **Averaging over fine cells and then over coarse cells** is averaging over the coarse cells, if
the fine cells `t j` are pairwise disjoint and every coarse cell `s i` is a union of fine cells. -/
theorem cellAverageLp_cellAverageLp_of_refines (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (ht : ∀ j, MeasurableSet (t j)) (hμt : ∀ j, μ (t j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint t)) (hr : ∀ i, ∃ J : Set κ, s i = ⋃ j ∈ J, t j)
    (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ hs hμs (cellAverageLp 𝕜 p μ ht hμt f) = cellAverageLp 𝕜 p μ hs hμs f := by
  classical
  simp_rw [cellAverageLp_apply hs hμs]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  obtain ⟨J, hJ⟩ := hr i
  have hset (g : Lp E p μ) :
      ∫ x in s i, g x ∂μ = ∑ j ∈ J.toFinite.toFinset, ∫ x in t j, g x ∂μ := by
    have hJ' : s i = ⋃ j ∈ J.toFinite.toFinset, t j := by simpa using hJ
    rw [hJ']
    exact integral_biUnion_finset _ (fun j _ ↦ ht j) (fun j _ k _ hjk ↦ hd hjk)
      fun j _ ↦ integrableOn_Lp_of_measure_ne_top g Fact.out (hμt j)
  rw [setAverage_eq, setAverage_eq, hset, hset]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ setIntegral_cellAverageLp hd f j)

/-- **Averaging over coarse cells and then over fine cells** is averaging over the coarse cells, if
the fine cells `t j` are pairwise disjoint and every coarse cell `s i` is a union of fine cells. -/
theorem cellAverageLp_cellAverageLp_of_refines' (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (ht : ∀ j, MeasurableSet (t j)) (hμt : ∀ j, μ (t j) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint t)) (hr : ∀ i, ∃ J : Set κ, s i = ⋃ j ∈ J, t j)
    (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ ht hμt (cellAverageLp 𝕜 p μ hs hμs f) = cellAverageLp 𝕜 p μ hs hμs f := by
  classical
  rw [cellAverageLp_apply hs hμs f, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨J, hJ⟩ := hr i
  have hJ' : s i = ⋃ j ∈ J.toFinite.toFinset, t j := by simpa using hJ
  -- A class that is constant on `s i` is a sum of classes that are constant on the fine cells.
  have h : indicatorConstLp p (hs i) (hμs i) (⨍ x in s i, f x ∂μ) =
      ∑ j ∈ J.toFinite.toFinset, indicatorConstLp p (ht j) (hμt j) (⨍ x in s i, f x ∂μ) := by
    rw [sum_indicatorConstLp _ ht hμt fun j _ k _ hjk ↦ hd hjk]
    congr 1
  rw [h, map_sum]
  simp [cellAverageLp_indicatorConstLp hd]

/-- **Refining the cells increases the norm of the average.** Here both families of cells are
pairwise disjoint, and every coarse cell `s i` is a union of fine cells `t j`. -/
theorem norm_cellAverageLp_le_of_refines (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hds : Pairwise (Function.onFun Disjoint s))
    (ht : ∀ j, MeasurableSet (t j)) (hμt : ∀ j, μ (t j) ≠ ∞)
    (hdt : Pairwise (Function.onFun Disjoint t)) (hr : ∀ i, ∃ J : Set κ, s i = ⋃ j ∈ J, t j)
    (f : Lp E p μ) :
    ‖cellAverageLp 𝕜 p μ hs hμs f‖ ≤ ‖cellAverageLp 𝕜 p μ ht hμt f‖ := by
  rw [← cellAverageLp_cellAverageLp_of_refines hs hμs ht hμt hdt hr]
  exact norm_cellAverageLp_le hds _

/-- **Refining the cells enlarges the range.** If the fine cells `t j` are pairwise disjoint and
every coarse cell `s i` is a union of fine cells, then every cell average over the coarse cells is a
cell average over the fine cells. -/
theorem range_cellAverageLp_le_of_refines (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (ht : ∀ j, MeasurableSet (t j)) (hμt : ∀ j, μ (t j) ≠ ∞)
    (hdt : Pairwise (Function.onFun Disjoint t)) (hr : ∀ i, ∃ J : Set κ, s i = ⋃ j ∈ J, t j) :
    (cellAverageLp 𝕜 p μ hs hμs : Lp E p μ →L[𝕜] Lp E p μ).range ≤
      (cellAverageLp 𝕜 p μ ht hμt : Lp E p μ →L[𝕜] Lp E p μ).range := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, cellAverageLp_cellAverageLp_of_refines' hs hμs ht hμt hdt hr f⟩

end TauCeti
