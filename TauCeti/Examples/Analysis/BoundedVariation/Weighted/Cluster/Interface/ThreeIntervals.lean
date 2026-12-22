/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Interface.Operator
public import TauCeti.Examples.Analysis.BoundedVariation.Gaussian.Clusters
import TauCeti.Analysis.BoundedVariation.OneDimensional.ReducedBoundary
import TauCeti.Analysis.BoundedVariation.OneDimensional.Weighted
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# The interfaces of three intervals

For `a < b` the cells `(−∞, a)`, `(a, b)`, `(b, ∞)` form a Gaussian cluster on the line
(`TauCeti.Examples.GaussianClusters.threeIntervals`). This is the first worked case of the interface
decomposition in dimension one, where the interface area is a sum of values of the standard normal
density `φ`:

* the interfaces are `Σ_12 = {a}`, `Σ_23 = {b}` and `Σ_13 = ∅` (`interface_zero_one`,
  `interface_one_two`, `interface_zero_two`), with areas `φ(a)`, `φ(b)` and `0`
  (`interfaceArea_zero_one`, `interfaceArea_one_two`, `interfaceArea_zero_two`);
* merging the first two cells removes `Σ_12` and leaves total perimeter `φ(b)`
  (`perimeter_coarsen_zero_one`), not `φ(a)`;
* the interface quadratic form is `⟨v, L_A v⟩ = φ(a) (v_1 − v_2)² + φ(b) (v_2 − v_3)²`
  (`inner_interfaceOperator`), positive for nonzero `v` with `v_1 + v_2 + v_3 = 0`
  (`inner_interfaceOperator_pos`).
-/

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

public noncomputable section

namespace TauCeti.Examples.ThreeIntervals

open GaussianClusters

variable {a b : ℝ}

/-- On the line the reduced boundary of a cell of a Gaussian cluster is its essential boundary. -/
private theorem reducedBoundary_cell (hab : a < b) (i : Fin 3) :
    reducedBoundary volume ⊤ ((threeIntervals hab).cell i) =
      essentialBoundary volume ((threeIntervals hab).cell i) := by
  rw [Real.reducedBoundary_eq_essentialBoundary_inter
    (((threeIntervals hab).nullMeasurableSet_cell i).mono Measure.restrict_le_self)
    (by simpa only [perimeter_def] using
      (threeIntervals hab).exists_totalVariationOn_indicator_cell_ne_top contDiff_gaussianWeight i),
    Opens.coe_top, inter_univ]

/-- The reduced boundary of `(−∞, a)` is `{a}`. -/
theorem reducedBoundary_cell_zero (hab : a < b) :
    reducedBoundary volume ⊤ ((threeIntervals hab).cell 0) = {a} := by
  rw [reducedBoundary_cell, threeIntervals_cell, Matrix.cons_val_zero,
    (convex_Iio a).essentialBoundary_eq_frontier (by simp), frontier_Iio]

/-- The reduced boundary of `(a, b)` is `{a, b}`. -/
theorem reducedBoundary_cell_one (hab : a < b) :
    reducedBoundary volume ⊤ ((threeIntervals hab).cell 1) = {a, b} := by
  rw [reducedBoundary_cell, threeIntervals_cell, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.essentialBoundary_Ioo hab]

/-- The reduced boundary of `(b, ∞)` is `{b}`. -/
theorem reducedBoundary_cell_two (hab : a < b) :
    reducedBoundary volume ⊤ ((threeIntervals hab).cell 2) = {b} := by
  have h : (threeIntervals hab).cell 2 = Ioi b := threeIntervals_cell hab 2
  rw [reducedBoundary_cell, h, (convex_Ioi b).essentialBoundary_eq_frontier (by simp), frontier_Ioi]

/-- The interface between `(−∞, a)` and `(a, b)` is `{a}`. -/
theorem interface_zero_one (hab : a < b) : (threeIntervals hab).interface 0 1 = {a} := by
  rw [Cluster.interface_def, reducedBoundary_cell_zero, reducedBoundary_cell_one]
  simp

/-- The interface between `(a, b)` and `(b, ∞)` is `{b}`. -/
theorem interface_one_two (hab : a < b) : (threeIntervals hab).interface 1 2 = {b} := by
  rw [Cluster.interface_def, reducedBoundary_cell_one, reducedBoundary_cell_two]
  simp

/-- The cells `(−∞, a)` and `(b, ∞)` have no interface. -/
theorem interface_zero_two (hab : a < b) : (threeIntervals hab).interface 0 2 = ∅ := by
  rw [Cluster.interface_def, reducedBoundary_cell_zero, reducedBoundary_cell_two]
  simp [hab.ne]

/-- The Gaussian weight of a point interface is the normal density there. -/
private theorem setLIntegral_singleton (t : ℝ) :
    ∫⁻ x in ({t} : Set ℝ), ENNReal.ofReal (Real.exp (-gaussianWeight ℝ x))
      ∂μHE[Module.finrank ℝ ℝ - 1] = ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  rw [Module.finrank_self, Nat.sub_self, lintegral_singleton, euclideanHausdorffMeasure_zero_apply,
    encard_singleton, ENat.toENNReal_one, mul_one, Real.exp_neg_gaussianWeight]

/-- `A_12 = φ(a)`. -/
theorem interfaceArea_zero_one (hab : a < b) :
    (threeIntervals hab).interfaceArea 0 1 = ENNReal.ofReal (gaussianPDFReal 0 1 a) := by
  rw [Cluster.interfaceArea_def, interface_zero_one, setLIntegral_singleton]

/-- `A_23 = φ(b)`. -/
theorem interfaceArea_one_two (hab : a < b) :
    (threeIntervals hab).interfaceArea 1 2 = ENNReal.ofReal (gaussianPDFReal 0 1 b) := by
  rw [Cluster.interfaceArea_def, interface_one_two, setLIntegral_singleton]

/-- `A_13 = 0`. -/
theorem interfaceArea_zero_two (hab : a < b) : (threeIntervals hab).interfaceArea 0 2 = 0 := by
  rw [Cluster.interfaceArea_def, interface_zero_two, Measure.restrict_empty, lintegral_zero_measure]

/-- The interface areas add up to the total perimeter `φ(a) + φ(b)`, in agreement with
`TauCeti.Examples.GaussianClusters.perimeter_threeIntervals`, which computes it from the cells. -/
example (hab : a < b) : (threeIntervals hab).perimeter =
    ENNReal.ofReal (gaussianPDFReal 0 1 a) + ENNReal.ofReal (gaussianPDFReal 0 1 b) := by
  rw [(threeIntervals hab).perimeter_eq_sum_interfaceArea contDiff_gaussianWeight,
    Fin.sum_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
    Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty, interfaceArea_zero_one,
    interfaceArea_zero_two, interfaceArea_one_two, add_zero, add_zero]

/-- Merging `(−∞, a)` and `(a, b)` removes the interface `{a}` and leaves total perimeter
`φ(b)`. -/
theorem perimeter_coarsen_zero_one (hab : a < b) :
    ((threeIntervals hab).coarsen contDiff_gaussianWeight ![(0 : Fin 2), 0, 1]).perimeter =
      ENNReal.ofReal (gaussianPDFReal 0 1 b) := by
  rw [(threeIntervals hab).perimeter_coarsen_eq_sub_interfaceArea contDiff_gaussianWeight
    (show (0 : Fin 3) ≠ 1 by decide) (by decide), perimeter_threeIntervals, interfaceArea_zero_one,
    ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- The interface quadratic form of three intervals is
`⟨v, L_A v⟩ = φ(a) (v_1 − v_2)² + φ(b) (v_2 − v_3)²`. -/
theorem inner_interfaceOperator (hab : a < b) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, interfaceOperator 3 (threeIntervals hab).interfaceAreaReal v⟫_ℝ =
      gaussianPDFReal 0 1 a * (v 0 - v 1) ^ 2 + gaussianPDFReal 0 1 b * (v 1 - v 2) ^ 2 := by
  rw [inner_interfaceOperator_self]
  simp [Fin.sum_univ_three, Cluster.interfaceAreaReal_def, interfaceArea_zero_one,
    interfaceArea_zero_two, interfaceArea_one_two, gaussianPDFReal_nonneg]

/-- The interface quadratic form of three intervals is positive definite on `E^{(2)}`, as an
instance of `TauCeti.Cluster.inner_interfaceOperator_self_pos` in dimension one. -/
theorem inner_interfaceOperator_pos (hab : a < b) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ simplexTangent (Fin 3)) (hv0 : v ≠ 0) :
    0 < ⟪v, interfaceOperator 3 (threeIntervals hab).interfaceAreaReal v⟫_ℝ := by
  refine (threeIntervals hab).inner_interfaceOperator_self_pos contDiff_gaussianWeight
    (fun i h => ?_) hv hv0
  have h0 : volume ((threeIntervals hab).cell i) = 0 :=
    volume_absolutelyContinuous_weightedMeasure
      (contDiff_gaussianWeight (n := 1)).continuous.measurable.aemeasurable h
  rw [threeIntervals_cell] at h0
  fin_cases i
  · simp at h0
  · simp [hab.not_ge] at h0
  · simp at h0

end TauCeti.Examples.ThreeIntervals
