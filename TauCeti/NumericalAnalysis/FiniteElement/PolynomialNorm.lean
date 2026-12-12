/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Lᵖ membership of polynomials on simplices

Degree-bounded polynomials belong to every Lᵖ on a closed simplex for intrinsic
Hausdorff measure and on its open cell for volume.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for Hausdorff
measure in the dimension of the simplex. -/
theorem memLp_hausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μH[(n : ℝ)].restrict K.closedInterior) :=
  K.memLp_hausdorffMeasure_of_continuousOn_closedInterior
    (contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn p

/-- A polynomial of bounded total degree lies in every Lᵖ on a closed simplex for
normalized Euclidean Hausdorff measure in the dimension of the simplex. -/
theorem memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (μHE[n].restrict K.closedInterior) := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
  exact (K.memLp_hausdorffMeasure_of_mem_polynomialsDegLE hf p).smul_measure_nnreal

/-- A polynomial of bounded total degree lies in every Lᵖ on the open cell of
a Euclidean simplex for Lebesgue measure. -/
theorem memLp_cellOpen_of_mem_polynomialsDegLE
    (K : Simplex ℝ (EuclideanSpace ℝ ι) n) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ polynomialsDegLE ι k) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (K.cellOpen : Set _)) := by
  have : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict (K.cellOpen : Set _)) := by
    refine isFiniteMeasure_restrict.mpr ?_
    exact ((measure_mono K.cellOpen_subset_closedInterior).trans_lt
      (K.isCompact_closedInterior.measure_lt_top (μ := volume))).ne
  exact ((contDiff_of_mem_polynomialsDegLE (n := 0) hf).continuous.continuousOn
    |>.memLp_top_restrict_of_subset_isCompact K.isCompact_closedInterior
      K.cellOpen.isOpen.measurableSet K.cellOpen_subset_closedInterior).mono_exponent le_top

end Affine.Simplex
