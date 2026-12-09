/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell
public import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Almost-everywhere equality on a simplex

Continuous functions on a closed simplex of any dimension are determined there by their
almost-everywhere values for Hausdorff measure in the dimension of the simplex. In particular,
this applies to restrictions to facets even when those have ambient Lebesgue measure zero.
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace Affine.Simplex

/-- Functions continuous on a closed simplex that agree almost everywhere for Hausdorff
measure of the dimension of the simplex agree everywhere on the closed simplex. -/
theorem eqOn_closedInterior_of_ae_eq_hausdorffMeasure {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace F] [T2Space F]
    {n : ℕ} (K : Simplex ℝ P n) {f g : P → F}
    (hf : ContinuousOn f K.closedInterior) (hg : ContinuousOn g K.closedInterior)
    (h : f =ᵐ[(μH[(n : ℝ)] : Measure P).restrict K.closedInterior] g) :
    EqOn f g K.closedInterior := by
  obtain ⟨L, hL⟩ := AffineMap.antilipschitzWith_of_finiteDimensional K.cellMap_injective
  have h' := (ae_restrict_iff' K.isClosed_closedInterior.measurableSet).mp h
  rw [← K.cellMap_image_fullSimplex] at h'
  have hp := (hL.domRestrict (fullSimplex n)).ae_hausdorffMeasure_of_image
    (Nat.cast_nonneg n) h'
  have hpre := (ae_restrict_iff' (isClosed_fullSimplex n).measurableSet).mpr hp
  have : (μH[(n : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsOpenPosMeasure := by
    simpa only [finrank_euclideanSpace_fin] using
      (isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))).toIsOpenPosMeasure
  have hc := K.cellMap.continuous_of_finiteDimensional.continuousOn (s := fullSimplex n)
  have hm : MapsTo K.cellMap (fullSimplex n) K.closedInterior := by
    rw [← K.cellMap_image_fullSimplex]
    exact mapsTo_image _ _
  have heq := Measure.eqOn_of_ae_eq hpre (hf.comp hc hm) (hg.comp hc hm)
    (closure_interior_fullSimplex n).symm.subset
  intro x hx
  rw [← K.cellMap_image_fullSimplex] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact heq hy

/-- A function continuous on a closed simplex lies in every Lᵖ with respect to Hausdorff
measure in the dimension of the simplex, restricted to the simplex. -/
theorem memLp_hausdorffMeasure_of_continuousOn_closedInterior {V P F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [MeasurableSpace P] [BorelSpace P] [SeminormedAddCommGroup F]
    {n : ℕ} (K : Simplex ℝ P n) {f : P → F} (hf : ContinuousOn f K.closedInterior)
    (p : ℝ≥0∞) :
    MemLp f p (μH[(n : ℝ)].restrict K.closedInterior) := by
  have : IsFiniteMeasure (μH[(n : ℝ)].restrict K.closedInterior) :=
    isFiniteMeasure_restrict.2 (K.hausdorffMeasure_closedInterior_lt_top le_rfl).ne
  exact (hf.memLp_top_restrict_of_subset_isCompact K.isCompact_closedInterior
    K.isClosed_closedInterior.measurableSet Subset.rfl).mono_exponent le_top

end Affine.Simplex
