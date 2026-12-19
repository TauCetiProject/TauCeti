/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.CoverCount
public import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.UniformSpace.Compact

/-!
# Separated restrictions of finite labels

A finite measurable label on a compact uniform space can be restricted to separated closed
cores, discarding a set of arbitrarily small mass.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Uniformity

namespace TauCeti

/-- Outside a set of mass at most `δ`, a finite measurable label on a compact uniform
space admits a restriction whose ordinary values are separated by an open entourage. -/
theorem exists_isOpen_entourage_isInlSeparated_restrictLabel {X ι : Type*}
    [UniformSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.WeaklyRegular]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {a : X → ι}
    (ha : Measurable a) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (S : Set X) (U : SetRel X X), MeasurableSet S ∧ μ Sᶜ ≤ δ ∧ U ∈ 𝓤 X ∧ IsOpen U ∧
      IsInlSeparated (restrictLabel a S) U := by
  obtain ⟨F, hFc, hFa, hμF⟩ := ha.exists_isClosed_measure_compl_iUnion_le (μ := μ) hδ
  have hdisj : Pairwise (Disjoint on F) := fun i j hij ↦
    disjoint_left.2 fun x hi hj ↦ hij ((hFa i hi).symm.trans (hFa j hj))
  obtain ⟨U, hU, hUdisj⟩ :=
    exists_mem_uniformity_disjoint_image (fun i ↦ (hFc i).isCompact) hFc hdisj
  refine ⟨⋃ i, F i, interior U, ?_, hμF, interior_mem_uniformity hU, isOpen_interior,
    (isInlSeparated_restrictLabel_iUnion hFa hUdisj).mono interior_subset⟩
  exact MeasurableSet.iUnion fun i ↦ (hFc i).measurableSet

end TauCeti
