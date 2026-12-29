/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Entropy
public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average.Basic
public import TauCeti.MeasureTheory.Integral.Lebesgue.NormalizedFiber

/-!
# Stationarity of the average of Haar laws

When the conditional laws have the same fine labels, Haar on each coarse
atom is the average of Haar on its fine atoms under the actual conditional
law. After integration, the two partitions give the same average measure.
The finer Haar laws are pullbacks of the coarse laws by the expanding map.
Thus the average measure is stationary under that map.
-/

public section

open MeasureTheory Set MulAction
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [IsTopologicalGroup V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition G μ V Y) (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x))

include hfree

/-- Suppose the partition is increasing and the two laws have the same fine labels
(`SameFineLaw`). Averaging on each fine atom under the conditional law then gives
the normalized law of the coarse atom. -/
theorem ae_lintegral_normalizedLeaf_comp_eq (hinc : η.Increasing A.T) (he : SameFineLaw A m η)
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∫⁻ y, normalizedLeaf m (η.label ∘ A.T) y s ∂conditionalMeasure μ η.label x =
      normalizedLeaf m η.label x s := by
  have := A.isMulRightInvariant m
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  rw [SubordinatePartition.increasing_iff] at hinc
  have h0 := η.ae_leafVolume_ne_zero m
  have hf := η.ae_leafVolume_ne_top m hfree
  have hp : ∀ᵐ x ∂μ, normalizedLeaf m η.label x ((η.label ∘ A.T) ⁻¹' {(η.label ∘ A.T) x}) ≠ 0 := by
    filter_upwards [hinc, hf, A.preserving.quasiMeasurePreserving.ae h0] with x h hx htx
    rw [A.normalizedLeaf_preimage_comp_singleton m ha h]
    exact ENNReal.div_ne_zero.mpr ⟨htx, ENNReal.mul_ne_top A.haarChar_ne_top hx⟩
  filter_upwards [η.ae_isProbabilityMeasure_normalizedLeaf m hfree, η.ae_atom_subset_orbit,
    (sameFineLaw_iff A m η).mp he, ae_ae_conditionalMeasure_eq ha μ,
    ae_ae_conditionalMeasure_of_ae ha hp,
    ae_ae_conditionalMeasure_of_ae ha hinc,
    ae_ae_conditionalMeasure_of_ae ha hf] with x hx ho heq hmem hn hi hf'
  have hpos : ∀ᵐ y ∂conditionalMeasure μ η.label x,
      normalizedLeaf m η.label x ((η.label ∘ A.T) ⁻¹' {(η.label ∘ A.T) y}) ≠ 0 := by
    filter_upwards [hmem, hn] with y hy hny
    rw [← normalizedLeaf_eq_of_mem m hy (ho hy)]
    exact hny
  rw [← lintegral_measure_inter_fiber_div_eq_of_map_eq hb heq hpos s]
  apply lintegral_congr_ae
  filter_upwards [hmem, hi, hf'] with y hy hiy hfy
  rw [← normalizedLeaf_eq_of_mem m hy (ho hy)]
  exact normalizedLeaf_apply_eq_div_of_subset m hb hiy hfy hs

variable [SecondCountableTopology X]

/-- If the partition is increasing and the two laws have the same fine labels
(`SameFineLaw`), refinement preserves the average Haar law. -/
theorem leafAverage_comp_eq (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    Measure.leafAverage μ m (η.label ∘ A.T) = Measure.leafAverage μ m η.label := by
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  ext s hs
  rw [Measure.leafAverage_apply _ m hb hs, Measure.leafAverage_apply _ m ha hs,
    ← lintegral_conditionalMeasure ha
      (Measure.measurable_measure.mp (measurable_normalizedLeaf m hb) s hs)]
  exact lintegral_congr_ae
    (ae_lintegral_normalizedLeaf_comp_eq A m η hfree hinc he hs)

/-- Suppose the partition is increasing and the conditional and normalized leaf laws
have the same fine labels (`SameFineLaw`). Then the expanding map preserves the average
Haar law. -/
theorem measurePreserving_leafAverage (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    MeasurePreserving A.T (Measure.leafAverage μ m η.label) (Measure.leafAverage μ m η.label) := by
  refine ⟨A.T.measurable, ?_⟩
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  ext s hs
  rw [Measure.map_apply A.T.measurable hs]
  conv_lhs => rw [← leafAverage_comp_eq A m η hfree hinc he]
  rw [Measure.leafAverage_apply _ m hb (A.T.measurable hs), Measure.leafAverage_apply _ m ha hs]
  simp_rw [A.normalizedLeaf_comp_preimage m η.label _ hs]
  exact A.preserving.lintegral_comp
    (Measure.measurable_measure.mp (measurable_normalizedLeaf m ha) s hs)

end TauCeti
