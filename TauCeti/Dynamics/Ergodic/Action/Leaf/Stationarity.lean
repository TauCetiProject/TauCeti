/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Entropy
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

/-- Sample a point and then sample its normalized leaf law. -/
@[expose] noncomputable def leafAverage {X V Y : Type*} [MeasurableSpace X]
    [Group V] [MulAction V X] [MeasurableSpace V] (μ : Measure X) (m : Measure V)
    (a : X → Y) : Measure X :=
  μ.bind (normalizedLeaf m a)

variable {X G Y : Type*} [TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [IsTopologicalGroup V] [T2Space V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition G μ V Y)
  [∀ x : X, DiscreteTopology (stabilizer V x)]

/-- Averaging on each fine atom under the actual conditional law recovers
the normalized law of the coarse atom. -/
theorem ae_average_fine_eq (hinc : η.Increasing A.T) (he : SameFineLaw A m η)
    {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∫⁻ y, normalizedLeaf m (η.label ∘ A.T) y s ∂conditionalMeasure μ η.label x =
      normalizedLeaf m η.label x s := by
  have := A.right_invariant m
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  rw [SubordinatePartition.increasing_iff] at hinc
  have h0 := η.ae_leafVolume_ne_zero m
  have hf := η.ae_leafVolume_ne_top m A.ae_free
  have hp : ∀ᵐ x ∂μ, normalizedLeaf m η.label x ((η.label ∘ A.T) ⁻¹' {(η.label ∘ A.T) x}) ≠ 0 := by
    filter_upwards [hinc, hf, A.preserving.quasiMeasurePreserving.ae h0] with x h hx htx
    rw [A.normalizedLeaf_comp_atom m ha h]
    exact ENNReal.div_ne_zero.mpr ⟨htx, ENNReal.mul_ne_top A.factor_ne_top hx⟩
  filter_upwards [η.ae_isProbabilityMeasure_normalizedLeaf m A.ae_free, η.ae_atom_subset_orbit,
    he, ae_ae_conditionalMeasure_eq ha μ, ae_ae_conditionalMeasure_of_ae ha hp,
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

/-- Replacing each atom by its refinement leaves the average Haar law unchanged. -/
theorem leafAverage_fine_eq (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    leafAverage μ m (η.label ∘ A.T) = leafAverage μ m η.label := by
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  ext s hs
  rw [leafAverage, leafAverage, Measure.bind_apply hs (measurable_normalizedLeaf m hb).aemeasurable,
    Measure.bind_apply hs (measurable_normalizedLeaf m ha).aemeasurable,
    ← lintegral_conditionalMeasure ha
      (Measure.measurable_measure.mp (measurable_normalizedLeaf m hb) s hs)]
  exact lintegral_congr_ae (ae_average_fine_eq A m η hinc he hs)

/-- The expanding map preserves the average Haar law. -/
theorem measurePreserving_leafAverage (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    MeasurePreserving A.T (leafAverage μ m η.label) (leafAverage μ m η.label) := by
  refine ⟨A.T.measurable, ?_⟩
  have ha := η.measurable_label
  have hb := ha.comp A.T.measurable
  ext s hs
  rw [Measure.map_apply A.T.measurable hs]
  conv_lhs => rw [← leafAverage_fine_eq A m η hinc he]
  rw [leafAverage, leafAverage, Measure.bind_apply (A.T.measurable hs)
    (measurable_normalizedLeaf m hb).aemeasurable,
    Measure.bind_apply hs (measurable_normalizedLeaf m ha).aemeasurable]
  simp_rw [A.normalizedLeaf_comp_preimage m η.label _ hs]
  exact A.preserving.lintegral_comp
    (Measure.measurable_measure.mp (measurable_normalizedLeaf m ha) s hs)

end TauCeti
