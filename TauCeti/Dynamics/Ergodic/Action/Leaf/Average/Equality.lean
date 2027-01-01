/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Stationarity
import TauCeti.Dynamics.Ergodic.Action.Coupling
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Equality of the leaf average and the original measure

Let `A` be an expanding action on a finite measure space with almost everywhere free leaf
action, `m` a Haar measure and `η` an increasing subordinate partition. Then `SameFineLaw A m η`
implies `Measure.leafAverage μ m η.label = μ`. `Leaf/Equality.lean` uses this identity to obtain
Haar conditional measures when entropy attains its upper bound.
-/

public section

open MeasureTheory ProbabilityTheory Set MulAction
open scoped ENNReal

namespace TauCeti

variable {X G Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G} [IsTopologicalGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [ContinuousSMul V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ]
  (A : ExpandingAction μ V) (m : Measure V) [m.IsHaarMeasure]
  (η : SubordinatePartition G μ V Y) (hfree : ∀ᵐ x ∂μ, Function.Injective (fun v : V ↦ v • x))

include hfree

/-- For an almost everywhere free leaf action and an increasing partition, equality of
the fine-label laws implies that the Haar leaf average equals the original measure. -/
theorem leafAverage_eq_of_sameFineLaw (hinc : η.Increasing A.T) (he : SameFineLaw A m η) :
    Measure.leafAverage μ m η.label = μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [Measure.leafAverage_def, Measure.bind_zero_left]
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨_, hx⟩ := hfree.exists
  have : T2Space V := T2Space.of_injective_continuous hx (continuous_id.smul continuous_const)
  let κ := Measure.leafKernel m η.measurable_label
  have hκ : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x) := by
    rw [Measure.coe_leafKernel]
    exact η.ae_isProbabilityMeasure_normalizedLeaf m hfree
  have hfst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd_of_ae_apply_univ μ κ
      (hκ.mono fun _ hx ↦ isProbabilityMeasure_iff.mp hx)⟩
  have hsnd : MeasurePreserving Prod.snd (μ ⊗ₘ κ) (Measure.leafAverage μ m η.label) :=
    ⟨measurable_snd, (Measure.snd_compProd μ κ).trans
      (Measure.bind_leafKernel m η.measurable_label μ)⟩
  have hmem : ∀ᵐ p ∂(μ ⊗ₘ κ), η.label p.2 = η.label p.1 := by
    apply (Measure.ae_compProd_iff
      (measurableSet_eq_fun (η.measurable_label.comp measurable_snd)
        (η.measurable_label.comp measurable_fst))).mpr
    simp only [κ, Measure.leafKernel_apply]
    exact Filter.Eventually.of_forall (ae_normalizedLeaf_eq m η.measurable_label)
  symm
  apply A.eq_of_orbit_coupling (measurePreserving_leafAverage A m η hfree hinc he) hfst hsnd
  filter_upwards [hfst.quasiMeasurePreserving.ae η.ae_atom_subset_orbit, hmem]
    with p hp hq using hp hq

end TauCeti
