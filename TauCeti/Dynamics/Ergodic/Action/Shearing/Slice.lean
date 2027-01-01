/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Radical.Slice
public import TauCeti.MeasureTheory.Group.Action
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Dynamics.Ergodic.Action.AffineReturns
import TauCeti.Dynamics.Ergodic.Action.TransverseReturns
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Units

/-!
# Transverse returns in the radical slice

Let a closed normal subgroup `N` preserve a measure. Fix a `G`-orbit of positive
measure. We use the s-finite restriction to that orbit to find the first return.
Small returns outside a subgroup containing `N` stay outside that subgroup
when we correct them by elements of `N`. Simultaneous returns along `N` let
us choose both endpoints in a prescribed set with sufficiently small complement.
In particular we can avoid a normalizer with null orbits in the shearing argument.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Filter MeasureTheory MulAction Set Subgroup Topology
open scoped ENNReal

namespace Topology.IsClosedEmbedding

variable {G X R : Type*} [Group G] [TopologicalSpace G]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] {ρ : G →* Rˣ}
  {N D : Subgroup G} [N.Normal] [MeasurableSpace N] [BorelSpace N]
  [MulAction G X] [MeasurableSpace X] [MeasurableSMul₂ N X] {μ : Measure X}
  [SMulInvariantMeasure N X μ]

/-- Suppose a closed normal subgroup `N` preserves a measure. Its restriction to one
`G`-orbit is nonzero and s-finite. Let `D` contain `N` and suppose each `D`-orbit in
that `G`-orbit has measure zero. Each set `Q` with sufficiently small complement has
returns in the radical slice outside `D` that tend to the identity. -/
theorem exists_slice_returns (hρ : IsClosedEmbedding ρ) (hn : IsClosed (N : Set G))
    (hND : N ≤ D) {x : X} [SFinite (μ.restrict (orbit G x))] (hpos : μ (orbit G x) ≠ 0)
    (hz : ∀ y ∈ orbit G x, μ (orbit D y) = 0) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ Q : Set X, μ Qᶜ < ε →
      ∃ c : ℕ → G, Tendsto c atTop (𝓝 1) ∧
        ∀ i, ρ (c i) ∈ centralizerModRadical ρ.range (N.map ρ) ∧
          c i ∉ D ∧ ∃ a ∈ Q, c i • a ∈ Q := by
  have := hρ.isInducing.isTopologicalGroup ρ
  have hcount : SecondCountableTopology G := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have : LocallyCompactSpace N := hn.locallyCompactSpace
  have : NeZero (μ (orbit G x)) := ⟨hpos⟩
  have : SMulInvariantMeasure N X (μ.restrict (orbit G x)) := by
    apply SMulInvariantMeasure.of_measurePreserving
    intro n
    have hi : (n • ·) ⁻¹' orbit G x = orbit G x := by
      simp_rw [Subgroup.smul_def]
      rw [Set.preimage_smul, smul_orbit]
    simpa only [hi] using (measurePreserving_smul n μ).restrict_preimage_emb
      (measurableEmbedding_const_smul n) (orbit G x)
  obtain ⟨ε, he, V, hv, hQ⟩ := exists_simultaneous_return_of_measure_compl_lt
    (μ := μ.restrict (orbit G x)) hn Measure.haar
  refine ⟨ε, he, fun Q hqe ↦ ?_⟩
  have hsub : (toMeasurable μ Qᶜ)ᶜ ⊆ Q := compl_subset_comm.mpr (subset_toMeasurable μ _)
  obtain ⟨A, hAm, ha, hA⟩ := hQ (toMeasurable μ Qᶜ)ᶜ (measurableSet_toMeasurable _ _).compl
    ((Measure.restrict_apply_le _ _).trans_lt (by rwa [compl_compl, measure_toMeasurable]))
  rw [Measure.restrict_apply hAm] at ha
  obtain ⟨y, ⟨hy, -⟩, g, hg, hr⟩ := TauCeti.exists_transverse_returns (S := (D : Set G))
    x (HereditarilyLindelofSpace.isLindelof _) ha (by
      intro y hy
      rw [Set.image_eq_range]
      exact measure_mono_null inter_subset_right (hz y hy.2))
  obtain ⟨f, hf, hs, hm⟩ := hρ.exists_slice_factor hn
  refine exists_seq_forall_of_frequently
    (p := fun c : G ↦ ρ c ∈ centralizerModRadical ρ.range (N.map ρ) ∧
      c ∉ D ∧ ∃ a ∈ Q, c • a ∈ Q) ((hf.comp hg).frequently (Eventually.frequently ?_))
  filter_upwards [hg hv, (hf.comp hg) hv, hg.eventually hm] with i hi hi' hm'
  obtain ⟨a, ha, ha'⟩ := hA _ hy _ hi (hr i).2 _ hi' hm'
  refine ⟨hs _, fun h ↦ (hr i).1 ?_, a, hsub ha, hsub ha'⟩
  exact D.inv_mem_iff.mp ((D.mul_mem_cancel_left h).mp (hND hm'))

end Topology.IsClosedEmbedding
