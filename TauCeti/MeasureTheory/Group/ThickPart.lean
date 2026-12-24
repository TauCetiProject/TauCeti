/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.ModularCharacter.DiscreteStabilizer
public import TauCeti.Topology.Algebra.GroupAction.ThickPart
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Measurability and compactness of the thick part

For a continuous action on a Hausdorff space, the points fixed by a
nonidentity element in a prescribed set form a measurable set when
the nonidentity elements form a countable union of compact sets.

Suppose the group acts continuously and transitively on a space with a finite
nonzero invariant measure. Then `isCompact_compl_thinPart` gives compactness of the
thick part for each open identity neighborhood `U`. If this set is nonempty, any
point in it has discrete stabilizer. Hence the group is unimodular. Injective orbit
charts of uniform size have equal positive measure, which gives compactness.

## References

* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ch. I, for the
  compactness criterion.
-/

public section

open Filter MeasureTheory MulAction Set
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

/-- Fixed points for some nonidentity element of a set form a measurable set
if the nonidentity elements are a countable union of compact sets. -/
theorem measurableSet_thinPart {V X : Type*} [One V] [TopologicalSpace V]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SMul V X] [ContinuousSMul V X] {U : Set V} (hU : IsSigmaCompact (U \ {1})) :
    MeasurableSet (thinPart X U) := by
  convert hU.measurableSet_setOf_exists_mem (f := fun v (x : X) ↦ (v • x, x)) (by fun_prop)
    isClosed_diagonal using 1
  ext x
  simp [and_assoc]

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [SigmaCompactSpace G] [T2Space X]
  [MulAction.IsPretransitive G X]

variable [LocallyCompactSpace G] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [NeZero μ]
  [SMulInvariantMeasure G X μ]

omit [LocallyCompactSpace G] [MeasurableSpace X] [BorelSpace X] in
private theorem secondCountableTopology_of_injOn_smul {V : Set G} (x : X)
    (hV : IsOpen V) (h1 : 1 ∈ V) (hi : InjOn (fun g : G ↦ g • x) V) :
    SecondCountableTopology G := by
  have he : Topology.IsOpenEmbedding ((fun g : G ↦ g • x) ∘ (Subtype.val : V → G)) :=
    Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨continuous_subtypeVal.smul continuous_const, hi.injective,
        (isOpenMap_smul_of_sigmaCompact x).comp hV.isOpenMap_subtypeVal⟩
  have : SecondCountableTopology V := he.isEmbedding.secondCountableTopology
  obtain ⟨S, hS, hcov⟩ : ∃ S : Set G, S.Countable ∧ ⋃ g ∈ S, g • V = univ :=
    countable_cover_nhds_of_sigmaCompact fun g ↦ (hV.smul g).mem_nhds
      ⟨1, h1, mul_one g⟩
  let := hS.to_subtype
  have : ∀ g : S, SecondCountableTopology (g.val • V : Set G) := fun g ↦
    ((Homeomorph.mulLeft g.val).image V).symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun g : S ↦ g.val • V)
    (fun g ↦ hV.smul g.val) (by rw [iUnion_subtype]; exact hcov)

variable [IsFiniteMeasure μ]

include μ in
/-- For a continuous transitive action with finite nonzero invariant measure, the points
whose stabilizers meet an open identity neighborhood `U` only at the identity form
a compact set. -/
theorem isCompact_compl_thinPart {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    IsCompact (thinPart X U)ᶜ := by
  rcases (thinPart X U)ᶜ.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact he.symm ▸ isCompact_empty
  have hu : (Subtype.val : stabilizer G x → G) ⁻¹' U = {1} :=
    Set.Subset.antisymm (fun g hg ↦ Subtype.ext (mem_compl_thinPart_iff.mp hx g hg g.property))
      (singleton_subset_iff.mpr h1)
  have : DiscreteTopology (stabilizer G x) :=
    discreteTopology_of_isOpen_singleton_one (hu ▸ ho.preimage continuous_subtypeVal)
  borelize G
  let m : Measure G := Measure.haar
  have : m.IsMulRightInvariant := Measure.isMulRightInvariant_of_discreteTopology_stabilizer m μ x
  obtain ⟨K, hK, hK1, hinj⟩ :=
    exists_isCompact_forall_mem_compl_thinPart_injOn_smul (X := X) (ho.mem_nhds h1)
  have : SecondCountableTopology G :=
    secondCountableTopology_of_injOn_smul x isOpen_interior hK1 (hinj x hx)
  have : m.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant m
  have hr : m (interior K) ≠ 0 := (isOpen_interior.measure_pos m ⟨1, hK1⟩).ne'
  have hf : m (interior K) ≠ ∞ := (measure_mono interior_subset |>.trans_lt hK.measure_lt_top).ne
  let A := (fun g : G ↦ g • x) '' interior K
  have hpos : 0 < μ A :=
    measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ)
      (isOpenMap_smul_of_sigmaCompact x _ isOpen_interior) ⟨_, mem_image_of_mem _ hK1⟩
  obtain ⟨C, _, hC, hC'⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top μ univ) hpos.ne'
  have hop : IsOpen (thinPart X U) := isOpen_thinPart isOpenMap_smul_of_sigmaCompact ho
  apply (hK.inv.smul_set hC).of_isClosed_subset hop.isClosed_compl
  intro y hy
  have he : μ A = μ ((fun g : G ↦ g • y) '' interior K) :=
    measure_image_smul_eq_of_injOn m μ (isOpenMap_smul_of_sigmaCompact x)
      (by rw [MulAction.orbit_eq_univ]; exact mem_univ y) isOpen_interior hr hf
      (hinj x hx) (hinj y hy)
  have hn : ¬ (fun g : G ↦ g • y) '' interior K ⊆ univ \ C :=
    fun h ↦ (not_le_of_gt hC') (he.trans_le (measure_mono h))
  obtain ⟨_, ⟨g, hg, rfl⟩, hgy⟩ := not_subset.mp hn
  exact mem_smul.mpr ⟨g⁻¹, inv_mem_inv.mpr (interior_subset hg), g • y, by simpa using hgy,
    inv_smul_smul g y⟩

end MeasureTheory
