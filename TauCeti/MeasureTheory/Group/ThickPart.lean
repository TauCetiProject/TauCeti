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
  have hm := modularCharacter_eq_one_of_discreteTopology_stabilizer (G := G) μ x
  have : m.IsInvInvariant := by
    constructor
    rw [Measure.inv_eq_withDensity_modularCharacter_of_regular, hm]
    simp only [one_apply, ENNReal.coe_one]
    exact withDensity_one
  have : m.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self m]
    infer_instance
  obtain ⟨K, hK, hK1, hinj⟩ :=
    exists_isCompact_forall_mem_compl_thinPart_injOn_smul (X := X) (ho.mem_nhds h1)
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
