/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter.DiscreteStabilizer
public import TauCeti.Topology.Algebra.GroupAction.ThickPart.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import TauCeti.Topology.Algebra.GroupAction.Transitive
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Measurability and compactness of the thick part

For a continuous action on a Hausdorff space, the points fixed by a
nonidentity element in a prescribed set form a measurable set when
the nonidentity elements form a countable union of compact sets.

Let a σ-compact locally compact group act continuously and transitively on a
first-countable locally compact Hausdorff space with a finite nonzero invariant
Borel measure. For each open identity neighborhood `U`, the thick part consists
of points whose stabilizers meet `U` only at the identity.
The theorem `isCompact_compl_thinPart` shows that this set is compact.
Thus a bound on time in the thin part controls time outside a compact set.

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

variable [LocallyCompactSpace G] [LocallyCompactSpace X] [FirstCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [NeZero μ]
  [SMulInvariantMeasure G X μ]

variable [IsFiniteMeasure μ]

include μ in
/-- Let a σ-compact locally compact group act continuously and transitively on a
first-countable locally compact Hausdorff space with a finite nonzero invariant
Borel measure. For each open identity neighborhood `U`, the points whose stabilizers
meet `U` only at the identity form a compact set. -/
theorem isCompact_compl_thinPart {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    IsCompact (thinPart X U)ᶜ := by
  rcases (thinPart X U)ᶜ.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact he.symm ▸ isCompact_empty
  have hu : (Subtype.val : stabilizer G x → G) ⁻¹' U = {1} :=
    Set.Subset.antisymm (fun g hg ↦ Subtype.ext (mem_compl_thinPart_iff.mp hx g hg
      (MulAction.mem_stabilizer_iff.mp g.property)))
      (singleton_subset_iff.mpr h1)
  have : DiscreteTopology (stabilizer G x) :=
    discreteTopology_of_isOpen_singleton_one (hu ▸ ho.preimage continuous_subtypeVal)
  borelize G
  let m : Measure G := Measure.haar
  have : m.IsMulRightInvariant := Measure.isMulRightInvariant_of_discreteTopology_stabilizer m μ x
  obtain ⟨K, hK, hK1, hinj⟩ :=
    exists_isCompact_forall_mem_compl_thinPart_injOn_smul (X := X) (ho.mem_nhds h1)
  have : SecondCountableTopology G :=
    TauCeti.secondCountableTopology_of_injOn_smul G x isOpen_interior hK1 (hinj x hx)
  have : SecondCountableTopology X :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (TauCeti.isOpenQuotientMap_smul_of_sigmaCompact G x)
  have : m.IsInvInvariant := Measure.isInvInvariant_of_isMulRightInvariant m
  have hr : m (interior K) ≠ 0 := (isOpen_interior.measure_pos m ⟨1, hK1⟩).ne'
  have hf : m (interior K) ≠ ∞ := measure_ne_top_of_subset interior_subset hK.measure_ne_top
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
