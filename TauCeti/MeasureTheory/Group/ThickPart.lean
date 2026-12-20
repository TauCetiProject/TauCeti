/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.OrbitImage
public import TauCeti.Topology.Algebra.GroupAction.ThickPart
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compactness of the thick part

For a continuous transitive action with a finite nonzero invariant measure,
`isCompact_compl_thinPart` gives compactness of the thick part for each open
neighborhood `U` of the identity. This is the set of points whose stabilizer
has no nonidentity element in `U`.

The lemma `exists_isCompact_forall_mem_compl_thinPart_injOn_smul` gives a compact
identity neighborhood. Its interior gives injective orbit charts on the thick
part with images of positive measure.
-/

public section

open Filter MeasureTheory MulAction Set
open scoped Topology ENNReal Pointwise

namespace MeasureTheory

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [SigmaCompactSpace G] [T2Space X]
  [MulAction.IsPretransitive G X]

variable [LocallyCompactSpace G] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [NeZero μ]
  [SMulInvariantMeasure G X μ]

variable [IsLocallyFiniteMeasure μ] in
/-- For an open identity neighborhood `U`, there is a compact identity neighborhood `K`.
Its interior gives injective orbit charts at all points of the thick part `(thinPart X U)ᶜ`.
The interior has positive finite `m`-measure. Each chart image has positive `μ`-measure. -/
theorem exists_isCompact_forall_mem_compl_thinPart_injOn_smul [MeasurableSpace G]
    (m : Measure G) [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
    {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    ∃ K : Set G, IsCompact K ∧ 1 ∈ interior K ∧ m (interior K) ≠ 0 ∧ m (interior K) ≠ ∞ ∧
      (∀ y ∈ (thinPart X U)ᶜ, InjOn (fun g : G ↦ g • y) (interior K)) ∧
      ∀ x : X, 0 < μ ((fun g : G ↦ g • x) '' interior K) := by
  obtain ⟨V, hV, _, hv, hsub⟩ := exists_closed_nhds_one_inv_eq_mul_subset (ho.mem_nhds h1)
  obtain ⟨K, hK, hK1, hKV⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  have hinj (y : X) (hy : y ∈ (thinPart X U)ᶜ) :
      InjOn (fun g : G ↦ g • y) (interior K) := by
    apply injOn_smul_of_notMem_thinPart _ hy
    have hm : interior K ⊆ V := interior_subset.trans (hKV.trans interior_subset)
    exact (Set.mul_subset_mul (show (interior K)⁻¹ ⊆ V by
      rw [← hv]; exact Set.inv_subset_inv.mpr hm) hm).trans hsub
  have hr : m (interior K) ≠ 0 := (isOpen_interior.measure_pos m ⟨1, hK1⟩).ne'
  have hf : m (interior K) ≠ ∞ := (measure_mono interior_subset |>.trans_lt hK.measure_lt_top).ne
  refine ⟨K, hK, hK1, hr, hf, hinj, fun x ↦ ?_⟩
  exact measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ)
    (isOpenMap_smul_of_sigmaCompact x _ isOpen_interior) ⟨_, mem_image_of_mem _ hK1⟩

variable [IsFiniteMeasure μ] [MeasurableSpace G] [BorelSpace G] (m : Measure G)
  [m.IsHaarMeasure] [m.IsInvInvariant]

include μ m in
/-- In a transitive space of finite nonzero volume, points whose stabilizers avoid
an open neighborhood of the identity apart from the identity form a compact set. -/
theorem isCompact_compl_thinPart {U : Set G} (ho : IsOpen U) (h1 : 1 ∈ U) :
    IsCompact (thinPart X U)ᶜ := by
  have : m.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self m]
    infer_instance
  rcases (thinPart X U)ᶜ.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact he.symm ▸ isCompact_empty
  obtain ⟨K, hK, _, hr, hf, hinj, hμ⟩ :=
    exists_isCompact_forall_mem_compl_thinPart_injOn_smul μ m ho h1
  let A := (fun g : G ↦ g • x) '' interior K
  have hpos : 0 < μ A := hμ x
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
