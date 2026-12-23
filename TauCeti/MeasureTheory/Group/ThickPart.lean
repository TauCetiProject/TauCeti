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
# Measurability and compactness of the thick part

For a continuous action on a Hausdorff space, the points fixed by a
nonidentity element in a prescribed set form a measurable set when
the nonidentity elements form a countable union of compact sets.

For a continuous transitive action with a finite nonzero invariant measure,
`isCompact_compl_thinPart` gives compactness of the thick part for each open
neighborhood `U` of the identity. This is the set of points whose stabilizer
has no nonidentity element in `U`.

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
  obtain ⟨K, hK, h⟩ := hU
  let E (n : ℕ) : Set X := {x | ∃ v ∈ K n, v • x = x}
  have hE (n : ℕ) : IsClosed (E n) := by
    have : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n)
    have hc : IsClosed {p : X × K n | (p.2 : V) • p.1 = p.1} :=
      isClosed_eq ((continuous_subtypeVal.comp continuous_snd).smul continuous_fst)
        continuous_fst
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext x
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨(x, ⟨v, hv⟩), he, rfl⟩
    · rintro ⟨⟨y, v⟩, he, rfl⟩
      exact ⟨v, v.property, he⟩
  have heq : thinPart X U = ⋃ n, E n := by
    ext x
    rw [mem_thinPart_iff, mem_iUnion]
    constructor
    · rintro ⟨v, hv, hn, he⟩
      have hv' : v ∈ ⋃ n, K n := h.symm ▸ (show v ∈ U \ {1} from ⟨hv, hn⟩)
      obtain ⟨n, hk⟩ := mem_iUnion.mp hv'
      exact ⟨n, v, hk, he⟩
    · rintro ⟨n, v, hv, he⟩
      have hv' : v ∈ U \ {1} := h ▸ mem_iUnion.mpr ⟨n, hv⟩
      exact ⟨v, hv'.1, hv'.2, he⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hE n).measurableSet

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [SigmaCompactSpace G] [T2Space X]
  [MulAction.IsPretransitive G X]

variable [LocallyCompactSpace G] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
  [SMulInvariantMeasure G X μ]

variable [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
  [m.IsInvInvariant]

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
  let A := (fun g : G ↦ g • x) '' interior K
  have hA : A ∈ 𝓝 x := by
    simpa only [one_smul] using (isOpenMap_smul_of_sigmaCompact x (G := G)).image_mem_nhds
      (isOpen_interior.mem_nhds hK1)
  have hpos : 0 < μ A :=
    (measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne μ) isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.mpr hA⟩).trans_le (measure_mono interior_subset)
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
