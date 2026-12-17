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

An orbit chart of fixed size takes a fixed positive volume wherever it is
injective. Every such chart must meet a common compact set. This confines
the starting points to another compact set.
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
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
  [SMulInvariantMeasure G X μ]

variable [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
  [m.IsInvInvariant]

include μ m in
/-- In a transitive space of finite volume, points whose stabilizers avoid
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
    intro g hg h hh heq
    have hm (a : G) (ha : a ∈ interior K) : a ∈ V := interior_subset (hKV (interior_subset ha))
    have hi : h⁻¹ ∈ V := by rw [← hv]; exact inv_mem_inv.mpr (hm _ hh)
    have hgh : h⁻¹ * g = 1 := by
      apply mem_compl_thinPart_iff.mp hy _ (hsub (mul_mem_mul hi (hm _ hg)))
      rw [mul_smul]
      exact inv_smul_eq_iff.mpr heq
    exact (inv_mul_eq_one.mp hgh).symm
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
