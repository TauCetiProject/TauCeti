/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyFinite
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Convex sets are locally path-connected

A convex subset `s` of a real topological vector space is locally path-connected
(`Convex.locallyPathConnectedSpace'`), as an immediate consequence of strong local contractibility
(`Convex.stronglyLocallyContractibleSpace`).

Mathlib's `Convex.locallyPathConnectedSpace` proves this for locally convex spaces only; balanced
neighbourhoods of zero exist in every real topological vector space, so local convexity is not
needed. This covers, for instance, convex subsets of the spaces `Lᵖ` with `0 < p < 1`, which are
not locally convex. A locally finite union of closed convex sets is also locally path-connected,
since near any point only the sets containing that point contribute to the union.

A set closed under scaling by every `t ∈ [0, 1]` is preconnected
(`TauCeti.isPreconnected_of_forall_smul_mem`): it is empty, or it is star-convex about the origin.
The complement of an open rectangle in the plane is preconnected
(`TauCeti.isPreconnected_compl_Ioo_prod_Ioo`), as the union of four overlapping closed half-planes.
-/

public section

open Set
open scoped Topology

/-- A convex subset of a real topological vector space is locally path-connected. -/
theorem Convex.locallyPathConnectedSpace' {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (hs : Convex ℝ s) :
    LocallyPathConnectedSpace s :=
  have := hs.stronglyLocallyContractibleSpace
  inferInstance

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- A locally finite union of closed convex sets in a real topological vector space is
locally path-connected. -/
theorem LocallyFinite.locallyPathConnectedSpace_iUnion_of_convex {ι : Type*} {F : ι → Set E}
    (hF : LocallyFinite F) (hc : ∀ i, IsClosed (F i)) (hv : ∀ i, Convex ℝ (F i)) :
    LocallyPathConnectedSpace (⋃ i, F i) := by
  refine ⟨fun x ↦ ?_⟩
  rw [Filter.hasBasis_self]
  intro t ht
  obtain ⟨U, hU, hUt⟩ := (mem_nhds_subtype _ x t).1 ht
  -- Exclude the closed union of the members that do not contain the base point.
  have havoid := hF.iInter_compl_mem_nhds hc (x : E)
  have hb := (nhds_basis_balanced ℝ E).map ((x : E) + ·)
  rw [map_add_left_nhds_zero] at hb
  obtain ⟨W, hW, hWV⟩ := hb.mem_iff.1 (Filter.inter_mem hU havoid)
  let V := ((x : E) + ·) '' W
  have hV : V ∈ 𝓝 (x : E) := hb.mem_of_mem hW
  have hstar : StarConvex ℝ (x : E) V := by
    simpa only [add_zero] using hW.2.starConvex.add_left (x : E)
  have hlocal : (⋃ i, F i) ∩ V = ⋃ (i : {i // (x : E) ∈ F i}), F i ∩ V := by
    ext y
    constructor
    · rintro ⟨hy, hyV⟩
      obtain ⟨i, hiy⟩ := mem_iUnion.1 hy
      have hxi : (x : E) ∈ F i := by
        by_contra hi
        exact mem_iInter₂.1 (hWV hyV).2 i hi hiy
      exact mem_iUnion.2 ⟨⟨i, hxi⟩, hiy, hyV⟩
    · intro hy
      obtain ⟨i, hiy, hyV⟩ := mem_iUnion.1 hy
      exact ⟨mem_iUnion.2 ⟨i, hiy⟩, hyV⟩
  have hlocalStar : StarConvex ℝ (x : E) ((⋃ i, F i) ∩ V) := by
    rw [hlocal]
    exact starConvex_iUnion fun i ↦ ((hv i).starConvex i.property).inter hstar
  have hpath := hlocalStar.isPathConnected ⟨x.property, mem_of_mem_nhds hV⟩
  refine ⟨Subtype.val ⁻¹' V, continuous_subtypeVal.continuousAt.preimage_mem_nhds hV, ?_,
    fun y hy ↦ hUt (hWV hy).1⟩
  rw [← Subtype.preimage_coe_self_inter]
  exact hpath.preimage_coe inter_subset_left

namespace TauCeti

/-- A set closed under scaling by every `t ∈ [0, 1]` is preconnected: it is empty, or it contains
the origin and is star-convex about it (`starConvex_zero_iff`). -/
theorem isPreconnected_of_forall_smul_mem (hs : ∀ x ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ s) :
    IsPreconnected s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  have h0 : (0 : E) ∈ s := by simpa using hs x hx 0 ⟨le_rfl, zero_le_one⟩
  exact (StarConvex.isPathConnected (starConvex_zero_iff.2 fun y hy t ht₀ ht₁ ↦
    hs y hy t ⟨ht₀, ht₁⟩) h0).isConnected.isPreconnected

/-- The complement of an open rectangle in the plane is preconnected, as the union of four
closed half-planes. -/
theorem isPreconnected_compl_Ioo_prod_Ioo (a b c d : ℝ) :
    IsPreconnected (Ioo a b ×ˢ Ioo c d)ᶜ := by
  have hu : Convex ℝ (univ : Set ℝ) := convex_univ
  have h := (((convex_Iic a).prod hu).isPreconnected.union' ⟨(a, c), by simp⟩
    (hu.prod (convex_Iic c)).isPreconnected).union' ⟨(b, c), by simp⟩
    ((convex_Ici b).prod hu).isPreconnected |>.union' ⟨(b, d), by simp⟩
    (hu.prod (convex_Ici d)).isPreconnected
  convert h using 1
  ext z
  simp only [mem_compl_iff, mem_prod, mem_Ioo, mem_union, mem_Iic, mem_Ici, mem_univ, and_true,
    true_and, not_and_or, not_lt]
  tauto

end TauCeti
