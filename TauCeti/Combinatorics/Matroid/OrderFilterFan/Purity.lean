/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.OrderFilterFan.Fan
import TauCeti.Combinatorics.Matroid.Flat.Lattice
import TauCeti.Order.Chain
import TauCeti.Order.Flag.Grade
import Mathlib.Order.Interval.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Purity of the reduced order-filter fan

A reduced compatible pair `(I, C)` gives a maximal cone precisely when the ranks of the
flats in `C` fill the open interval between the size of `I` and the rank of the matroid.
In particular all maximal cones have dimension one less than the rank.

Extend the chain through the closure of `I` to a flag of the graded lattice of flats.
At a missing rank, the new flat can be inserted if it belongs to the filter. Otherwise
it lies below every member of `C` and supplies an extra element for `I`. This argument
does not require `I` to be independent.

See Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, §3.
-/

public section

open Set Module Submodule TauCeti TauCeti.Toric

namespace Matroid

variable {α : Type*} {M : Matroid α} {P C : Set (Set α)} {I : Set α}

namespace IsReducedOrderFilterCompatible

variable (h : M.IsReducedOrderFilterCompatible P I C)
include h

section Ranks

variable [M.RankFinite]

/-- The ranks in a reduced flag lie strictly between the element count and the full rank. -/
theorem image_toNat_eRk_subset_Ioo :
    (fun F ↦ (M.eRk F).toNat) '' C ⊆ Ioo I.ncard M.eRank.toNat := by
  rintro _ ⟨F, hF, rfl⟩
  constructor
  · rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat (M.isRkFinite_set F).eRk_lt_top.ne,
      (encard_lt_top_iff.mp (h.encard_lt_eRank.trans_le le_top)).cast_ncard_eq]
    exact h.encard_lt_eRk F hF
  · have hlt : (⟨F, h.isFlat F hF⟩ : M.Flat) < ⊤ :=
      SetLike.coe_ssubset_coe.mp (h.ssubset_ground_of_mem F hF)
    simpa only [Flat.grade_eq_toNat_eRk, Flat.coe_mk, Flat.coe_top, eRk_ground] using
      grade_strictMono (𝕆 := ℕ) hlt

/-- A flag contains at most one flat of each rank. -/
private theorem ncard_image_toNat_eRk :
    ((fun F ↦ (M.eRk F).toNat) '' C).ncard = C.ncard := by
  have hinj : InjOn (fun F ↦ (M.eRk F).toNat) C := by
    refine IsChain.injOn_of_strictMonoOn h.isChain ?_
    intro F hF G hG hFG
    have hlt : (⟨F, h.isFlat F hF⟩ : M.Flat) < ⟨G, h.isFlat G hG⟩ :=
      SetLike.coe_ssubset_coe.mp hFG
    simpa only [Flat.grade_eq_toNat_eRk, Flat.coe_mk] using grade_strictMono (𝕆 := ℕ) hlt
  exact hinj.ncard_image

/-- Counting the distinct ranks bounds the total number of generators of a reduced cone. -/
theorem ncard_add_ncard_le :
    I.ncard + C.ncard ≤ M.eRank.toNat - 1 := by
  have hcard := ncard_le_ncard h.image_toNat_eRk_subset_Ioo (finite_Ioo ..)
  rw [h.ncard_image_toNat_eRk, Set.ncard_Ioo, Nat.card_Ioo] at hcard
  have hi := h.encard_lt_eRank
  rw [← ENat.natCast_toNat ((M.eRank_ne_top_iff).2 inferInstance),
    ← (encard_lt_top_iff.mp (hi.trans_le le_top)).cast_ncard_eq, Nat.cast_lt] at hi
  omega

/-- The generator count attains its bound precisely when no intermediate rank is missing. -/
theorem ncard_add_ncard_eq_iff :
    I.ncard + C.ncard = M.eRank.toNat - 1 ↔
      (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  constructor
  · intro heq
    apply eq_of_subset_of_ncard_le h.image_toNat_eRk_subset_Ioo _ (finite_Ioo ..)
    rw [h.ncard_image_toNat_eRk, Set.ncard_Ioo, Nat.card_Ioo]
    omega
  · intro heq
    have hcard := h.ncard_image_toNat_eRk
    rw [heq, Set.ncard_Ioo, Nat.card_Ioo] at hcard
    have hbound := h.ncard_add_ncard_le
    omega

/-- Interpolate a proper flat of the given rank comparable with the entire flag. -/
private theorem exists_comparable_flat {k : ℕ} (hk : k ∈ Ioo I.ncard M.eRank.toNat) :
    ∃ F : Set α, M.IsFlat F ∧ F ⊂ M.E ∧ I ⊆ F ∧ (M.eRk F).toNat = k ∧
      ∀ G ∈ C, F ⊆ G ∨ G ⊆ F := by
  let D := {F : M.Flat | (F : Set α) ∈ C}
  have hD : IsChain (· ≤ ·) D := by
    intro F hF G hG _
    exact (h.isChain.total hF hG).imp SetLike.coe_subset_coe.mp SetLike.coe_subset_coe.mp
  have hchain : IsChain (· ≤ ·) (insert (Flat.closure M I) D) :=
    hD.insert fun F hF _ ↦ .inl (Flat.closure_le_of_subset (h.subset_of_mem F hF))
  obtain ⟨L, hL⟩ := hchain.exists_subset_flag
  have hI : Flat.closure M I ∈ L := hL (mem_insert ..)
  have hlo : grade ℕ (Flat.closure M I) < k := by
    rw [Flat.grade_eq_toNat_eRk, Flat.coe_closure, eRk_closure_eq]
    exact (ENat.toNat_le_toNat (M.eRk_le_encard I)
      (h.encard_lt_eRank.trans_le le_top).ne).trans_lt hk.1
  have hhi : k < grade ℕ (⊤ : M.Flat) := by
    simpa only [Flat.grade_eq_toNat_eRk, Flat.coe_top, eRk_ground] using hk.2
  obtain ⟨F, hF, hr⟩ := L.exists_mem_grade_eq hI L.top_mem hlo.le hhi.le
  have hIF := (L.le_or_le hI hF).resolve_right fun hle ↦
    hlo.not_ge (hr ▸ grade_mono hle)
  have hFE : F < ⊤ := lt_top_iff_ne_top.mpr fun he ↦ hhi.ne (hr.symm.trans (congrArg _ he))
  refine ⟨F, F.isFlat, SetLike.coe_ssubset_coe.mpr hFE,
    (Flat.closure_le_iff h.subset_ground).mp hIF, (Flat.grade_eq_toNat_eRk F).symm.trans hr, ?_⟩
  intro G hG
  have hGL : (⟨G, h.isFlat G hG⟩ : M.Flat) ∈ L := hL (mem_insert_of_mem _ hG)
  exact (L.le_or_le hF hGL).imp SetLike.coe_subset_coe.mpr SetLike.coe_subset_coe.mpr

end Ranks

/-- Inserting a comparable filter flat above the element count preserves reduced compatibility. -/
private theorem insert_flat (hP : M.IsOrderFilter P) {F : Set α} (hFP : F ∈ P)
    (hIF : I ⊆ F) (hr : I.encard < M.eRk F) (hc : ∀ G ∈ C, F ⊆ G ∨ G ⊆ F) :
    M.IsReducedOrderFilterCompatible P I (insert F C) where
  isChain := h.isChain.insert fun G hG _ ↦ hc G hG
  subset_ground := h.subset_ground
  subset_filter := insert_subset hFP h.subset_filter
  isFlat G hG := hP.isFlat G (insert_subset hFP h.subset_filter hG)
  subset_of_mem := forall_mem_insert.mpr ⟨hIF, h.subset_of_mem⟩
  ssubset_ground_of_mem G hG := hP.ssubset_ground G (insert_subset hFP h.subset_filter hG)
  closure_notMem := h.closure_notMem
  closure_ne_ground := h.closure_ne_ground
  encard_lt_eRank := h.encard_lt_eRank
  encard_lt_eRk := forall_mem_insert.mpr ⟨hr, h.encard_lt_eRk⟩

/-- A comparable flat outside the filter supplies an element below all flag members. -/
private theorem exists_insert_element [M.RankFinite] (hP : M.IsOrderFilter P) {F : Set α}
    (hF : M.IsFlat F) (hFE : F ⊂ M.E) (hFP : F ∉ P) (hIF : I ⊆ F)
    (hr : I.encard < M.eRk F) (hc : ∀ G ∈ C, F ⊆ G ∨ G ⊆ F) :
    ∃ e ∉ I, M.IsReducedOrderFilterCompatible P (insert e I) C := by
  have hlt := hr.trans_le (M.eRk_le_encard F)
  obtain ⟨e, he, heI⟩ := Set.exists_of_ssubset (hIF.ssubset_of_ne fun heq ↦
    hlt.ne (congrArg encard heq))
  have hsub := insert_subset he hIF
  have hcl : M.closure (insert e I) ⊆ F := (M.closure_subset_closure hsub).trans_eq hF.closure
  have hle : (insert e I).encard ≤ M.eRk F := by
    rw [encard_insert_of_notMem heI]
    exact Order.add_one_le_of_lt hr
  have hFG (G : Set α) (hG : G ∈ C) : F ⊂ G := by
    have hn : ¬G ⊆ F := fun hGF ↦ hFP (hP.mem_of_subset (h.subset_filter hG) hF hGF hFE)
    exact ⟨(hc G hG).resolve_right hn, hn⟩
  have hfinite := M.isRkFinite_set F
  refine ⟨e, heI, {
    isChain := h.isChain
    subset_ground := hsub.trans hFE.1
    subset_filter := h.subset_filter
    isFlat := h.isFlat
    subset_of_mem := fun G hG ↦ hsub.trans (hFG G hG).1
    ssubset_ground_of_mem := h.ssubset_ground_of_mem
    closure_notMem := fun hm ↦ hFP (hP.mem_of_subset hm hF hcl hFE)
    closure_ne_ground := fun heq ↦ hFE.2 (heq ▸ hcl)
    encard_lt_eRank := ?_
    encard_lt_eRk := ?_ }⟩
  · rw [← eRk_ground]
    exact hle.trans_lt (Flat.eRk_lt_eRk_of_lt (F := ⟨F, hF⟩) (G := ⊤)
      (SetLike.coe_ssubset_coe.mp hFE) hfinite)
  · intro G hG
    exact hle.trans_lt (Flat.eRk_lt_eRk_of_lt (F := ⟨F, hF⟩) (G := ⟨G, h.isFlat G hG⟩)
      (SetLike.coe_ssubset_coe.mp (hFG G hG)) hfinite)

variable [M.Finite] (hP : M.IsOrderFilter P)

/-- Maximality rules out gaps in the flag above the element count. -/
private theorem image_toNat_eRk_eq_Ioo_of_maximal
    (hmax : Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) (M.orderFilterCone I C)) :
    (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  refine h.image_toNat_eRk_subset_Ioo.antisymm ?_
  intro k hk
  obtain ⟨F, hF, hFE, hIF, hr, hc⟩ := h.exists_comparable_flat hk
  have hlt : I.encard < M.eRk F := by
    rw [← h.finite_elements.cast_ncard_eq,
      ← ENat.natCast_toNat (M.isRkFinite_set F).eRk_lt_top.ne, Nat.cast_lt, hr]
    exact hk.1
  have hext {J : Set α} {D : Set (Set α)} (h' : M.IsReducedOrderFilterCompatible P J D)
      (hIJ : I ⊆ J) (hCD : C ⊆ D) : J ⊆ I ∧ D ⊆ C := by
    have hmem := (mem_reducedOrderFilterFan_cones_iff hP).2 ⟨J, D, h', rfl⟩
    exact (orderFilterCone_le_iff hP h'.toIsOrderFilterCompatible
      h.toIsOrderFilterCompatible).mp (hmax.le_of_ge hmem (h'.isFaceOf_orderFilterCone hIJ hCD).le)
  by_cases hFP : F ∈ P
  · have h' := h.insert_flat hP hFP hIF hlt hc
    exact ⟨F, (hext h' Subset.rfl (subset_insert ..)).2 (mem_insert ..), hr⟩
  · obtain ⟨e, he, h'⟩ := h.exists_insert_element hP hF hFE hFP hIF hlt hc
    exact (he ((hext h' (subset_insert ..) Subset.rfl).1 (mem_insert ..))).elim

/-- A reduced cone of dimension one less than the full rank admits no strict enlargement. -/
private theorem maximal_of_ncard_add_ncard_eq (heq : I.ncard + C.ncard = M.eRank.toNat - 1) :
    Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) (M.orderFilterCone I C) := by
  refine ⟨(mem_reducedOrderFilterFan_cones_iff hP).2 ⟨I, C, h, rfl⟩, ?_⟩
  intro τ hτ hle
  obtain ⟨J, D, h', rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).mp hτ
  obtain ⟨hIJ, hCD⟩ := (orderFilterCone_le_iff hP h.toIsOrderFilterCompatible
    h'.toIsOrderFilterCompatible).mp hle
  have hbound := h'.ncard_add_ncard_le
  have h₁ := ncard_le_ncard hIJ h'.finite_elements
  have h₂ := ncard_le_ncard hCD h'.finite_flag
  rw [eq_of_subset_of_ncard_le hIJ (by omega) h'.finite_elements,
    eq_of_subset_of_ncard_le hCD (by omega) h'.finite_flag]

/-- A reduced compatible pair gives a maximal cone exactly when its flag realizes every
rank strictly between the number of elements and the full rank. -/
theorem maximal_iff_image_toNat_eRk_eq_Ioo :
    Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) (M.orderFilterCone I C) ↔
      (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  exact ⟨h.image_toNat_eRk_eq_Ioo_of_maximal hP,
    fun heq ↦ h.maximal_of_ncard_add_ncard_eq hP (h.ncard_add_ncard_eq_iff.mpr heq)⟩

end IsReducedOrderFilterCompatible

variable [M.Finite] {σ : PointedCone ℝ (QuotientByConstants ℝ M.E)}

/-- For a loopless matroid on a nonempty ground set, the reduced fan contains the zero
cone, even in rank one. -/
theorem bot_mem_reducedOrderFilterFan_cones [M.Loopless] (hP : M.IsOrderFilter P)
    (hE : M.E.Nonempty) : ⊥ ∈ (M.reducedOrderFilterFan P hP).cones := by
  refine (mem_reducedOrderFilterFan_cones_iff hP).mpr
    ⟨∅, ∅, ⟨hP.compatible_empty hE, ?_, by simp⟩, M.orderFilterCone_empty.symm⟩
  obtain ⟨e, he⟩ := hE
  have hle := M.eRk_le_eRank {e}
  rw [eRk_singleton_eq he] at hle
  exact encard_empty.trans_lt (zero_lt_one.trans_le hle)

/-- Purity of the reduced order-filter fan. A cone of the fan is maximal if and only if
its dimension is one less than the rank of the matroid. -/
theorem maximal_reducedOrderFilterFan_iff_finrank_span_eq (hP : M.IsOrderFilter P)
    (hσ : σ ∈ (M.reducedOrderFilterFan P hP).cones) :
    Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) σ ↔
      finrank ℝ (span ℝ (σ : Set (QuotientByConstants ℝ M.E))) = M.eRank.toNat - 1 := by
  obtain ⟨I, C, h, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).mp hσ
  rw [h.finrank_span_orderFilterCone, h.ncard_add_ncard_eq_iff,
    h.maximal_iff_image_toNat_eRk_eq_Ioo hP]

/-- Every reduced cone is a face of a reduced cone of dimension one less than the full rank. -/
theorem exists_isFaceOf_finrank_span_eq_of_mem_reducedOrderFilterFan (hP : M.IsOrderFilter P)
    (hσ : σ ∈ (M.reducedOrderFilterFan P hP).cones) :
    ∃ τ ∈ (M.reducedOrderFilterFan P hP).cones, σ.IsFaceOf τ ∧
      finrank ℝ (span ℝ (τ : Set (QuotientByConstants ℝ M.E))) = M.eRank.toNat - 1 := by
  obtain ⟨τ, hle, hmax⟩ := (M.reducedOrderFilterFan P hP).finite_cones.exists_le_maximal hσ
  exact ⟨τ, hmax.prop, (M.reducedOrderFilterFan P hP).isFaceOf_of_le hmax.prop hσ hle,
    (maximal_reducedOrderFilterFan_iff_finrank_span_eq hP hmax.prop).mp hmax⟩

end Matroid
