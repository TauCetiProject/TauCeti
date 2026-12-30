/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.OrderFilterFan.Fan
import TauCeti.Combinatorics.Matroid.Flat.Lattice
import Mathlib.Order.Interval.Set.Nat

/-!
# Purity of the reduced order-filter fan

A reduced compatible pair `(I, C)` is maximal under componentwise inclusion precisely when
the ranks of the flats in `C` fill the open interval between the size of `I` and the rank of
the matroid. This criterion holds for finite-rank matroids even when `I` is dependent.

For a finite matroid, every cone of the reduced order-filter fan is a face of a maximal
cone of that fan. The maximal cones are exactly those of dimension one less than the rank.

See Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, §3.
-/

public section

open Set Module Submodule TauCeti TauCeti.Toric

namespace Matroid

variable {α : Type*} {M : Matroid α} {P C : Set (Set α)} {I : Set α}

namespace IsReducedOrderFilterCompatible

variable (h : M.IsReducedOrderFilterCompatible P I C)
include h

private theorem encard_lt_iff_ncard_lt_toNat {r : ℕ∞} (hr : r ≠ ⊤) :
    I.encard < r ↔ I.ncard < r.toNat := by
  have hI := encard_lt_top_iff.mp (h.encard_lt_eRank.trans_le le_top)
  rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hr, hI.cast_ncard_eq]

section Ranks

variable [M.RankFinite]

/-- The ranks in a reduced flag lie strictly between the element count and the full rank. -/
theorem image_toNat_eRk_subset_Ioo :
    (fun F ↦ (M.eRk F).toNat) '' C ⊆ Ioo I.ncard M.eRank.toNat := by
  rintro _ ⟨F, hF, rfl⟩
  constructor
  · exact (h.encard_lt_iff_ncard_lt_toNat (M.isRkFinite_set F).eRk_lt_top.ne).mp
      (h.encard_lt_eRk F hF)
  · have hlt : (⟨F, h.isFlat F hF⟩ : M.Flat) < ⊤ := by
      rw [← SetLike.coe_ssubset_coe, Flat.coe_mk, Flat.coe_top]
      exact h.ssubset_ground_of_mem F hF
    simpa only [Flat.grade_eq_toNat_eRk, Flat.coe_mk, Flat.coe_top, eRk_ground] using
      grade_strictMono (𝕆 := ℕ) hlt

/-- The number of elements plus the number of flats in a reduced compatible pair is
at most the rank of the matroid minus one. -/
theorem ncard_add_ncard_le :
    I.ncard + C.ncard ≤ M.eRank.toNat - 1 := by
  have hcard := ncard_le_ncard h.image_toNat_eRk_subset_Ioo (finite_Ioo ..)
  rw [(h.isChain.injOn_toNat_eRk h.isFlat).ncard_image, Set.ncard_Ioo_nat] at hcard
  have hi := (h.encard_lt_iff_ncard_lt_toNat (M.eRank_ne_top_iff.mpr inferInstance)).mp
    h.encard_lt_eRank
  omega

/-- The number of elements plus the number of flats in a reduced compatible pair equals
the matroid rank minus one exactly when the flag realizes every rank strictly between
the number of elements and the matroid rank. -/
theorem ncard_add_ncard_eq_iff :
    I.ncard + C.ncard = M.eRank.toNat - 1 ↔
      (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  have hcard := (h.isChain.injOn_toNat_eRk h.isFlat).ncard_image
  constructor
  · intro heq
    apply eq_of_subset_of_ncard_le h.image_toNat_eRk_subset_Ioo _ (finite_Ioo ..)
    rw [hcard, Set.ncard_Ioo_nat]
    omega
  · intro heq
    rw [heq, Set.ncard_Ioo_nat] at hcard
    have hbound := h.ncard_add_ncard_le
    omega

end Ranks

/-- A comparable flat outside the filter supplies an element below all flag members. -/
private theorem exists_insert_element (hP : M.IsOrderFilter P) {F : Set α}
    (hF : M.IsFlat F) (hFE : F ⊂ M.E) (hFP : F ∉ P) (hIF : I ⊆ F)
    (hr : I.encard < M.eRk F) (hc : ∀ G ∈ C, F ⊆ G ∨ G ⊆ F) :
    ∃ e ∉ I, M.IsReducedOrderFilterCompatible P (insert e I) C := by
  have hlt := hr.trans_le (M.eRk_le_encard F)
  obtain ⟨e, he, heI⟩ := Set.exists_of_ssubset (hIF.ssubset_of_ne fun heq ↦
    hlt.ne (congrArg encard heq))
  have hsub := insert_subset he hIF
  have hcl : M.closure (insert e I) ⊆ F := by
    simpa only [Flat.coe_closure, Flat.coe_mk] using
      SetLike.coe_subset_coe.mpr (Flat.closure_le_of_subset (F := ⟨F, hF⟩) hsub)
  have hle : (insert e I).encard ≤ M.eRk F := by
    rw [encard_insert_of_notMem heI]
    exact Order.add_one_le_of_lt hr
  have hFG (G : Set α) (hG : G ∈ C) : F ⊂ G := by
    have hn : ¬G ⊆ F := fun hGF ↦ hFP (hP.mem_of_subset (h.subset_filter hG) hF hGF hFE)
    exact ⟨(hc G hG).resolve_right hn, hn⟩
  have hstrict (G : M.Flat) (hFG : F ⊂ (G : Set α)) : (insert e I).encard < M.eRk G := by
    rcases hle.eq_or_lt with heq | hlt
    · have hfin := (encard_lt_top_iff.mp (hr.trans_le le_top)).insert e
      exact heq.trans_lt (Flat.eRk_lt_eRk_of_lt (F := ⟨F, hF⟩)
        (SetLike.coe_ssubset_coe.mp hFG) (eRk_ne_top_iff.mp (heq ▸ hfin.encard_lt_top.ne)))
    · exact hlt.trans_le (M.eRk_mono hFG.1)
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
    encard_lt_eRk := fun G hG ↦ hstrict ⟨G, h.isFlat G hG⟩ (hFG G hG) }⟩
  simpa only [Flat.coe_top, eRk_ground] using hstrict ⊤ (by rwa [Flat.coe_top])

/-- A reduced compatible pair attaining the generator bound is maximal among reduced
compatible pairs under componentwise inclusion. -/
private theorem maximal_of_ncard_add_ncard_eq [M.RankFinite]
    (heq : I.ncard + C.ncard = M.eRank.toNat - 1) :
    Maximal (fun p : Set α × Set (Set α) ↦ M.IsReducedOrderFilterCompatible P p.1 p.2)
      (I, C) := by
  refine ⟨h, ?_⟩
  rintro ⟨J, D⟩ (h' : M.IsReducedOrderFilterCompatible P J D) ⟨(hIJ : I ⊆ J), (hCD : C ⊆ D)⟩
  have hJ := encard_lt_top_iff.mp (h'.encard_lt_eRank.trans_le le_top)
  have hD : D.Finite := ((finite_Ioo ..).subset h'.image_toNat_eRk_subset_Ioo).of_finite_image
    (h'.isChain.injOn_toNat_eRk h'.isFlat)
  have hbound := h'.ncard_add_ncard_le
  have h₁ := ncard_le_ncard hIJ hJ
  have h₂ := ncard_le_ncard hCD hD
  exact ⟨(eq_of_subset_of_ncard_le hIJ (by omega) hJ).ge,
    (eq_of_subset_of_ncard_le hCD (by omega) hD).ge⟩

/-- A reduced compatible pair is maximal under componentwise inclusion exactly when its
flag realizes every rank strictly between the number of elements and the full rank. -/
theorem maximal_iff_image_toNat_eRk_eq_Ioo [M.RankFinite] (hP : M.IsOrderFilter P) :
    Maximal (fun p : Set α × Set (Set α) ↦ M.IsReducedOrderFilterCompatible P p.1 p.2)
      (I, C) ↔ (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  refine ⟨fun hmax ↦ h.image_toNat_eRk_subset_Ioo.antisymm ?_,
    fun heq ↦ h.maximal_of_ncard_add_ncard_eq (h.ncard_add_ncard_eq_iff.mpr heq)⟩
  intro k hk
  have hlo : (M.eRk (Flat.closure M I)).toNat ≤ k := by
    rw [Flat.coe_closure, eRk_closure_eq]
    exact (ENat.toNat_le_toNat (M.eRk_le_encard I)
      (h.encard_lt_eRank.trans_le le_top).ne).trans hk.1.le
  obtain ⟨F, hF, hFE, hcl, hr, hc⟩ := h.isChain.exists_isFlat_toNat_eRk_eq h.isFlat
    (Flat.closure M I) (fun G hG ↦ Flat.closure_le_of_subset (F := ⟨G, h.isFlat G hG⟩)
      (h.subset_of_mem G hG)) ⟨hlo, hk.2⟩
  rw [Flat.coe_closure] at hcl
  have hIF := (M.subset_closure I h.subset_ground).trans hcl
  have hlt := (h.encard_lt_iff_ncard_lt_toNat (M.isRkFinite_set F).eRk_lt_top.ne).mpr
    (hk.1.trans_eq hr.symm)
  by_cases hFP : F ∈ P
  · have h' := h.insert_flat hP hFP hIF hlt hc
    have hle := hmax.le_of_ge (y := (I, insert F C)) h' ⟨le_rfl, subset_insert ..⟩
    exact ⟨F, hle.2 (mem_insert ..), hr⟩
  · obtain ⟨e, he, h'⟩ := h.exists_insert_element hP hF hFE hFP hIF hlt hc
    have hle := hmax.le_of_ge (y := (insert e I, C)) h' ⟨subset_insert .., le_rfl⟩
    exact (he (hle.1 (mem_insert ..))).elim

/-- The cone of a reduced compatible pair is maximal among cones of the reduced order-filter
fan exactly when the flag realizes all ranks strictly between the element count and full rank. -/
theorem maximal_orderFilterCone_iff_image_toNat_eRk_eq_Ioo [M.Finite] (hP : M.IsOrderFilter P) :
    Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) (M.orderFilterCone I C) ↔
      (fun F ↦ (M.eRk F).toNat) '' C = Ioo I.ncard M.eRank.toNat := by
  let S := {p : Set α × Set (Set α) | M.IsReducedOrderFilterCompatible P p.1 p.2}
  let f := fun p : Set α × Set (Set α) ↦ M.orderFilterCone p.1 p.2
  have himage : (M.reducedOrderFilterFan P hP).cones = f '' S := by
    ext σ
    simp only [mem_reducedOrderFilterFan_cones_iff, mem_image, Prod.exists, S, f,
      mem_ofPred_eq, eq_comm]
  rw [himage, ← h.maximal_iff_image_toNat_eRk_eq_Ioo hP]
  exact maximal_mem_image_monotone_iff (f := f) (s := S) (a := (I, C)) h
    fun _ _ hx hy ↦
      orderFilterCone_le_iff hP hx.toIsOrderFilterCompatible hy.toIsOrderFilterCompatible

end IsReducedOrderFilterCompatible

namespace IsOrderFilter

variable [M.Finite] {σ : PointedCone ℝ (QuotientByConstants ℝ M.E)}

/-- Purity of the reduced order-filter fan. A cone of the fan is maximal if and only if
its dimension is one less than the rank of the matroid. -/
theorem maximal_mem_reducedOrderFilterFan_cones_iff_finrank_span_eq (hP : M.IsOrderFilter P)
    (hσ : σ ∈ (M.reducedOrderFilterFan P hP).cones) :
    Maximal (· ∈ (M.reducedOrderFilterFan P hP).cones) σ ↔
      finrank ℝ (span ℝ (σ : Set (QuotientByConstants ℝ M.E))) = M.eRank.toNat - 1 := by
  obtain ⟨I, C, h, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).mp hσ
  rw [h.finrank_span_orderFilterCone, h.ncard_add_ncard_eq_iff,
    h.maximal_orderFilterCone_iff_image_toNat_eRk_eq_Ioo hP]

/-- Every reduced cone is a face of a reduced cone of dimension one less than the full rank. -/
theorem exists_isFaceOf_finrank_span_eq_of_mem_reducedOrderFilterFan_cones (hP : M.IsOrderFilter P)
    (hσ : σ ∈ (M.reducedOrderFilterFan P hP).cones) :
    ∃ τ ∈ (M.reducedOrderFilterFan P hP).cones, σ.IsFaceOf τ ∧
      finrank ℝ (span ℝ (τ : Set (QuotientByConstants ℝ M.E))) = M.eRank.toNat - 1 := by
  obtain ⟨τ, hle, hmax⟩ := (M.reducedOrderFilterFan P hP).finite_cones.exists_le_maximal hσ
  exact ⟨τ, hmax.prop, (M.reducedOrderFilterFan P hP).isFaceOf_of_le hmax.prop hσ hle,
    (maximal_mem_reducedOrderFilterFan_cones_iff_finrank_span_eq hP hmax.prop).mp hmax⟩

end IsOrderFilter

end Matroid
