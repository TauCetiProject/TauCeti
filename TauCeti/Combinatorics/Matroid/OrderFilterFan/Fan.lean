/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import TauCeti.Combinatorics.Matroid.OrderFilterFan.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator
import TauCeti.Order.Chain

/-!
# The fan of a matroid order filter

Two cones of an order filter meet in the cone of their common elements and common flats.
The positive flag coefficients can be detected from strict upper level sets of a representative
weight. This gives the intersection property in the quotient by constants, and the compatible
pairs therefore define a finite regular fan for a finite matroid. The additional strict rank
inequality defines the reduced order-filter fan as a regular subfan.

See Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, Proposition 3.3.
-/

public noncomputable section

open Set Module Submodule Function TauCeti TauCeti.Toric

namespace Matroid

variable {α : Type*} {M : Matroid α} {P C D : Set (Set α)} {I J : Set α}

section Weights

variable [Fintype C]

/-- A representative weight given by an element coefficient function and the sum of the
weighted indicators of the flag. -/
private def pairWeight (a : α → ℝ) (b : C → ℝ) (e : α) : ℝ :=
  a e + ∑ F : C, F.val.indicator (fun _ ↦ b F) e

/-- The quotient of the representative weight is the conical combination when the element
coefficients vanish outside `I`. -/
private theorem mk_pairWeight_eq_sum [Fintype I] (a : α → ℝ) (b : C → ℝ)
    (ha : ∀ e ∉ I, a e = 0) :
    Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a b e.val) =
      ∑ x : I ⊕ C,
        Sum.elim (fun i : I ↦ a i.val) b x • M.orderFilterGenerator ℝ I C x := by
  classical
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, orderFilterGenerator_inl,
    orderFilterGenerator_inr, indicatorClass_def]
  simp only [← mkQ_apply, ← map_smul, ← map_sum, ← map_add]
  congr 1
  funext e
  simp only [pairWeight, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp_rw [Set.smul_indicator_one_apply, ← Set.indicator_comp_right, Function.comp_def]
  congr 1
  rw [Finset.sum_set_coe (f := fun i : α ↦
    (Subtype.val ⁻¹' ({i} : Set α) : Set M.E).indicator (fun _ ↦ a i) e) I]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_ite_eq,
    Set.mem_toFinset]
  by_cases he : e.val ∈ I <;> simp [he, ha]

private theorem exists_pairWeight_of_mem [Finite I] {x : QuotientByConstants ℝ M.E}
    (hx : x ∈ M.orderFilterCone I C) :
    ∃ (a : α → ℝ) (b : C → ℝ), (∀ e, 0 ≤ a e) ∧ (∀ e ∉ I, a e = 0) ∧
      (∀ F, 0 ≤ b F) ∧ Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a b e.val) = x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨c, hc, rfl⟩ := mem_orderFilterCone_iff.mp hx
  let a (e : α) := if he : e ∈ I then c (.inl ⟨e, he⟩) else 0
  let b (F : C) := c (.inr F)
  have ha (e : α) (he : e ∉ I) : a e = 0 := by simp [a, he]
  refine ⟨a, b, fun e ↦ ?_, ha, fun F ↦ hc (.inr F), ?_⟩
  · by_cases he : e ∈ I <;> simp [a, he, hc]
  · rw [mk_pairWeight_eq_sum (M := M) a b ha]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | inl i => simp [a]
    | inr F => rfl

variable (h : M.IsOrderFilterCompatible P I C) {a : α → ℝ} {b : C → ℝ}
    (ha : ∀ e, 0 ≤ a e) (ha0 : ∀ e ∉ I, a e = 0) (hb : ∀ F, 0 ≤ b F)

include h ha ha0 hb

/-- When the first point has zero element coefficient, its weight is at most that of the
second exactly when no positive flat indicator separates them in the opposite direction. -/
private theorem pairWeight_le_iff {e f : α} (he : a e = 0) :
    pairWeight a b e ≤ pairWeight a b f ↔
      ∀ G : C, 0 < b G → e ∈ G.val → f ∈ G.val := by
  classical
  let S : Finset C := Finset.univ.filter (fun G ↦ 0 < b G)
  let T := S.map (Function.Embedding.subtype (· ∈ C))
  let c (G : Set α) := if hG : G ∈ C then b ⟨G, hG⟩ else 0
  have hT : IsChain (· ⊆ ·) (T : Set (Set α)) := h.isChain.mono (by
    intro G hG
    obtain ⟨g, -, rfl⟩ := Finset.mem_map.mp hG
    exact g.property)
  have hc : ∀ G ∈ T, 0 < c G := by
    intro G hG
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hG
    simpa [c, g.property] using (Finset.mem_filter.mp hg).2
  have hsum (x : α) : (∑ G ∈ T, G.indicator (fun _ ↦ c G)) x =
      ∑ G : C, G.val.indicator (fun _ ↦ b G) x := by
    simp only [Finset.sum_apply, T, Finset.sum_map, Function.Embedding.subtype_apply]
    dsimp [c]
    simp only [Subtype.coe_prop, dite_true, S, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro G _
    rcases (hb G).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [hp]
  have hcmp : (∑ G : C, G.val.indicator (fun _ ↦ b G) e) ≤
      ∑ G : C, G.val.indicator (fun _ ↦ b G) f ↔
      ∀ G : C, 0 < b G → e ∈ G.val → f ∈ G.val := by
    rw [← hsum e, ← hsum f, hT.sum_indicator_apply_le_iff hc]
    constructor
    · intro hle G hG heG
      exact hle G.val (Finset.mem_map.mpr ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩,
        rfl⟩) heG
    · intro hle G hG heG
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hG
      exact hle g (Finset.mem_filter.mp hg).2 heG
  rw [pairWeight, pairWeight, he, zero_add]
  constructor
  · intro hle G hG heG
    by_contra hfG
    have hfI : f ∉ I := fun hfI ↦ hfG (h.subset_of_mem G G.property hfI)
    rw [ha0 _ hfI, zero_add] at hle
    exact hfG (hcmp.mp hle G hG heG)
  · intro hle
    linarith [hcmp.mpr hle, ha f]

/-- A positive coefficient on a flag flat strictly separates weights inside and outside it. -/
private theorem pairWeight_lt_of_mem_notMem {F : C} (hF : 0 < b F) {e f : α}
    (he : e ∈ F.val) (hf : f ∉ F.val) : pairWeight a b f < pairWeight a b e := by
  have hfi : f ∉ I := fun hfI ↦ hf (h.subset_of_mem F F.property hfI)
  have hc := pairWeight_le_iff (a := fun _ ↦ 0) h (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
    hb (e := e) (f := f) rfl
  have hs : pairWeight (fun _ ↦ 0) b f < pairWeight (fun _ ↦ 0) b e :=
    lt_of_not_ge (fun hle ↦ hf (hc.mp hle F hF he))
  simp only [pairWeight, zero_add] at hs
  rw [pairWeight, pairWeight, ha0 _ hfi, zero_add]
  linarith [ha e]

/-- A proper flat in the filter which strictly separates a representative weight must be one
of the positive flag members. -/
private theorem exists_pos_of_strictCut (hP : M.IsOrderFilter P) [M.Finite] {F : Set α}
    (hF : F ∈ P) (hcut : ∀ e ∈ F, ∀ f ∈ M.E \ F, pairWeight a b f < pairWeight a b e) :
    ∃ G : C, G.val = F ∧ 0 < b G := by
  have hFproper := hP.ssubset_ground F hF
  have hn : (F \ I).Nonempty := by
    rw [Set.sdiff_nonempty]
    intro hFI
    exact h.closure_notMem (hP.mem_of_subset hF (M.isFlat_closure I)
      (hFI.trans (M.subset_closure I h.subset_ground))
      ((M.closure_subset_ground I).ssubset_of_ne h.closure_ne_ground))
  obtain ⟨e, ⟨heF, heI⟩, hmin⟩ := Set.exists_min_image (F \ I) (pairWeight a b)
    ((M.ground_finite.subset hFproper.1).sdiff) hn
  let K := {G : Set α | ∃ g : C, g.val = G ∧ 0 < b g ∧ e ∈ g.val}
  have hKC : K ⊆ C := by rintro G ⟨g, rfl, -, -⟩; exact g.property
  have hKne : K.Nonempty := by
    obtain ⟨f, hfE, hfF⟩ := exists_of_ssubset hFproper
    have hlt := hcut e heF f ⟨hfE, hfF⟩
    have he := (pairWeight_le_iff h ha ha0 hb (e := e) (f := f) (ha0 _ heI)).not.mp hlt.not_ge
    push Not at he
    obtain ⟨g, hbg, heg, -⟩ := he
    exact ⟨g.val, g, rfl, hbg, heg⟩
  have hCfin := h.finite_flag
  obtain ⟨G, ⟨g, rfl, hbg, heg⟩, hleast⟩ :=
    (h.isChain.mono hKC).exists_isLeast (hCfin.subset hKC) hKne
  refine ⟨g, Subset.antisymm ?_ ?_, hbg⟩
  · intro f hfg
    by_contra hfF
    have hle : pairWeight a b e ≤ pairWeight a b f :=
      (pairWeight_le_iff h ha ha0 hb (ha0 _ heI)).2
        (fun t ht het ↦ hleast ⟨t, rfl, ht, het⟩ hfg)
    exact hle.not_gt (hcut e heF f ⟨(h.ssubset_ground_of_mem g g.property).1 hfg, hfF⟩)
  · intro f hfF
    by_contra hfg
    have hfI : f ∉ I := fun hfI ↦ hfg (h.subset_of_mem g g.property hfI)
    exact (hmin f ⟨hfF, hfI⟩).not_gt (pairWeight_lt_of_mem_notMem h ha ha0 hb hbg heg hfg)

omit [Fintype C] ha ha0 hb in
/-- There exists a point outside the element set belonging to every flag member with positive
coefficient. The ground set is used when all flag coefficients vanish. -/
private theorem exists_mem_all_pos_notMem [M.Finite] :
    ∃ e ∈ M.E \ I, ∀ F : C, 0 < b F → e ∈ F.val := by
  let K := {G : Set α | ∃ g : C, g.val = G ∧ 0 < b g}
  have hKC : K ⊆ C := by rintro G ⟨g, rfl, _⟩; exact g.property
  rcases K.eq_empty_or_nonempty with hK | hK
  · obtain ⟨e, heE, heI⟩ := exists_of_ssubset h.ssubset_ground
    refine ⟨e, ⟨heE, heI⟩, fun g hg ↦ ?_⟩
    have : g.val ∈ K := ⟨g, rfl, hg⟩
    simp [hK] at this
  · have hCfin := h.finite_flag
    obtain ⟨G, ⟨g, rfl, _⟩, hleast⟩ :=
      (h.isChain.mono hKC).exists_isLeast (hCfin.subset hKC) hK
    obtain ⟨e, heg, heI⟩ := exists_of_ssubset (h.ssubset_of_mem g.property)
    exact ⟨e, ⟨(h.ssubset_ground_of_mem g g.property).1 heg, heI⟩,
      fun t ht ↦ hleast ⟨t, rfl, ht⟩ heg⟩

end Weights

section Intersection

variable [M.Finite] [Fintype C] [Fintype D]
  {a a' : α → ℝ} {b : C → ℝ} {b' : D → ℝ}

omit [M.Finite] in
private theorem pairWeight_le_congr
    (heq : (Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a b e.val) :
      QuotientByConstants ℝ M.E) = Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a' b' e.val))
    {e f : α} (he : e ∈ M.E) (hf : f ∈ M.E) :
    pairWeight a b e ≤ pairWeight a b f ↔ pairWeight a' b' e ≤ pairWeight a' b' f := by
  have hd := sub_eq_sub_of_quotientByConstants_mk_eq heq ⟨e, he⟩ ⟨f, hf⟩
  constructor <;> intro hle <;> linarith

variable (hP : M.IsOrderFilter P) (h : M.IsOrderFilterCompatible P I C)
  (h' : M.IsOrderFilterCompatible P J D) (ha : ∀ e, 0 ≤ a e) (ha0 : ∀ e ∉ I, a e = 0)
  (hb : ∀ F, 0 ≤ b F) (ha' : ∀ e, 0 ≤ a' e) (ha0' : ∀ e ∉ J, a' e = 0)
  (hb' : ∀ F, 0 ≤ b' F)

include hP h h' ha ha0 hb ha' ha0' hb'

private theorem exists_pos_of_pairWeight_eq
    (heq : (Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a b e.val) :
      QuotientByConstants ℝ M.E) = Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a' b' e.val))
    {F : C} (hF : 0 < b F) :
    ∃ G : D, G.val = F.val ∧ 0 < b' G := by
  apply exists_pos_of_strictCut h' ha' ha0' hb' hP (h.subset_filter F.property)
  intro e he f hf
  have hl := pairWeight_lt_of_mem_notMem h ha ha0 hb hF he hf.2
  have hc := pairWeight_le_congr (e := e) (f := f) heq
    ((h.ssubset_ground_of_mem F F.property).1 he) hf.1
  exact lt_of_not_ge fun hle ↦ hl.not_ge (hc.2 hle)

private theorem mem_of_pos_element_of_pairWeight_eq
    (heq : (Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a b e.val) :
      QuotientByConstants ℝ M.E) = Submodule.Quotient.mk (fun e : M.E ↦ pairWeight a' b' e.val))
    {e : I} (he : 0 < a e.val) : e.val ∈ J := by
  classical
  obtain ⟨f, ⟨hfE, hfI⟩, hfall⟩ := exists_mem_all_pos_notMem (b := b) h
  have hsum : (∑ G : C, G.val.indicator (fun _ ↦ b G) f) =
      ∑ G : C, G.val.indicator (fun _ ↦ b G) e.val := by
    apply Finset.sum_congr rfl
    intro G _
    rcases (hb G).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [hfall G hp, h.subset_of_mem G G.property e.property]
  have hl : pairWeight a b f < pairWeight a b e.val := by
    rw [pairWeight, pairWeight, ha0 _ hfI, zero_add, hsum]
    linarith
  by_contra heJ
  have hle : pairWeight a' b' e.val ≤ pairWeight a' b' f := by
    refine (pairWeight_le_iff h' ha' ha0' hb' (ha0' _ heJ)).2 ?_
    intro G hG _
    obtain ⟨F, hFG, hF⟩ :=
      exists_pos_of_pairWeight_eq hP h' h ha' ha0' hb' ha ha0 hb heq.symm hG
    exact hFG ▸ hfall F hF
  have hc := pairWeight_le_congr (e := e.val) (f := f) heq (h.subset_ground e.property) hfE
  exact hl.not_ge (hc.2 hle)

end Intersection

/-- Cones of two compatible pairs for an order filter intersect in the cone of their common
elements and common flats. -/
theorem orderFilterCone_inf [M.Finite] (hP : M.IsOrderFilter P)
    (h : M.IsOrderFilterCompatible P I C) (h' : M.IsOrderFilterCompatible P J D) :
    M.orderFilterCone I C ⊓ M.orderFilterCone J D = M.orderFilterCone (I ∩ J) (C ∩ D) := by
  classical
  let := h.finite_elements.fintype
  let := h.finite_flag.fintype
  let := h'.finite_elements.fintype
  let := h'.finite_flag.fintype
  refine le_antisymm ?_ (le_inf (h.isFaceOf_orderFilterCone inter_subset_left inter_subset_left).le
    (h'.isFaceOf_orderFilterCone inter_subset_right inter_subset_right).le)
  intro x hx
  obtain ⟨a, b, ha, ha0, hb, heq⟩ := exists_pairWeight_of_mem hx.1
  obtain ⟨a', b', ha', ha0', hb', heq'⟩ := exists_pairWeight_of_mem hx.2
  have he := heq.trans heq'.symm
  rw [orderFilterCone_def,
    M.range_orderFilterGenerator_eq_image ℝ inter_subset_left inter_subset_left,
    PointedCone.mem_hull_image_iff_sum]
  refine ⟨Sum.elim (fun i : I ↦ a i.val) b, ?_, ?_,
    (mk_pairWeight_eq_sum (M := M) a b ha0).symm.trans heq⟩
  · intro z hz
    cases z with
    | inl e =>
      by_contra hne
      have hp : 0 < a e.val := lt_of_le_of_ne (ha _) (Ne.symm hne)
      exact hz ⟨e.property,
        mem_of_pos_element_of_pairWeight_eq hP h h' ha ha0 hb ha' ha0' hb' he hp⟩
    | inr F =>
      by_contra hne
      have hp : 0 < b F := lt_of_le_of_ne (hb F) (Ne.symm hne)
      obtain ⟨G, hGF, _⟩ := exists_pos_of_pairWeight_eq hP h h' ha ha0 hb ha' ha0' hb' he hp
      exact hz ⟨F.property, hGF ▸ G.property⟩
  · intro z
    cases z with
    | inl e => exact ha e.val
    | inr F => exact hb F

/-- Inclusion of cones of compatible pairs is equivalent to inclusion of both the element
sets and the flags. In particular a cone determines its compatible pair. -/
theorem orderFilterCone_le_iff [M.Finite] (hP : M.IsOrderFilter P)
    (h : M.IsOrderFilterCompatible P I C) (h' : M.IsOrderFilterCompatible P J D) :
    M.orderFilterCone I C ≤ M.orderFilterCone J D ↔ I ⊆ J ∧ C ⊆ D := by
  constructor
  · intro hle
    have heq : M.orderFilterCone I C = M.orderFilterCone (I ∩ J) (C ∩ D) :=
      (inf_eq_left.mpr hle).symm.trans (orderFilterCone_inf hP h h')
    have hm (x : I ⊕ C) : Sum.elim (fun i : I ↦ i.val ∈ I ∩ J)
        (fun F : C ↦ F.val ∈ C ∩ D) x := by
      have hx := M.orderFilterGenerator_mem_orderFilterCone x
      rw [heq, orderFilterCone_def,
        M.range_orderFilterGenerator_eq_image ℝ inter_subset_left inter_subset_left] at hx
      exact (PointedCone.apply_mem_hull_image_iff
        (h.linearIndependent_orderFilterGenerator ℝ)).1 hx
    exact ⟨fun i hi ↦ (hm (.inl ⟨i, hi⟩)).2, fun F hF ↦ (hm (.inr ⟨F, hF⟩)).2⟩
  · rintro ⟨hIJ, hCD⟩
    exact (h'.isFaceOf_orderFilterCone hIJ hCD).le

/-- The unreduced fan of an order filter of a finite matroid, formed by the cones of all
compatible pairs in the weight space modulo constants. -/
def orderFilterFan (M : Matroid α) [M.Finite] (P : Set (Set α)) (hP : M.IsOrderFilter P) :
    Fan (quotientByConstantsIntCast M.E) where
  lattice := by
    have := M.ground_finite.to_subtype
    exact isIntegralLattice_quotientByConstantsIntCast M.E
  cones := {σ | ∃ I C, M.IsOrderFilterCompatible P I C ∧ σ = M.orderFilterCone I C}
  finite_cones := by
    refine ((M.ground_finite.powerset.prod M.ground_finite.powerset.powerset).image
      (fun p : Set α × Set (Set α) ↦ M.orderFilterCone p.1 p.2)).subset ?_
    rintro σ ⟨I, C, h, rfl⟩
    exact ⟨(I, C), ⟨h.subset_ground, fun F hF ↦ (h.ssubset_ground_of_mem F hF).1⟩, rfl⟩
  isToricCone := by
    rintro σ ⟨I, C, h, rfl⟩
    exact h.isRegularCone_orderFilterCone.toIsToricCone
  mem_of_isFaceOf := by
    rintro σ τ ⟨I, C, h, rfl⟩ hτ
    obtain ⟨J, hJI, D, hDC, rfl⟩ := exists_orderFilterCone_eq_of_isFaceOf hτ
    exact ⟨J, D, h.mono hP hJI hDC, rfl⟩
  inf_isFaceOf_left := by
    rintro σ τ ⟨I, C, h, rfl⟩ ⟨J, D, h', rfl⟩
    rw [orderFilterCone_inf hP h h']
    exact h.isFaceOf_orderFilterCone inter_subset_left inter_subset_left

/-- The cones of an order-filter fan are precisely the cones of compatible pairs. -/
@[simp] theorem mem_orderFilterFan_cones_iff [M.Finite] (hP : M.IsOrderFilter P)
    {σ : PointedCone ℝ (QuotientByConstants ℝ M.E)} :
    σ ∈ (M.orderFilterFan P hP).cones ↔ ∃ I C, M.IsOrderFilterCompatible P I C ∧
      σ = M.orderFilterCone I C := (Iff.rfl)

/-- Every cone of the order-filter fan is regular. -/
theorem isRegular_orderFilterFan [M.Finite] (hP : M.IsOrderFilter P) :
    (M.orderFilterFan P hP).IsRegular := by
  rw [Fan.isRegular_iff]
  intro σ hσ
  obtain ⟨I, C, h, rfl⟩ := (mem_orderFilterFan_cones_iff hP).1 hσ
  exact h.isRegularCone_orderFilterCone

/-- A reduced compatible pair additionally requires the number of elements to be strictly
less than the rank of the smallest flag flat, or the rank of the ground set for the empty flag.
The rank inequalities are stated for every member of the flag and for the ground set. -/
structure IsReducedOrderFilterCompatible (M : Matroid α) (P : Set (Set α)) (I : Set α)
    (C : Set (Set α)) : Prop extends M.IsOrderFilterCompatible P I C where
  /-- The element count is strictly less than the rank of the ground set. -/
  encard_lt_eRank : I.encard < M.eRank
  /-- The element count is strictly less than the rank of each member of the flag. -/
  encard_lt_eRk : ∀ F ∈ C, I.encard < M.eRk F

/-- The extra rank inequalities for reduced compatible pairs persist under deletion. -/
theorem IsReducedOrderFilterCompatible.mono (h : M.IsReducedOrderFilterCompatible P I C)
    (hP : M.IsOrderFilter P) (hJI : J ⊆ I) (hDC : D ⊆ C) :
    M.IsReducedOrderFilterCompatible P J D where
  toIsOrderFilterCompatible := h.toIsOrderFilterCompatible.mono hP hJI hDC
  encard_lt_eRank := (encard_le_encard hJI).trans_lt h.encard_lt_eRank
  encard_lt_eRk F hF := (encard_le_encard hJI).trans_lt (h.encard_lt_eRk F (hDC hF))

/-- Inserting a flat of the order filter into `C` preserves reduced compatibility if the flat
contains `I`, has rank strictly greater than the cardinality of `I`, and is comparable with
every member of `C`. -/
theorem IsReducedOrderFilterCompatible.insert_flat (h : M.IsReducedOrderFilterCompatible P I C)
    (hP : M.IsOrderFilter P) {F : Set α} (hFP : F ∈ P)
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

/-- The reduced fan of an order filter, the subfan of the unreduced fan whose compatible
pairs satisfy the additional strict rank inequalities. -/
def reducedOrderFilterFan (M : Matroid α) [M.Finite] (P : Set (Set α)) (hP : M.IsOrderFilter P) :
    Fan (quotientByConstantsIntCast M.E) :=
  (M.orderFilterFan P hP).subfan
    {σ | ∃ I C, M.IsReducedOrderFilterCompatible P I C ∧ σ = M.orderFilterCone I C}
    (by
      rintro σ ⟨I, C, h, rfl⟩
      exact (mem_orderFilterFan_cones_iff hP).2 ⟨I, C, h.toIsOrderFilterCompatible, rfl⟩)
    (by
      rintro σ τ ⟨I, C, h, rfl⟩ hτ
      obtain ⟨J, hJI, D, hDC, rfl⟩ := exists_orderFilterCone_eq_of_isFaceOf hτ
      exact ⟨J, D, h.mono hP hJI hDC, rfl⟩)

/-- The reduced fan consists exactly of the cones of reduced compatible pairs. -/
@[simp] theorem mem_reducedOrderFilterFan_cones_iff [M.Finite] (hP : M.IsOrderFilter P)
    {σ : PointedCone ℝ (QuotientByConstants ℝ M.E)} :
    σ ∈ (M.reducedOrderFilterFan P hP).cones ↔
      ∃ I C, M.IsReducedOrderFilterCompatible P I C ∧ σ = M.orderFilterCone I C := (Iff.rfl)

/-- For a finite matroid, the zero cone belongs to the reduced order-filter fan exactly
when the flat of loops lies outside the filter and the matroid has positive rank. -/
theorem IsOrderFilter.bot_mem_reducedOrderFilterFan_cones_iff [M.Finite]
    (hP : M.IsOrderFilter P) :
    ⊥ ∈ (M.reducedOrderFilterFan P hP).cones ↔ M.loops ∉ P ∧ 0 < M.eRank := by
  rw [mem_reducedOrderFilterFan_cones_iff]
  constructor
  · rintro ⟨I, C, h, -⟩
    have h₀ := h.mono hP (empty_subset _) (empty_subset _)
    exact ⟨by simpa only [closure_empty] using h₀.closure_notMem,
      encard_empty.symm.trans_lt h₀.encard_lt_eRank⟩
  · rintro ⟨hloops, hr⟩
    refine ⟨∅, ∅, ?_, M.orderFilterCone_empty.symm⟩
    exact {
      isChain := IsChain.empty
      subset_ground := empty_subset _
      subset_filter := empty_subset _
      isFlat := by simp
      subset_of_mem := by simp
      ssubset_ground_of_mem := by simp
      closure_notMem := by rwa [closure_empty]
      closure_ne_ground := fun he ↦
        hr.ne' (eRank_eq_zero_iff.mpr (closure_empty_eq_ground_iff.mp he))
      encard_lt_eRank := encard_empty.trans_lt hr
      encard_lt_eRk := by simp }

/-- For a loopless matroid on a finite nonempty ground set, the reduced order-filter
fan contains the zero cone, even in rank one. -/
theorem IsOrderFilter.bot_mem_reducedOrderFilterFan_cones [M.Finite] [M.Loopless]
    (hP : M.IsOrderFilter P) (hE : M.E.Nonempty) :
    ⊥ ∈ (M.reducedOrderFilterFan P hP).cones := by
  have : M.Nonempty := M.ground_nonempty_iff.mp hE
  exact hP.bot_mem_reducedOrderFilterFan_cones_iff.mpr
    ⟨fun h ↦ (hP.nonempty _ h).ne_empty M.loops_eq_empty, zero_lt_one.trans_le M.one_le_eRank⟩

/-- Every reduced order-filter cone belongs to the unreduced fan. -/
theorem reducedOrderFilterFan_cones_subset [M.Finite] (hP : M.IsOrderFilter P) :
    (M.reducedOrderFilterFan P hP).cones ⊆ (M.orderFilterFan P hP).cones := by
  intro σ hσ
  obtain ⟨I, C, h, rfl⟩ := (mem_reducedOrderFilterFan_cones_iff hP).1 hσ
  exact (mem_orderFilterFan_cones_iff hP).2 ⟨I, C, h.toIsOrderFilterCompatible, rfl⟩

/-- The reduced order-filter fan is regular. -/
theorem isRegular_reducedOrderFilterFan [M.Finite] (hP : M.IsOrderFilter P) :
    (M.reducedOrderFilterFan P hP).IsRegular := by
  unfold reducedOrderFilterFan
  exact (M.isRegular_orderFilterFan hP).subfan _ _ _

end Matroid
