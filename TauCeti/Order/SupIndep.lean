/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.CompleteSublattice
public import Mathlib.Order.SupIndep
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Lattice

/-!
# Supremum-independent families

This file develops the API for supremum-independent families. The complement results turn an
independent spanning family into complementary summands, enabling projections or retractions onto
individual members.

## Main declarations

* `Finset.SupIndep.isCompl_sup_erase`: a member of an independent finite family spanning a
  bounded lattice is complemented by the supremum of the other members.
* `Finset.SupIndep.exists_le_isCompl_sup`: the property that every disjoint element extends to a
  complement passes to finite independent suprema in a modular lattice.
* `iSupIndep.isCompl_biSup_ne`: a member of an independent family spanning a complete lattice is
  complemented by the supremum of the other members.
* `iSupIndep.biSup_inf_biSup` computes the meet of two suprema of an independent family
  from the intersection of their index sets.
* `iSupIndep.biSup_inf_biSup'`: the same in any modular lattice, when one of the index sets is
  finite.
* `iSupIndep.iSup_inf_eq_of_le`: in a modular lattice, the supremum of a family below an
  independent family `g` meets `g j` in its `j`-th member.
* `iSupIndep.isCompl_biSup_biSup_compl`: in a compactly generated modular lattice, the suprema of
  an independent spanning family over a set of indices and over its complement are complementary.
* `iSupIndep.of_succAbove`: an independent finite family stays independent when a term
  disjoint from its supremum is inserted at any position in a modular lattice.
* `iSupIndep.sum_elim`: in a modular lattice, two independent families with disjoint suprema
  combine into an independent family indexed by the sum type.
* `sSupIndep.insert`: an element disjoint from the supremum can be added to an independent
  set in a modular lattice.
* `iSupIndep.sigma`: in a modular lattice, independent finite families whose suprema form an
  independent finite family combine into an independent family indexed by the sigma type.
* `CompleteSublattice.iSupIndep_coe_iff`: a family in a complete sublattice is independent exactly
  when it is independent in the ambient lattice.
* `sSupIndep.image_orderIso`: an order isomorphism maps independent sets to independent sets.
* `TauCeti.iSupIndep_of_disjoint_biSup_rank_le`: in a modular lattice, a finite family is
  independent if, for a rank function into a linear order, each member is disjoint from the
  supremum of the other members of at least its rank.
* `TauCeti.iSupIndep_inf_of_disjoint`: in a compactly generated modular lattice, the meets
  `V t ⊓ W t` of a family `V` and a decreasing family `W` are independent if `V s` and `W t` are
  disjoint for `s < t`.
-/

public section

/-- In a bounded lattice, a member of an independent finite family whose supremum is `⊤` is
complemented by the supremum of the remaining members. -/
theorem Finset.SupIndep.isCompl_sup_erase {ι L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq ι] {s : Finset ι} {f : ι → L} (hind : s.SupIndep f) (htop : s.sup f = ⊤)
    {i : ι} (hi : i ∈ s) : IsCompl (f i) ((s.erase i).sup f) where
  disjoint := Finset.supIndep_iff_disjoint_erase.1 hind i hi
  codisjoint := codisjoint_iff.2 <| by
    rw [← Finset.sup_insert, Finset.insert_erase hi, htop]

/-- If disjoint elements extend to complements for each member of a finite independent family,
they extend to complements for its join. -/
theorem Finset.SupIndep.exists_le_isCompl_sup {ι L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {s : Finset ι} {U : ι → L} (hind : s.SupIndep U)
    (hs : ∀ i ∈ s, ∀ K, Disjoint (U i) K → ∃ C, K ≤ C ∧ IsCompl (U i) C)
    {K : L} (hK : Disjoint (s.sup U) K) :
    ∃ C, K ≤ C ∧ IsCompl (s.sup U) C := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => exact ⟨⊤, le_top, by rw [Finset.sup_empty]; exact isCompl_bot_top⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert] at hK ⊢
    have h : Disjoint (U i) (s.sup U) :=
      hind (Finset.subset_insert i s) (Finset.mem_insert_self i s) hi
    obtain ⟨C, hC, hc⟩ := hs i (Finset.mem_insert_self i s) _
      (h.disjoint_sup_right_of_disjoint_sup_left hK)
    rw [sup_comm] at hK
    obtain ⟨D, hD, hd⟩ := ih (hind.subset (Finset.subset_insert i s))
      (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      (h.symm.disjoint_sup_right_of_disjoint_sup_left hK)
    -- Intersect the two complements. Modularity gives the decomposition of C along the tail.
    have he : s.sup U ⊔ D ⊓ C = C := by
      rw [← sup_inf_assoc_of_le _ (le_sup_left.trans hC), hd.sup_eq_top, top_inf_eq]
    refine ⟨D ⊓ C, le_inf (le_sup_right.trans hD) (le_sup_right.trans hC), ?_⟩
    exact (hd.disjoint.mono_right inf_le_left).isCompl_sup_left_of_isCompl_sup_right
      (by rw [he]; exact hc)

/-- In a complete lattice, a member of an independent family whose supremum is `⊤` is
complemented by the supremum of the remaining members. -/
theorem iSupIndep.isCompl_biSup_ne {ι L : Type*} [CompleteLattice L] {f : ι → L}
    (hind : iSupIndep f) (htop : ⨆ i, f i = ⊤) (i : ι) :
    IsCompl (f i) (⨆ j, ⨆ (_ : j ≠ i), f j) where
  disjoint := hind i
  codisjoint := codisjoint_iff.2 <| by
    rw [← iSup_split_single, htop]

/-- In a compactly generated modular lattice, the meet of two suprema of an independent
family is the supremum over the common indices. -/
theorem iSupIndep.biSup_inf_biSup {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsCompactlyGenerated L] {f : ι → L} (hf : iSupIndep f) (s t : Set ι) :
    (⨆ i ∈ s, f i) ⊓ (⨆ i ∈ t, f i) = ⨆ i ∈ s ∩ t, f i := by
  have he : (⨆ i ∈ s, f i) = (⨆ i ∈ s ∩ t, f i) ⊔ (⨆ i ∈ s \ t, f i) := by
    rw [← iSup_union, Set.inter_union_sdiff]
  have hle : (⨆ i ∈ s ∩ t, f i) ≤ ⨆ i ∈ t, f i := biSup_mono fun _ hi ↦ hi.2
  have hd : Disjoint (s \ t) t := Set.disjoint_sdiff_left
  rw [he, sup_inf_assoc_of_le _ hle, (hf.disjoint_biSup_biSup hd).eq_bot, sup_bot_eq]

/-- In a modular lattice, the meet of two suprema of an independent family, the first over a
finite set of indices, is the supremum over the common indices. -/
theorem iSupIndep.biSup_inf_biSup' {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    {f : ι → L} (hf : iSupIndep f) {s : Set ι} (hs : s.Finite) (t : Set ι) :
    (⨆ i ∈ s, f i) ⊓ (⨆ i ∈ t, f i) = ⨆ i ∈ s ∩ t, f i := by
  have he : (⨆ i ∈ s, f i) = (⨆ i ∈ s ∩ t, f i) ⊔ (⨆ i ∈ s \ t, f i) := by
    rw [← iSup_union, Set.inter_union_sdiff]
  have hle : (⨆ i ∈ s ∩ t, f i) ≤ ⨆ i ∈ t, f i := biSup_mono fun _ hi ↦ hi.2
  rw [he, sup_inf_assoc_of_le _ hle,
    (hf.disjoint_biSup_biSup' Set.disjoint_sdiff_left hs.sdiff).eq_bot, sup_bot_eq]

/-- In a modular lattice, if `f i ≤ g i` for an independent family `g`, then the supremum of the
`f i` meets `g j` in `f j`. -/
theorem iSupIndep.iSup_inf_eq_of_le {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    {f g : ι → L} (hg : iSupIndep g) (hfg : ∀ i, f i ≤ g i) (j : ι) : (⨆ i, f i) ⊓ g j = f j := by
  rw [iSup_split_single f j, sup_inf_assoc_of_le _ (hfg j), inf_comm,
    ((hg j).mono_right (iSup₂_mono fun i _ ↦ hfg i)).eq_bot, sup_bot_eq]

/-- In a compactly generated modular lattice, the suprema of an independent family whose supremum
is `⊤` over a set of indices and over its complement are complementary. -/
theorem iSupIndep.isCompl_biSup_biSup_compl {ι L : Type*} [CompleteLattice L]
    [IsModularLattice L] [IsCompactlyGenerated L] {f : ι → L} (hind : iSupIndep f)
    (htop : ⨆ i, f i = ⊤) (s : Set ι) : IsCompl (⨆ i ∈ s, f i) (⨆ i ∈ sᶜ, f i) where
  disjoint := hind.disjoint_biSup_biSup disjoint_compl_right
  codisjoint := codisjoint_iff.2 <| by
    rw [← iSup_union, Set.union_compl_self, iSup_univ, htop]

/-- A finite family in a complete modular lattice is independent if deleting the term at
`j` leaves an independent family whose supremum is disjoint from that term. -/
theorem iSupIndep.of_succAbove {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {n : ℕ} {f : Fin (n + 1) → L} {j : Fin (n + 1)} (h : iSupIndep (f ∘ j.succAbove))
    (hd : Disjoint (f j) (iSup (f ∘ j.succAbove))) : iSupIndep f := by
  rw [iSupIndep_iff_supIndep_univ, Fin.univ_succAbove n j, Finset.cons_eq_insert]
  refine Finset.SupIndep.insert ?_ ?_
  · rwa [Finset.supIndep_map, Fin.coe_succAboveEmb, ← iSupIndep_iff_supIndep_univ]
  · rwa [Finset.sup_map, Fin.coe_succAboveEmb, Finset.sup_univ_eq_iSup]

/-- In a complete modular lattice, two independent families whose suprema are disjoint combine into
an independent family indexed by the sum of their index types. -/
theorem iSupIndep.sum_elim {ι κ L : Type*} [CompleteLattice L] [IsModularLattice L] {f : ι → L}
    {g : κ → L} (hf : iSupIndep f) (hg : iSupIndep g) (hfg : Disjoint (⨆ i, f i) (⨆ j, g j)) :
    iSupIndep (Sum.elim f g) := by
  rw [iSupIndep_def]
  rintro (i | j) <;> simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true, iSup_pos]
  · refine (hf i).disjoint_sup_right_of_disjoint_sup_left (hfg.mono_left ?_)
    exact sup_le (le_iSup f i) (iSup₂_le fun i' _ ↦ le_iSup f i')
  · rw [sup_comm]
    refine (hg j).disjoint_sup_right_of_disjoint_sup_left (hfg.symm.mono_left ?_)
    exact sup_le (le_iSup g j) (iSup₂_le fun j' _ ↦ le_iSup g j')

/-- A member disjoint from the supremum can be adjoined to an independent family. -/
theorem sSupIndep.insert {L : Type*} [CompleteLattice L] [IsModularLattice L] {s : Set L}
    (hs : sSupIndep s) {x : L} (hx : Disjoint x (sSup s)) : sSupIndep (insert x s) := by
  have hx' : Disjoint (⨆ _ : Unit, x) (⨆ y : s, (y : L)) := by
    rwa [iSup_const, ← sSup_eq_iSup']
  have hi := (iSupIndep_subsingleton _).sum_elim ((sSupIndep_iff s).mp hs) hx'
  simpa only [Set.Sum.elim_range, Set.range_const, Subtype.range_coe, Set.singleton_union] using
    hi.sSupIndep_range

/-- In a complete modular lattice, finitely many independent finite families `f i` whose suprema
`⨆ j, f ⟨i, j⟩` form an independent family combine into an independent family indexed by the
sigma type. -/
theorem iSupIndep.sigma {ι L : Type*} {κ : ι → Type*} [CompleteLattice L] [IsModularLattice L]
    [Finite ι] [∀ i, Finite (κ i)] {f : Sigma κ → L} (h : iSupIndep fun i ↦ ⨆ j, f ⟨i, j⟩)
    (hf : ∀ i, iSupIndep fun j ↦ f ⟨i, j⟩) : iSupIndep f := by
  classical
  have := Fintype.ofFinite ι
  let := fun i ↦ Fintype.ofFinite (κ i)
  rw [iSupIndep_iff_supIndep_univ, ← Finset.univ_sigma_univ]
  refine Finset.SupIndep.sigma ?_ fun i _ ↦ iSupIndep_iff_supIndep_univ.1 (hf i)
  simpa only [Finset.sup_univ_eq_iSup] using iSupIndep_iff_supIndep_univ.1 h

/-- A family in a complete sublattice is independent exactly when it is independent in the ambient
complete lattice. -/
theorem CompleteSublattice.iSupIndep_coe_iff {ι α : Type*} [CompleteLattice α]
    {L : CompleteSublattice α} {f : ι → L} : iSupIndep (fun i ↦ (f i : α)) ↔ iSupIndep f := by
  simp only [iSupIndep_def, CompleteSublattice.disjoint_iff, CompleteSublattice.coe_iSup]

/-- An order isomorphism of complete lattices maps independent sets to independent sets. -/
theorem sSupIndep.image_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β] {s : Set α}
    (hs : sSupIndep s) (e : α ≃o β) : sSupIndep (e '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← Set.image_singleton, ← Set.image_sdiff e.injective, sSup_image, ← e.map_sSup]
  exact (hs hx).map_orderIso e

namespace TauCeti

/-- A finite family in a complete modular lattice is independent if, for some rank function
`r : ι → β` into a linear order, each member is disjoint from the supremum of the other members of
at least its rank. -/
theorem iSupIndep_of_disjoint_biSup_rank_le {ι L β : Type*} [CompleteLattice L]
    [IsModularLattice L] [LinearOrder β] [Finite ι] {f : ι → L} (r : ι → β)
    (h : ∀ i, Disjoint (f i) (⨆ (j) (_ : j ≠ i ∧ r i ≤ r j), f j)) : iSupIndep f := by
  classical
  have := Fintype.ofFinite ι
  rw [iSupIndep_iff_supIndep_univ]
  suffices ∀ s : Finset ι, s.SupIndep f from this _
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact Finset.supIndep_empty f
    -- Remove a member of minimal rank: it is disjoint from the supremum of all the others.
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image r hs
    rw [← Finset.insert_erase hi]
    refine (ih _ (Finset.erase_ssubset hi)).insert ((h i).mono_right (Finset.sup_le ?_))
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    exact le_iSup₂_of_le (f := fun j (_ : j ≠ i ∧ r i ≤ r j) ↦ f j) j ⟨hji, hmin j hjs⟩ le_rfl

/-- In a compactly generated modular lattice, if `W` is decreasing and `V s` and `W t` are disjoint
for `s < t`, then the meets `V t ⊓ W t` over all `t` are independent. -/
theorem iSupIndep_inf_of_disjoint {R L : Type*} [LinearOrder R] [CompleteLattice L]
    [IsModularLattice L] [IsCompactlyGenerated L] {V W : R → L} (hW : Antitone W)
    (hdisj : ∀ s t, s < t → Disjoint (V s) (W t)) : iSupIndep fun t ↦ V t ⊓ W t := by
  refine iSupIndep_iff_supIndep.2 fun J ↦ ?_
  induction J using Finset.induction_on_min with
  | empty => exact Finset.supIndep_empty _
  | insert s J hs ih =>
    refine ih.insert ?_
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · rw [Finset.sup_empty]
      exact disjoint_bot_right
    -- All the members of larger index lie below `W t` for the next index `t` after `s`.
    · exact (hdisj s _ (hs _ (J.min'_mem hJ))).mono inf_le_left
        (Finset.sup_le fun t ht ↦ inf_le_right.trans (hW (J.min'_le t ht)))

/-- The family consisting of `S` and the `B j` is independent if `B` vanishes outside a subset `A`
carrying an injection `idx : A → ℕ` that satisfies the step disjointness condition. -/
theorem iSupIndep_option_of_disjoint_lt {α J : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α]
    (S : α) (B : J → α) (A : Set J) (idx : A → ℕ) (hidx : Function.Injective idx)
    (hbot : ∀ j, j ∉ A → B j = ⊥)
    (hdisj : ∀ a : A, Disjoint (B a.val) (S ⊔ ⨆ (b : A) (_ : idx b < idx a), B b.val)) :
    iSupIndep (Option.elim' S B) := by
  classical
  let r : Option J → ℕ := fun o ↦ o.elim 0 fun j ↦ if hj : j ∈ A then idx ⟨j, hj⟩ + 1 else 0
  refine iSupIndep_iff_supIndep.2 fun F ↦ iSupIndep_comp_coe_iff_supIndep.1 <|
    iSupIndep_of_disjoint_biSup_rank_le (fun o : F ↦ OrderDual.toDual (r o.val)) ?_
  rintro ⟨_ | a, _⟩
  · refine disjoint_bot_right.mono_right (iSup₂_le ?_)
    rintro ⟨_ | j, _⟩ ⟨hne, hle⟩
    · exact absurd rfl hne
    · refine (hbot j fun hj ↦ ?_).le
      rw [OrderDual.toDual_le_toDual] at hle
      simp [r, hj] at hle
  · by_cases ha : a ∈ A
    · refine (hdisj ⟨a, ha⟩).mono_right (iSup₂_le ?_)
      rintro ⟨_ | j, _⟩ ⟨hne, hle⟩
      · exact le_sup_left
      · by_cases hj : j ∈ A
        · have hle' : idx ⟨j, hj⟩ ≤ idx ⟨a, ha⟩ := by simpa [r, hj, ha] using hle
          have hlt : idx ⟨j, hj⟩ < idx ⟨a, ha⟩ := hle'.lt_of_ne fun h ↦
            hne (Subtype.ext (congrArg (some ∘ Subtype.val) (hidx h)))
          exact le_sup_of_le_right (le_iSup₂_of_le ⟨j, hj⟩ hlt le_rfl)
        · exact (hbot j hj).le.trans bot_le
    · exact disjoint_bot_left.mono_left (hbot a ha).le

theorem biSup_lt_succ_eq_sup {α : Type*} [CompleteLattice α] {β : Type*}
    (f : β → α) (idx : β → ℕ) (hidx : Function.Injective idx) {n : ℕ} {a : β} (ha : idx a = n) :
    (⨆ (b : β) (_ : idx b < n + 1), f b) = f a ⊔ ⨆ (b : β) (_ : idx b < n), f b := by
  refine le_antisymm (iSup₂_le fun b hb ↦ ?_)
    (sup_le (le_iSup₂_of_le a (ha ▸ Nat.lt_succ_self n) le_rfl)
      (iSup₂_le fun b hb ↦ le_iSup₂_of_le b (Nat.lt_succ_of_lt hb) le_rfl))
  rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hlt | heq
  · exact le_sup_of_le_right (le_iSup₂_of_le b hlt le_rfl)
  · exact (hidx (heq.trans ha.symm)) ▸ le_sup_left

end TauCeti
