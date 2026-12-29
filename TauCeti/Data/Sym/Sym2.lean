/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.NatCard

/-!
# Unordered-pair infrastructure

This file supplies elementary lemmas for transporting endpoint properties across equality of
unordered pairs and for distinguishing unordered pairs by membership, and the equivalence of
unordered pairs induced by an equivalence of their entries. It also lifts injectivity of a map on a
set `s` to injectivity of `Sym2.map` on the set `s.sym2` of unordered pairs with entries in `s`
(`Set.InjOn.sym2Map`), and shows that maps with disjoint ranges induce maps of unordered pairs with
disjoint ranges (`Sym2.disjoint_range_map`) and that a pair in the image of a set under
`Sym2.map f` contains no point outside the range of `f` (`Sym2.notMem_of_mem_image_map`). An
injective map keeps whether different pairs of a set have no common entries
(`Sym2.pairwise_disjoint_entries_image_map_iff`). Forming
unordered pairs is injective on the product of two disjoint sets (`Sym2.injOn_uncurry_mk_prod`).
The number of entries of a pair equal to a point only depends on the unordered pair
(`Sym2.card_filter_eq_of_mk_eq`). The pairs `s(a, b)` with a fixed entry `a` are not diagonal when
`b ≠ a` (`Sym2.coe_image_mk_right_subset_compl_diagSet`), and the pairs joining `a` to a finite set
`s` and `b` to a finite set `t` are disjoint when `a ≠ b` and `b ∉ s`
(`Sym2.disjoint_image_mk_image_mk`). A family of distinct pairs of distinct points of a type with
`n` elements has at most `n.choose 2` members (`Sym2.natCard_le_choose_two_of_forall_not_isDiag`).
Finally, `Set.pairPartner P a` chooses a partner of `a` for a set `P` of unordered pairs: some `b`
with `s(a, b) ∈ P`, or `a` itself if there is none. If the pairs of `P` are disjoint, the partner is
determined by `P` (`Set.Pairwise.pairPartner_eq_of_mem`) and `P.pairPartner` is an involution
(`Set.Pairwise.pairPartner_involutive`).
-/

public section

namespace Sym2

variable {α β : Type*}

/-- An equivalence `α ≃ β` induces an equivalence `Sym2 α ≃ Sym2 β` by `Sym2.map` on both
entries. This is the unordered-pair analogue of `Sym.equivCongr`. -/
def equivCongr (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := map e
  invFun := map e.symm
  left_inv x := by simp [map_map]
  right_inv x := by simp [map_map]

@[simp]
theorem equivCongr_apply (e : α ≃ β) (x : Sym2 α) : equivCongr e x = map e x :=
  (rfl)

@[simp]
theorem equivCongr_symm_apply (e : α ≃ β) (x : Sym2 β) :
    (equivCongr e).symm x = map e.symm x :=
  (rfl)

/-- A property holds equivalently at the two ends of an unordered pair independently of the
chosen ordering of those ends. -/
theorem iff_iff_of_mk_eq {P : α → Prop} {a b c d : α} (h : s(a, b) = s(c, d)) :
    (P a ↔ P b) ↔ (P c ↔ P d) := by
  rcases eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Iff.rfl, iff_comm]

/-- Two unordered pairs differ if an element belongs to one but not the other. -/
theorem ne_of_mem_notMem {x : α} {e e' : Sym2 α} (he : x ∈ e) (he' : x ∉ e') : e ≠ e' :=
  fun h ↦ he' (h ▸ he)

/-- A map injective on a set `s` induces a map of unordered pairs that is injective on the set
`s.sym2` of pairs with both entries in `s`. This is the `Set.InjOn` version of
`Sym2.map.injective`. -/
theorem _root_.Set.InjOn.sym2Map {f : α → β} {s : Set α} (hf : Set.InjOn f s) :
    Set.InjOn (map f) s.sym2 := by
  intro e he e' he' h
  replace he : ∀ a ∈ e, a ∈ s := fun a ha ↦ Set.mem_sym2_iff_subset.1 he ha
  replace he' : ∀ a ∈ e', a ∈ s := fun a ha ↦ Set.mem_sym2_iff_subset.1 he' ha
  -- Lift both pairs to the subtype of `s`, where Mathlib's `Sym2.map.injective` applies to the
  -- restriction of `f`, which is injective.
  rw [← attachWith_map_subtypeVal he, ← attachWith_map_subtypeVal he', map_map, map_map] at h
  exact attachWith_inj.1 (map.injective hf.injective h)

/-- A pair in the image of a set under `Sym2.map f` contains no point outside the range of `f`. -/
theorem notMem_of_mem_image_map {f : α → β} {S : Set (Sym2 α)} {b : β} (hb : b ∉ Set.range f)
    {p : Sym2 β} (hp : p ∈ map f '' S) : b ∉ p := by
  obtain ⟨q, -, rfl⟩ := hp
  exact fun h ↦ hb ((mem_map.1 h).imp fun _ ↦ And.right)

/-- The unordered pairs in a set have no common entries exactly when this holds for their images
under an injective map. -/
theorem pairwise_disjoint_entries_image_map_iff {f : α → β} (hf : Function.Injective f)
    {S : Set (Sym2 α)} :
    (Sym2.map f '' S).Pairwise (fun p q ↦ ∀ i, i ∈ p → i ∉ q) ↔
      S.Pairwise fun p q ↦ ∀ i, i ∈ p → i ∉ q := by
  rw [(Sym2.map.injective hf).injOn.pairwise_image]
  refine ⟨fun H p hp q hq hpq i hi hi' ↦ ?_, fun H p hp q hq hpq a ha ha' ↦ ?_⟩
  · exact H hp hq hpq _ (Sym2.mem_map.2 ⟨i, hi, rfl⟩) (Sym2.mem_map.2 ⟨i, hi', rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨j, hj, hij⟩ := Sym2.mem_map.1 ha'
    exact H hp hq hpq i hi (hf hij ▸ hj)

/-- Maps with disjoint ranges induce maps of unordered pairs with disjoint ranges: every entry of a
pair in the range of `Sym2.map f` lies in the range of `f`. -/
theorem disjoint_range_map {γ : Type*} {f : α → γ} {g : β → γ}
    (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (map f)) (Set.range (map g)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  obtain ⟨y, -, hy⟩ := mem_map.1 (hb ▸ mem_map.2 ⟨_, a.out_fst_mem, rfl⟩ : f a.out.1 ∈ map g b)
  exact Set.disjoint_left.mp h ⟨_, rfl⟩ ⟨y, hy⟩

/-- An unordered pair with one entry in `s` and the other in a set `t` disjoint from `s` determines
the ordered pair: `Sym2.mk` is injective on `s ×ˢ t`. -/
theorem injOn_uncurry_mk_prod {s t : Set α} (hst : Disjoint s t) :
    Set.InjOn (Sym2.mk (α := α)).uncurry (s ×ˢ t) := by
  rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨c, d⟩ ⟨-, hd⟩ h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
  · rfl
  · exact (hst.notMem_of_mem_left ha hd).elim

/-- The number of entries of a pair equal to a point only depends on the unordered pair: if an
injective map carries the unordered pair `{a 0, a 1}` to `{b 0, b 1}`, then it carries the entries
of `a` equal to `x` to the entries of `b` equal to the image of `x`. -/
theorem card_filter_eq_of_mk_eq [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {a : Fin 2 → α} {b : Fin 2 → β}
    (h : s(b 0, b 1) = s(f (a 0), f (a 1))) (x : α) :
    Finset.card {i | b i = f x} = Finset.card {i | a i = x} := by
  rcases eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
    simp [Finset.card_filter, Fin.sum_univ_two, h₀, h₁, hf.eq_iff, add_comm, -Finset.sum_boole]

/-- Two unordered pairs containing a common element `v` are equal if and only if their other
endpoints are equal. -/
theorem other_eq_other_iff {v : α} {z z' : Sym2 α} (hz : v ∈ z) (hz' : v ∈ z') :
    Sym2.Mem.other hz = Sym2.Mem.other hz' ↔ z = z' := by
  constructor
  · intro h
    rw [(Sym2.other_spec hz).symm, (Sym2.other_spec hz').symm, h]
  · rintro rfl
    rfl

/-- The pairs joining a point `a` to the elements of a finite set not containing `a` are not
diagonal. -/
theorem coe_image_mk_right_subset_compl_diagSet [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) : (s.image (s(a, ·)) : Set (Sym2 α)) ⊆ diagSetᶜ := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
  simpa using fun h : a = b ↦ ha (h ▸ hb)

/-- The pairs `s(a, x)` with `x ∈ s` and the pairs `s(b, y)` with `y ∈ t` are disjoint when
`a ≠ b` and `b ∉ s`. -/
theorem disjoint_image_mk_image_mk [DecidableEq α] {a b : α} (hab : a ≠ b) {s t : Finset α}
    (hb : b ∉ s) : Disjoint (s.image (s(a, ·))) (t.image (s(b, ·))) := by
  refine Finset.disjoint_left.2 fun e hse hte ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hse
  obtain ⟨y, -, hxy⟩ := Finset.mem_image.1 hte
  rcases Sym2.eq_iff.1 hxy with ⟨h, -⟩ | ⟨h, -⟩
  · exact hab h.symm
  · exact hb (h.symm ▸ hx)

/-- A family of distinct pairs of distinct points of a finite type has at most as many members as
there are such pairs. -/
theorem natCard_le_choose_two_of_forall_not_isDiag {ι : Type*} [Finite α] {f : ι → Sym2 α}
    (hf : Function.Injective f) (hd : ∀ i, ¬ (f i).IsDiag) :
    Nat.card ι ≤ (Nat.card α).choose 2 := by
  rw [← natCard_subtype_not_diag]
  exact Nat.card_le_card_of_injective (fun i ↦ ⟨f i, hd i⟩) fun _ _ h ↦ hf (Subtype.mk.inj h)

end Sym2

namespace Set

variable {α : Type*}

open Classical in
/-- A partner of `a` for a set `P` of unordered pairs: some `b` with `s(a, b) ∈ P`, or `a` itself
if there is none. -/
noncomputable def pairPartner (P : Set (Sym2 α)) (a : α) : α :=
  if h : ∃ b, s(a, b) ∈ P then h.choose else a

/-- If `a` belongs to a pair of `P`, it forms a pair of `P` with its partner. -/
theorem mk_pairPartner_mem {P : Set (Sym2 α)} {a : α} (h : ∃ b, s(a, b) ∈ P) :
    s(a, P.pairPartner a) ∈ P := by
  rw [pairPartner]
  split_ifs
  exact h.choose_spec

/-- If `a` belongs to no pair of `P`, it is its own partner. -/
theorem pairPartner_of_not_exists {P : Set (Sym2 α)} {a : α} (h : ¬ ∃ b, s(a, b) ∈ P) :
    P.pairPartner a = a := by
  rw [pairPartner]
  split_ifs
  rfl

/-- An element different from its partner forms a pair of `P` with it. -/
theorem mk_pairPartner_mem_of_ne {P : Set (Sym2 α)} {a : α} (h : P.pairPartner a ≠ a) :
    s(a, P.pairPartner a) ∈ P := by
  by_contra h'
  exact h (pairPartner_of_not_exists fun hex ↦ h' (mk_pairPartner_mem hex))

/-- If the pairs of `P` are disjoint, the partner of `a` is the element that forms a pair of `P`
with `a`. -/
theorem Pairwise.pairPartner_eq_of_mem {P : Set (Sym2 α)}
    (hP : P.Pairwise fun p q ↦ ∀ a, a ∈ p → a ∉ q) {a b : α} (h : s(a, b) ∈ P) :
    P.pairPartner a = b := by
  by_contra hne
  exact hP (mk_pairPartner_mem ⟨b, h⟩) h (fun he ↦ hne (Sym2.congr_right.1 he)) a
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

/-- If the pairs of `P` are disjoint, the partner function is an involution. -/
theorem Pairwise.pairPartner_involutive {P : Set (Sym2 α)}
    (hP : P.Pairwise fun p q ↦ ∀ a, a ∈ p → a ∉ q) : Function.Involutive P.pairPartner := by
  intro a
  by_cases h : P.pairPartner a = a
  · rw [h, h]
  · exact hP.pairPartner_eq_of_mem (Sym2.eq_swap ▸ mk_pairPartner_mem_of_ne h)

end Set
