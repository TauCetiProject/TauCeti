/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unordered-pair infrastructure

This file supplies elementary lemmas for transporting endpoint properties across equality of
unordered pairs and for distinguishing unordered pairs by membership, and the equivalence of
unordered pairs induced by an equivalence of their entries. It also lifts injectivity of a map on a
set `s` to injectivity of `Sym2.map` on the set `s.sym2` of unordered pairs with entries in `s`
(`Set.InjOn.sym2Map`), and shows that maps with disjoint ranges induce maps of unordered pairs with
disjoint ranges (`Sym2.disjoint_range_map`). The number of entries of a pair equal to a point only
depends on the unordered pair (`Sym2.card_filter_eq_of_mk_eq`). Finally, `Set.pairPartner P a`
chooses a partner of `a` for a set `P` of unordered pairs: some `b` with `s(a, b) ∈ P`, or `a`
itself if there is none. If the pairs of `P` are disjoint, the partner is determined by `P`
(`Set.Pairwise.pairPartner_eq_of_mem`) and `P.pairPartner` is an involution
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

/-- Maps with disjoint ranges induce maps of unordered pairs with disjoint ranges: every entry of a
pair in the range of `Sym2.map f` lies in the range of `f`. -/
theorem disjoint_range_map {γ : Type*} {f : α → γ} {g : β → γ}
    (h : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (Set.range (map f)) (Set.range (map g)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  obtain ⟨y, -, hy⟩ := mem_map.1 (hb ▸ mem_map.2 ⟨_, a.out_fst_mem, rfl⟩ : f a.out.1 ∈ map g b)
  exact Set.disjoint_left.mp h ⟨_, rfl⟩ ⟨y, hy⟩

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
