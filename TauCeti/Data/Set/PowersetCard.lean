/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.PowersetCard
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Finset.Card
import TauCeti.Data.Fintype.Card.Embedding

/-!
# Maps, coercions and enumerations of fixed-cardinality subsets

`Set.powersetCard.map_injective` shows that embeddings induce injective maps on
fixed-cardinality subsets. `Set.powersetCard.map_refl` and `Set.powersetCard.map_map` show that
these induced maps respect identities and composition of embeddings, and
`Set.powersetCard.card_filter_map_equiv` shows that mapping along an equivalence of the ground types
does not change how many `n`-element subsets have a given property, and
`Set.powersetCard.card_filter_val` counts the `n`-element subsets whose underlying finite sets have
a property inside `Finset.univ.powersetCard n`.
`Set.powersetCard.card_filter_subset_val` counts the ambient `k`-sets containing a fixed `t`-set,
and `Set.powersetCard.choose_mul_eq_card_mul_choose_of_card_filter_subset_eq` counts incident
pairs when the sample has uniform containment counts.
`Set.powersetCard.mul_choose_eq_of_card_filter_subset_eq` expresses the common count in terms
of the sample density with denominators cleared.

`Set.powersetCard.card_filter_exists_eq_insert_erase`: for a `k`-subset `t`, `A ⊆ t` and `B`
disjoint from `t`, exactly `#A * #B` of the `k`-subsets arise from `t` by exchanging an element
of `A`
for an element of `B`.

`Set.powersetCard.coe_ofSingleton`, `Set.powersetCard.mem_ofSingleton`, and
`Set.powersetCard.map_ofSingleton` relate the singleton equivalence to finite sets and embeddings,
`Set.powersetCard.map_compl_equiv` commutes `map` along an equivalence with `compl`,
`Set.powersetCard.disjoint_map` and `Set.powersetCard.map_disjUnion` relate `map` along an
embedding to disjointness and `disjUnion`, `Set.powersetCard.le_card` and
`Set.powersetCard.sub_add_eq_card` record the cardinality bound witnessed by an `r`-element subset
of a finite type, and `Set.powersetCard.subsingleton_of_card_eq` together with the
`Unique`/`Subsingleton` instances witness uniqueness at cardinalities `0` and `Fintype.card α`.
For `p + 1 = Fintype.card α`, `Set.powersetCard.omitOne` is the equivalence sending `a : α` to the
`p`-element subset `Finset.univ.erase a` omitting `a`.

Two distinct `n`-element subsets meet in fewer than `n` points
(`Set.powersetCard.card_inter_lt_of_ne`).

`Set.powersetCard.val_ofFinEmb_fin_three` lists the three elements of the subset enumerated by an
embedding of `Fin 3`.

`Set.powersetCard.fintypeCard` counts the `n`-element subsets of a finite type, and
`Set.powersetCard.finChooseEquiv m j` enumerates the `j`-element subsets of `Fin m` by
`Fin (m.choose j)`.

`Set.powersetCard.prod_prod` and `Set.powersetCard.sum_sum` count over the `n`-element subsets of
a finite type: each element lies in `(card α - 1).choose (n - 1)` of them.
`Set.powersetCard.prod_eq_multiset_prod_powersetCard` rewrites a product over the `r`-element
subsets of a finite type of a function of the products over them as a product over the
`r`-element sub-multisets of the values.

When the source is `Fin r`, the embeddings `Fin r ↪ β` whose unordered image
`Set.powersetCard.ofFinEmb r β` equals a prescribed `r`-element subset `t` correspond to the
embeddings `Fin r ↪ t.val` (`Set.powersetCard.ofFinEmbFiberEquiv`), and there are `r!` of them
without any finiteness assumption on `β` (`Set.powersetCard.natCard_ofFinEmb_eq`, the case `Fin r`
of `TauCeti.natCard_embedding_map_univ_eq_factorial`). Precomposing an embedding or injective
`r`-tuple by a permutation of `Fin r` leaves its unordered image unchanged
(`Set.powersetCard.ofFinEmb_trans_perm`, `Set.powersetCard.ofFinEmb_comp_perm`), and two embeddings
`Fin r ↪ β` have the same unordered image precisely when they differ by a permutation of `Fin r`
(`Set.powersetCard.ofFinEmb_eq_iff_exists_perm`).

If `card ι ≤ k` and `card ι + k ≤ card α`, there are disjoint pairs of points of `α` indexed
by `ι` and a `k`-element subset containing the first point of every pair and the second point of
none (`Set.powersetCard.exists_embedding_sum_inl_mem_inr_notMem`).

A bijection `e : α ≃ β` induces a bijection `Equiv.finsetCardCongr e k` of the `k`-element subsets
of `α` with those of `β`, which is `Set.powersetCard.map k e.toEmbedding`
(`Equiv.finsetCardCongr_apply_eq_map`) and respects identities, composites and inverses. Any
`k`-element subset is carried to any other by a permutation of the ground type
(`Equiv.Perm.exists_finsetCardCongr_apply_eq`).
-/

public section

namespace Set.powersetCard

/-- Erasing a member of an `(n + 1)`-element subset gives an `n`-element subset. -/
def eraseOfMem {α : Type*} [DecidableEq α] {n : ℕ} (s : powersetCard α (n + 1)) {i : α}
    (hi : i ∈ s.val) : powersetCard α n :=
  ofCard (s := s.val.erase i) (by simp [Finset.card_erase_of_mem hi, card_eq])

/-- The finite set underlying `eraseOfMem` is the original set with the member erased. -/
@[simp]
theorem val_eraseOfMem {α : Type*} [DecidableEq α] {n : ℕ}
    (s : powersetCard α (n + 1)) {i : α} (hi : i ∈ s.val) :
    (eraseOfMem s hi).val = s.val.erase i :=
  val_ofCard _

/-- An embedding induces an injective map on fixed-cardinality subsets. -/
theorem map_injective {α β : Type*} (n : ℕ) (f : α ↪ β) :
    Function.Injective (map n f) := fun s t h ↦
  Subtype.ext <| Finset.map_injective f <| by simpa only [val_map] using congrArg Subtype.val h

/-- The identity embedding induces the identity map on fixed-cardinality subsets. -/
@[simp]
theorem map_refl {α : Type*} (n : ℕ) : map n (Function.Embedding.refl α) = id :=
  funext fun s ↦ Subtype.ext <| by rw [val_map, Finset.map_refl, id_eq]

/-- Mapping fixed-cardinality subsets along two embeddings in turn is mapping along their
composite. -/
@[simp]
theorem map_map {α β γ : Type*} (n : ℕ) (f : α ↪ β) (g : β ↪ γ) (s : powersetCard α n) :
    map n g (map n f s) = map n (f.trans g) s :=
  Subtype.ext <| by simp only [val_map, Finset.map_map]

/-- The finite set underlying the singleton equivalence is the singleton itself. -/
@[simp]
theorem coe_ofSingleton {α : Type*} (a : α) :
    ((ofSingleton a : powersetCard α 1) : Finset α) = {a} := rfl

/-- Membership in `Set.powersetCard.ofSingleton a` is equality with `a`. -/
@[simp]
theorem mem_ofSingleton {α : Type*} {a b : α} : b ∈ ofSingleton a ↔ b = a := by
  rw [← mem_coe_iff, coe_ofSingleton, Finset.mem_singleton]

/-- Mapping a singleton subset along an embedding sends `ofSingleton a` to `ofSingleton (f a)`. -/
@[simp]
theorem map_ofSingleton {α β : Type*} (f : α ↪ β) (a : α) :
    map 1 f (ofSingleton a) = ofSingleton (f a) :=
  Subtype.ext (Finset.map_singleton f a)

/-- Mapping along an equivalence commutes with complementation of fixed-cardinality subsets. -/
@[simp]
theorem map_compl_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {m n : ℕ} (hm : m + n = Fintype.card α) (e : α ≃ β) (s : powersetCard α n) :
    map m e.toEmbedding (compl hm s) =
      compl (hm.trans (Fintype.card_congr e)) (map n e.toEmbedding s) := by
  refine eq_iff_subset.mpr fun b hb ↦ ?_
  obtain ⟨a, rfl⟩ := e.surjective b
  simpa using hb

/-- Mapping along an embedding preserves disjointness of fixed-cardinality subsets. -/
theorem disjoint_map {α β : Type*} {m n : ℕ} (f : α ↪ β)
    {s : powersetCard α m} {t : powersetCard α n} :
    Disjoint (map m f s).val (map n f t).val ↔ Disjoint s.val t.val := by
  rw [val_map, val_map, Finset.disjoint_map]

/-- Mapping along an embedding commutes with disjoint union of fixed-cardinality subsets. -/
@[simp]
theorem map_disjUnion {α β : Type*} {m n : ℕ} (f : α ↪ β)
    {s : powersetCard α m} {t : powersetCard α n} (hst : Disjoint s.val t.val) :
    map (m + n) f (disjUnion hst) =
      disjUnion (s := map m f s) (t := map n f t) ((disjoint_map f).mpr hst) :=
  Subtype.ext (Finset.map_disjUnion (f := f) s.val t.val hst)

/-- Every `r`-element subset of a finite type `α` satisfies `r ≤ Fintype.card α`. -/
theorem le_card {α : Type*} [Fintype α] {r : ℕ} (T : powersetCard α r) :
    r ≤ Fintype.card α := by
  simpa [ENat.card_eq_coe_fintype_card] using nonempty_iff.mp ⟨T⟩

/-- The complementary cardinality `Fintype.card α - r` and `r` sum to `Fintype.card α`. -/
theorem sub_add_eq_card {α : Type*} [Fintype α] {r : ℕ} (T : powersetCard α r) :
    Fintype.card α - r + r = Fintype.card α :=
  Nat.sub_add_cancel (le_card T)

/-- Every `r`-element subset of `Fin m` satisfies `r ≤ m`. -/
theorem le_of_fin {m r : ℕ} (T : powersetCard (Fin m) r) : r ≤ m := by
  simpa using le_card T

/-- The complementary cardinality `m - r` and `r` sum to `Fintype.card (Fin m)`. -/
theorem sub_add_eq_card_fin {m r : ℕ} (T : powersetCard (Fin m) r) :
    m - r + r = Fintype.card (Fin m) := by
  simpa using sub_add_eq_card T

/-- Every `0`-element subset of `α` has underlying finite set `∅`. -/
@[simp]
theorem coe_eq_empty {α : Type*} (s : powersetCard α 0) : (s : Finset α) = ∅ :=
  Finset.card_eq_zero.mp (card_eq s)

/-- The empty finite set is the unique `0`-element subset of `α`. -/
instance instUniqueZero {α : Type*} : Unique (powersetCard α 0) where
  default := ⟨∅, Finset.card_empty⟩
  uniq s := Subtype.ext (coe_eq_empty s)

/-- When `d = Fintype.card α`, `Set.powersetCard α d` has at most one element. -/
theorem subsingleton_of_card_eq {α : Type*} [Fintype α] {d : ℕ} (hd : d = Fintype.card α) :
    Subsingleton (powersetCard α d) :=
  ⟨fun s t ↦ Subtype.ext <|
    (Finset.eq_univ_of_card _ ((card_eq s).trans hd)).trans
      (Finset.eq_univ_of_card _ ((card_eq t).trans hd)).symm⟩

/-- A finite type `α` has at most one `Fintype.card α`-element subset. -/
instance instSubsingletonCard {α : Type*} [Fintype α] :
    Subsingleton (powersetCard α (Fintype.card α)) :=
  subsingleton_of_card_eq rfl

section OmitOne

variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℕ}

/-- The equivalence sending `a : α` to the `p`-element subset `Finset.univ.erase a` omitting `a`,
where `p + 1 = Fintype.card α`. -/
noncomputable def omitOne (hm : p + 1 = Fintype.card α) : α ≃ powersetCard α p :=
  ofSingleton.trans (compl hm)

/-- `omitOne hm a` is the complement of the singleton `{a}`. -/
theorem omitOne_apply (hm : p + 1 = Fintype.card α) (a : α) :
    omitOne hm a = compl hm (ofSingleton a) :=
  (rfl)

/-- The finite set underlying `omitOne hm a` is `Finset.univ.erase a`. -/
@[simp]
theorem coe_omitOne (hm : p + 1 = Fintype.card α) (a : α) :
    ((omitOne hm a : powersetCard α p) : Finset α) = Finset.univ.erase a := by
  ext b
  simp [omitOne_apply, Finset.mem_erase]

/-- An element belongs to `omitOne hm a` precisely when it differs from `a`. -/
@[simp, grind =]
theorem mem_omitOne {hm : p + 1 = Fintype.card α} {a b : α} :
    b ∈ omitOne hm a ↔ b ≠ a := by
  rw [← mem_coe_iff, coe_omitOne, Finset.mem_erase]
  simp

/-- Taking the complement of `omitOne hm a` recovers the singleton `{a}`. -/
@[simp]
theorem compl_omitOne (hm : p + 1 = Fintype.card α) (a : α) :
    compl ((Nat.add_comm 1 p).trans hm) (omitOne hm a) = ofSingleton a := by
  rw [omitOne_apply, ← compl_symm (hm := hm), Equiv.symm_apply_apply]

/-- `(omitOne hm).symm s` recovers the unique element outside `s` via `compl` and
`ofSingleton.symm`. -/
theorem omitOne_symm_apply (hm : p + 1 = Fintype.card α) (s : powersetCard α p) :
    (omitOne hm).symm s = ofSingleton.symm (compl ((Nat.add_comm 1 p).trans hm) s) := by
  simp [omitOne, compl_symm]

/-- `(omitOne hm).symm s` equals `a` precisely when `a` does not belong to `s`. -/
theorem omitOne_symm_apply_eq_iff {hm : p + 1 = Fintype.card α} {s : powersetCard α p} {a : α} :
    (omitOne hm).symm s = a ↔ a ∉ s := by
  rw [Equiv.symm_apply_eq, eq_iff_subset, coe_omitOne, Finset.subset_erase]
  simp [mem_coe_iff]

/-- The element `(omitOne hm).symm s` omitted by `s` does not belong to `s`. -/
@[simp, grind .]
theorem omitOne_symm_notMem (hm : p + 1 = Fintype.card α) (s : powersetCard α p) :
    (omitOne hm).symm s ∉ s :=
  omitOne_symm_apply_eq_iff.mp rfl

end OmitOne

/-- Two distinct `n`-element subsets of `α` meet in fewer than `n` points. -/
theorem card_inter_lt_of_ne {α : Type*} [DecidableEq α] {n : ℕ} {s t : powersetCard α n}
    (h : s ≠ t) : ((s : Finset α) ∩ t).card < n := by
  by_contra! hn
  refine h (eq_iff_subset.2 (Finset.inter_eq_left.1 ?_))
  exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [card_eq]; exact hn)

/-- The three-element subset enumerated by an embedding `f : Fin 3 ↪ α` is `{f 0, f 1, f 2}`. -/
theorem val_ofFinEmb_fin_three {α : Type*} [DecidableEq α] (f : Fin 3 ↪ α) :
    (ofFinEmb 3 α f : Finset α) = {f 0, f 1, f 2} := by
  ext v
  simp [val_ofFinEmb, Fin.exists_fin_succ, eq_comm]

/-- The number of `n`-element subsets of a finite type `α` is `(card α).choose n`. -/
theorem fintypeCard {α : Type*} [Fintype α] (n : ℕ) :
    Fintype.card (powersetCard α n) = (Fintype.card α).choose n := by
  rw [← Nat.card_eq_fintype_card, powersetCard.card, Nat.card_eq_fintype_card]

/-- An enumeration of the `j`-element subsets of `Fin m` by `Fin (m.choose j)`. -/
noncomputable def finChooseEquiv (m j : ℕ) : powersetCard (Fin m) j ≃ Fin (m.choose j) :=
  Fintype.equivFinOfCardEq <| by rw [fintypeCard, Fintype.card_fin]

/-- A product over the `n`-element subsets of a finite type is the product over the `n`-element
members of `Finset.univ.powersetCard n`. -/
@[to_additive /-- A sum over the `n`-element subsets of a finite type is the sum over the
`n`-element members of `Finset.univ.powersetCard n`. -/]
theorem prod_eq_prod_powersetCard_univ {α β : Type*} [CommMonoid β] [Fintype α] (n : ℕ)
    (g : Finset α → β) :
    ∏ t : powersetCard α n, g t = ∏ t ∈ Finset.univ.powersetCard n, g t :=
  (Finset.prod_subtype _ (fun _ ↦ Finset.mem_powersetCard_univ.trans mem_iff.symm) g).symm

/-- **Double counting over the `n`-element subsets of a finite type**: for `0 < n`, the product
over the `n`-element subsets of the products over their elements is
`(∏ i, f i) ^ (card α - 1).choose (n - 1)`. -/
@[to_additive /-- **Double counting over the `n`-element subsets of a finite type**: for `0 < n`,
the sum over the `n`-element subsets of the sums over their elements is
`(card α - 1).choose (n - 1) • ∑ i, f i`. -/]
theorem prod_prod {α β : Type*} [CommMonoid β] [Fintype α] {n : ℕ} (hn : 0 < n) (f : α → β) :
    ∏ t : powersetCard α n, ∏ i ∈ (t : Finset α), f i =
      (∏ i, f i) ^ (Fintype.card α - 1).choose (n - 1) := by
  rw [← Finset.card_univ, ← Finset.prod_powersetCard_prod hn]
  exact prod_eq_prod_powersetCard_univ n fun t ↦ ∏ i ∈ t, f i

/-- The product over the `r`-element subsets `S` of a finite type of `f (∏_{i ∈ S} d i)` is the
product of `f` over the products of the `r`-element sub-multisets of the values of `d`, counted
with multiplicity. -/
theorem prod_eq_multiset_prod_powersetCard {α M K : Type*} [Fintype α] [CommMonoid M]
    [CommMonoid K] (d : α → K) (f : K → M) (r : ℕ) :
    ∏ S : powersetCard α r, f (∏ i ∈ (S : Finset α), d i) =
      (((Finset.univ.val.map d).powersetCard r).map fun s ↦ f s.prod).prod := by
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Finset.map_val_val_powersetCard,
    Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  exact prod_eq_prod_powersetCard_univ r fun S ↦ f (∏ i ∈ S, d i)

variable {β : Type*} {r : ℕ}

/-- The embeddings `Fin r ↪ β` with unordered image `t` correspond to the embeddings of `Fin r`
into `t`. -/
def ofFinEmbFiberEquiv (t : Set.powersetCard β r) :
    {f : Fin r ↪ β // ofFinEmb r β f = t} ≃ (Fin r ↪ t.val) where
  toFun f :=
    ⟨fun i ↦ ⟨f.val i, by rcases f with ⟨f, rfl⟩; simp⟩,
      fun _ _ h ↦ f.val.injective (congrArg Subtype.val h)⟩
  invFun g :=
    ⟨g.trans (Function.Embedding.subtype _), eq_iff_subset.2 fun b hb ↦ by
      obtain ⟨i, rfl⟩ := (mem_ofFinEmb_iff_mem_range r β _ b).1 (mem_coe_iff.1 hb)
      exact (g i).property⟩
  left_inv _ := Subtype.ext (Function.Embedding.ext fun _ ↦ rfl)
  right_inv _ := Function.Embedding.ext fun _ ↦ Subtype.ext rfl

/-- The embedding `ofFinEmbFiberEquiv t f` takes the same values as `f`. -/
@[simp]
theorem ofFinEmbFiberEquiv_apply_coe (t : Set.powersetCard β r)
    (f : {f : Fin r ↪ β // ofFinEmb r β f = t}) (i : Fin r) :
    (ofFinEmbFiberEquiv t f i : β) = f.val i :=
  (rfl)

/-- The embedding `(ofFinEmbFiberEquiv t).symm g` takes the same values as `g`. -/
@[simp]
theorem ofFinEmbFiberEquiv_symm_apply_coe (t : Set.powersetCard β r)
    (g : Fin r ↪ t.val) (i : Fin r) :
    ((ofFinEmbFiberEquiv t).symm g).val i = (g i : β) :=
  (rfl)

/-- Exactly `r!` embeddings `Fin r ↪ β` have a prescribed `r`-element subset `t` as unordered
image. -/
theorem natCard_ofFinEmb_eq (t : Set.powersetCard β r) :
    Nat.card {f : Fin r ↪ β // ofFinEmb r β f = t} = r.factorial := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ by rw [Subtype.ext_iff, val_ofFinEmb]),
    TauCeti.natCard_embedding_map_univ_eq_factorial (by rw [t.prop, Fintype.card_fin]),
    Fintype.card_fin]

/-- Precomposing an embedding `Fin r ↪ β` with a permutation of `Fin r` leaves its unordered
image unchanged. -/
@[simp]
theorem ofFinEmb_trans_perm (σ : Equiv.Perm (Fin r)) (f : Fin r ↪ β) :
    ofFinEmb r β (σ.toEmbedding.trans f) = ofFinEmb r β f :=
  SetLike.coe_injective <| by
    simp only [coe_ofFinEmb, Function.Embedding.coe_trans, Equiv.coe_toEmbedding]
    exact σ.surjective.range_comp f

/-- Precomposing an injective `r`-tuple with a permutation of `Fin r` leaves its unordered
image unchanged. -/
@[simp]
theorem ofFinEmb_comp_perm (σ : Equiv.Perm (Fin r)) (x : Fin r → β)
    (h : Function.Injective (x ∘ σ)) :
    ofFinEmb r β ⟨x ∘ σ, h⟩ = ofFinEmb r β ⟨x, (σ.injective_comp x).1 h⟩ := by
  have htr : (⟨x ∘ σ, h⟩ : Fin r ↪ β) = σ.toEmbedding.trans ⟨x, (σ.injective_comp x).1 h⟩ :=
    Function.Embedding.ext fun _ ↦ rfl
  rw [htr, ofFinEmb_trans_perm]

/-- Two embeddings `Fin r ↪ β` have the same unordered image if and only if they differ by a
permutation of `Fin r`. -/
theorem ofFinEmb_eq_iff_exists_perm (f g : Fin r ↪ β) :
    ofFinEmb r β f = ofFinEmb r β g ↔ ∃ σ : Equiv.Perm (Fin r), ⇑f = ⇑g ∘ σ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfg : Set.range f = Set.range g := by rw [← coe_ofFinEmb, h, coe_ofFinEmb]
    -- `σ i` is the unique preimage under `g` of `f i`, which lies in `Set.range g`.
    refine ⟨(Equiv.ofInjective f f.injective).trans <| (Set.equivOfEq hfg).trans
      (Equiv.ofInjective g g.injective).symm, funext fun i ↦ ?_⟩
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.ofInjective_apply,
      Set.equivOfEq_apply, Equiv.apply_ofInjective_symm]
  · rintro ⟨σ, hfg⟩
    have htr : f = σ.toEmbedding.trans g := Function.Embedding.ext (congrFun hfg)
    rw [htr, ofFinEmb_trans_perm]

end Set.powersetCard

namespace Equiv

variable {α β γ : Type*}

/-- A bijection `e : α ≃ β` induces a bijection of the `k`-element subsets of `α` with those of
`β`, given by `s ↦ s.map e`. -/
def finsetCardCongr (e : α ≃ β) (k : ℕ) :
    {s : Finset α | s.card = k} ≃ {s : Finset β | s.card = k} :=
  e.finsetCongr.subtypeEquiv fun s => by simp

/-- The bijection `e.finsetCardCongr k` sends `s` to `s.map e`. -/
@[simp]
theorem val_finsetCardCongr_apply (e : α ≃ β) (k : ℕ) (s : {s : Finset α | s.card = k}) :
    (e.finsetCardCongr k s : Finset β) = (s : Finset α).map e.toEmbedding :=
  (rfl)

/-- The bijection `e.finsetCardCongr k` is the map of `k`-element subsets induced by the
embedding `e.toEmbedding`. -/
theorem finsetCardCongr_apply_eq_map (e : α ≃ β) (k : ℕ) (s : Set.powersetCard α k) :
    e.finsetCardCongr k s = Set.powersetCard.map k e.toEmbedding s :=
  (rfl)

/-- The identity of `α` induces the identity of its `k`-element subsets. -/
@[simp]
theorem finsetCardCongr_refl (k : ℕ) : (Equiv.refl α).finsetCardCongr k = Equiv.refl _ := by
  ext s : 2
  simp

/-- The bijection induced by a composite of bijections is the composite of the induced
bijections. -/
@[simp]
theorem finsetCardCongr_trans (e : α ≃ β) (f : β ≃ γ) (k : ℕ) :
    (e.trans f).finsetCardCongr k = (e.finsetCardCongr k).trans (f.finsetCardCongr k) := by
  ext s : 2
  simp [Finset.map_map]

/-- The inverse of the bijection induced by `e` is induced by `e.symm`. -/
@[simp]
theorem finsetCardCongr_symm (e : α ≃ β) (k : ℕ) :
    (e.finsetCardCongr k).symm = e.symm.finsetCardCongr k :=
  (rfl)

/-- Any `k`-element subset of `α` is carried to any other by the bijection induced by a
permutation of `α`. -/
theorem Perm.exists_finsetCardCongr_apply_eq {k : ℕ} (A B : {s : Finset α | s.card = k}) :
    ∃ σ : Equiv.Perm α, σ.finsetCardCongr k A = B :=
  let ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (A : Finset α) B (A.property.trans B.property.symm)
  ⟨σ, Subtype.ext hσ⟩

end Equiv

namespace Set.powersetCard

/-- Counting the `n`-element subsets with a property is unchanged by transporting them along an
equivalence of the ground types. -/
theorem card_filter_map_equiv {α β : Type*} [Fintype α] [Fintype β] (n : ℕ) (e : α ≃ β)
    (p : powersetCard β n → Prop) [DecidablePred p] :
    (Finset.univ.filter fun s : powersetCard α n ↦ p (map n e.toEmbedding s)).card =
      (Finset.univ.filter p).card :=
  Finset.card_equiv (e.finsetCardCongr n) fun _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

/-- Counting the `n`-element subsets whose underlying finite sets have a property is counting the
finite sets with that property in `Finset.univ.powersetCard n`. -/
theorem card_filter_val {α : Type*} [Fintype α] (n : ℕ) (q : Finset α → Prop) [DecidablePred q] :
    (Finset.univ.filter fun s : powersetCard α n ↦ q s.val).card =
      ((Finset.univ.powersetCard n).filter q).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext s
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
    Finset.mem_powersetCard, Finset.subset_univ, mem_iff]
  tauto

section

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {t k : ℕ}

/-- The number of ambient `k`-sets containing a given `t`-set. -/
theorem card_filter_subset_val (htk : t ≤ k) (T : powersetCard α t) :
    #{B : powersetCard α k | T.val ⊆ B.val} = (Fintype.card α - t).choose (k - t) := by
  rw [card_filter_val k (T.val ⊆ ·),
    card_filter_powersetCard_subset T.val Finset.univ k (Finset.subset_univ _)
      (by rwa [card_eq T]), card_univ, card_eq T]

/-- Counting incident pairs of a `t`-set and a sampled block gives
`C(n,t) c = |Y| C(k,t)` when each `t`-set is in `c` sampled blocks. -/
theorem choose_mul_eq_card_mul_choose_of_card_filter_subset_eq
    {Y : Finset (powersetCard α k)} {c : ℕ}
    (h : ∀ T : powersetCard α t, #{B ∈ Y | T.val ⊆ B.val} = c) :
    (Fintype.card α).choose t * c = #Y * k.choose t := by
  rw [← fintypeCard t, ← card_univ]
  refine card_mul_eq_card_mul (fun (T : powersetCard α t) (B : powersetCard α k) =>
    T.val ⊆ B.val) (fun T _ => h T) ?_
  intro B _
  have heq : ((Finset.univ : Finset α).powersetCard t).filter (· ⊆ B.val) =
      B.val.powersetCard t := by
    ext S
    simp only [mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
  rw [bipartiteBelow, card_filter_val t (· ⊆ B.val), heq, card_powersetCard, card_eq B]

/-- If every `t`-set lies in `c` sampled blocks, then `c` is the ambient count times the
sample density, with denominators cleared. -/
theorem mul_choose_eq_of_card_filter_subset_eq (htk : t ≤ k)
    {Y : Finset (powersetCard α k)} {c : ℕ}
    (h : ∀ T : powersetCard α t, #{B ∈ Y | T.val ⊆ B.val} = c) :
    c * (Fintype.card α).choose k = #Y * (Fintype.card α - t).choose (k - t) := by
  by_cases hk : k ≤ Fintype.card α
  case neg =>
    have hY : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B _ => hk (le_card B)
    simp [hY, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
  apply mul_left_cancel₀ (Nat.choose_ne_zero_iff.mpr (htk.trans hk))
  rw [← mul_assoc, choose_mul_eq_card_mul_choose_of_card_filter_subset_eq h,
    mul_assoc, mul_comm (k.choose t), Nat.choose_mul htk,
    mul_left_comm #Y]

end

/-- If `card ι ≤ k` and `card ι + k ≤ card α`, there are disjoint pairs
`{p (.inl r), p (.inr r)}` of points of `α` indexed by `ι` and a `k`-element subset containing the
first point of every pair and the second point of none. -/
theorem exists_embedding_sum_inl_mem_inr_notMem {α ι : Type*} [Fintype α] [Fintype ι] {k : ℕ}
    (hk : Fintype.card ι ≤ k) (hn : Fintype.card ι + k ≤ Fintype.card α) :
    ∃ (p : ι ⊕ ι ↪ α) (B : powersetCard α k),
      (∀ r, p (.inl r) ∈ B.val) ∧ ∀ r, p (.inr r) ∉ B.val := by
  classical
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := k) (by
    rw [Finset.card_univ]
    omega)
  obtain ⟨e₁⟩ := Function.Embedding.nonempty_of_card_le
    (α := ι) (β := {x // x ∈ B}) (by simp [hB, hk])
  obtain ⟨e₂⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := {x // x ∉ B}) (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hB]
    omega)
  exact ⟨(e₁.sumMap e₂).trans (Equiv.sumCompl fun x => x ∈ B).toEmbedding,
    ofCard hB, fun r => by simp, fun r => by simpa using (e₂ r).property⟩

open Finset in
/-- **Counting exchanges.** For a `k`-subset `t`, a set `A ⊆ t` and a set `B` disjoint from `t`,
exactly `#A * #B` of the `k`-subsets of `ι` arise from `t` by exchanging an element of `A` for an
element of `B`. -/
theorem card_filter_exists_eq_insert_erase {ι : Type*} [DecidableEq ι] [Fintype ι] {k : ℕ}
    (t : {s : Finset ι | s.card = k}) {A B : Finset ι} (hA : A ⊆ t) (hB : Disjoint B t) :
    #{u : {s : Finset ι | s.card = k} | ∃ a ∈ A, ∃ b ∈ B,
      (u : Finset ι) = insert b ((t : Finset ι).erase a)} = #A * #B := by
  have ht : #(t : Finset ι) = k := t.property
  rw [← card_product]
  symm
  refine card_bij (fun p hp ↦ ⟨insert p.2 ((t : Finset ι).erase p.1),
      (card_insert_erase (hA (mem_product.1 hp).1)
        (Finset.disjoint_left.1 hB (mem_product.1 hp).2)).trans ht⟩)
    (fun p hp ↦ ?_) (fun p hp q hq h ↦ ?_) (fun u hu ↦ ?_)
  · rw [mem_product] at hp
    exact mem_filter.2 ⟨Finset.mem_univ _, _, hp.1, _, hp.2, rfl⟩
  · rw [mem_product] at hp hq
    have h' : insert p.2 ((t : Finset ι).erase p.1) = insert q.2 ((t : Finset ι).erase q.1) :=
      congrArg Subtype.val h
    have hpt := Finset.disjoint_left.1 hB hp.2
    have hqt := Finset.disjoint_left.1 hB hq.2
    have hb : p.2 = q.2 := by
      have := h' ▸ Finset.mem_insert_self p.2 _
      grind
    have ha : p.1 = q.1 := by
      by_contra hne
      have := h' ▸ (Finset.mem_insert_of_mem (mem_erase.2 ⟨fun h ↦ hne h.symm, hA hq.1⟩) :
        q.1 ∈ insert p.2 ((t : Finset ι).erase p.1))
      grind
    exact Prod.ext ha hb
  · obtain ⟨a, ha, b, hb, h⟩ := (mem_filter.1 hu).2
    exact ⟨(a, b), mem_product.2 ⟨ha, hb⟩, Subtype.ext h.symm⟩

end Set.powersetCard
