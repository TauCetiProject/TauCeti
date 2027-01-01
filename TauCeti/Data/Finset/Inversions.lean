/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Cover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import TauCeti.Logic.Equiv.Basic

/-!
# Inversions of a map on a finite set

For a map `f : α → β` between types equipped with `<` and a finite set `s ⊆ α`, the inversions of
`f` on `s` are the pairs `(a, b)` of elements of `s` with `a < b` whose order `f` reverses,
`f b < f a`. When `α` and `β` are linear orders and `f` is injective on `s`, the parity of their
number is the sign of the permutation of `s` obtained by comparing the order of `s` with the order
of its image `f(s)`. For a permutation `σ` of `Fin n`, `TauCeti.sign_eq_neg_one_pow_card_inversion`
identifies `(-1) ^ #(Finset.univ.inversions σ)` with `Equiv.Perm.sign σ`.

These signs compare two orderings of the same finite set. In a signed cube totalization the edge
`S ⟶ S ∪ {a}` carries the sign `(-1) ^ #{b ∈ S | b < a}`, and reordering the indices of the cube
by an injective map `f` changes these signs by the inversion signs of `f` on the two vertices of
the edge (`Finset.neg_one_pow_card_inversions_insert`). Inversion signs are multiplicative under
composition of maps that are injective on the finite sets involved
(`Finset.neg_one_pow_card_inversions_comp`).

## Main definitions

* `Finset.inversions f s`: the pairs `(a, b)` of elements of `s` with `a < b` and `f b < f a`.

## Main results

* `Finset.inversions_univ`: on a whole finite type, the inversions are all pairs `a < b` with
  `f b < f a`.
* `Finset.prod_inversions` and `Finset.prod_univ_inversions`: a product over the inversions of `f`
  on `s` (or on a whole finite type) is the double product over all pairs `(i, j)` of the factors
  at the inversions, and `1` elsewhere.
* `Finset.inversions_map_symm` and `Finset.card_inversions_map_symm`: the inversions of `e.symm`
  on `e(s)` are the images of the inversions of `e` on `s` with their entries exchanged, so `e` and
  `e.symm` have equally many inversions.
* `Finset.inversions_eq_empty_of_monotoneOn` and `Finset.inversions_eq_empty_iff`: a map has no
  inversions on `s` if (and, for a partial order into a linear order, only if) it is monotone on
  `s`.
* `Finset.card_inversions_comp_swap_lt`: exchanging the values at an inversion of `f` on `s`
  strictly lowers the inversion count, for any preorders.
* `Finset.prod_inversions_insert` and `Finset.card_inversions_insert`: adjoining a new element `a`
  to `s` splits a product over (or the count of) the inversions on `insert a s` into those on `s`
  and those involving `a`.
* `Finset.notMem_inversions_iff`: for a map into a linear order, a pair `i < j` of elements of `s`
  is not an inversion exactly when `f i ≤ f j`.
* `Finset.card_inversions_comp_strictAnti_add_card_inversions`: for `f` injective on `s` and a
  strictly decreasing `g`, the numbers of inversions of `g ∘ f` and of `f` on `s` add up to
  `(#s).choose 2`.
* `Finset.card_inversions_toDual_comp`: comparing the values of a map injective on `s` in the
  reversed order turns `m` inversions into `(#s).choose 2 - m`.
* `Finset.inversions_comp_swap`: swapping adjacent entries that are in strictly increasing order
  adds their inversion and relabels the others.
* `Finset.mk_notMem_map_inversions_swap`: the exchanged increasing pair is absent from the
  relabelled inversions.
* `Finset.card_inversions_comp_swap_add_one`: exchanging the values at an inversion `(i, j)` with
  `i ⋖ j` removes exactly one inversion.
* `Finset.neg_one_pow_card_inversions_comp_swap`: exchanging adjacent unequal entries flips the
  inversion sign.
* `Finset.prod_lt_comp_swap_mul` and `Finset.sum_lt_comp_swap`: exchanging adjacent indices in a
  weighted product or sum over ordered pairs of `s` replaces only their mutual contribution.
* `Finset.card_inversions_insert_add_card_filter_lt`: comparing the inversions on `insert a s` and
  on `s` against the elements of `s` below `a`, those with value below `f a`, and those below `a`
  with value equal to `f a`, up to an even number.
* `Finset.neg_one_pow_card_inversions_insert`: the inversion sign of `f` on `insert a s`, compared
  with that on `s`, is the sign relating the number of elements of `s` below `a` to the number of
  elements of `s` with value below `f a`, whenever no element of `s` below `a` has the value `f a`.
* `Finset.even_card_inversions_comp`: the inversion counts of `f` on `s`, of `g` on `f(s)` and of
  `g ∘ f` on `s` add up to an even number, for `f` injective on `s` and `g` injective on `f(s)`.
* `Finset.neg_one_pow_card_inversions_comp`: the inversion sign of `g ∘ f` on `s` is the product
  of the inversion signs of `f` on `s` and of `g` on `f(s)`, for `f` injective on `s` and `g`
  injective on `f(s)`.
* `Finset.card_univ_inversions_append`: the inversions of a concatenation are those within each
  word and the cross inversions between them.
* `Finset.prod_univ_inversions_eq_comp_succAbove`: deleting the entry at `k` of a tuple splits
  a product over its inversions into the product over the inversions of the remaining entries and
  the factors at the inversions involving `k`.
* `Finset.card_univ_inversions_eq_comp_succAbove`: deleting the entry at `k` of a tuple removes
  the inversions involving `k`.
* `Finset.neg_one_pow_card_univ_inversions_comp_succAbove`: the inversion sign of a tuple compared
  with the inversion sign of the tuple with its entry at `k` deleted.
* `Finset.inversions_univ_rev`: every increasing pair is an inversion of the reversal.
* `Finset.card_univ_inversions_rev`: the reversal of `Fin n` has `n.choose 2` inversions.
* `Finset.card_univ_inversions_single`: for `c > 0`, the indicator `Pi.single l c` on `Fin n` has
  `n - 1 - l` inversions.
* `Finset.card_univ_inversions_comp_comp_rev`: reading a word backwards, with the order of the
  letters reversed, preserves the number of inversions.
* `Finset.card_univ_inversions_comp_rev_add_card_univ_inversions`: the numbers of inversions of a
  word of length `n` with distinct letters and of its reversal add up to `n.choose 2`.
* `Finset.card_univ_inversions_comp_rev`: the reversal `w ∘ Fin.rev` of a word `w` of length `n`
  with distinct letters has `n.choose 2` minus the number of inversions of `w`.
* `Finset.neg_one_pow_card_univ_inversions_comp_rev`: reversing an injective tuple of length `n`
  multiplies its inversion sign by `(-1) ^ n.choose 2`.
* `Equiv.Perm.eq_one_of_monotone`: a monotone permutation of a well-ordered type, for instance of a
  finite linear order, is the identity.
* `exists_covBy_inversion_of_not_monotone`: a non-monotone map from a finite partial order to a
  linear order has an adjacent inversion `i ⋖ j` with `f j < f i`.
* `Equiv.Perm.inversions_swap_mul_of_lt`: swapping adjacent target values in increasing
  source order inserts exactly the inversion between their preimages.
* `Equiv.Perm.prod_inversions_inv` and `Equiv.Perm.sum_inversions_inv`: inversion reindexes a
  weighted inversion product or sum by exchanging the images in each source pair.
-/

public section

open Function

namespace Finset

variable {α β γ : Type*}

section LT

variable [LT α] [DecidableLT α] [LT β] [DecidableLT β]

/-- The inversions of `f` on `s`: the pairs `(a, b)` of elements of `s` with `a < b` whose order
`f` reverses, `f b < f a`. -/
def inversions (f : α → β) (s : Finset α) : Finset (α × α) :=
  {p ∈ s ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1}

@[simp]
theorem mem_inversions {f : α → β} {s : Finset α} {p : α × α} :
    p ∈ s.inversions f ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ f p.2 < f p.1 := by
  simp [inversions, and_assoc]

/-- Every inversion of `f` on `s` is an increasing pair of elements of `s`. -/
theorem inversions_subset_filter_lt (s : Finset α) (f : α → β) :
    s.inversions f ⊆ (s ×ˢ s).filter (fun p => p.1 < p.2) := by
  intro p hp
  obtain ⟨hi, hj, hij, _⟩ := mem_inversions.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩

@[simp]
theorem inversions_empty (f : α → β) : (∅ : Finset α).inversions f = ∅ := by
  ext
  simp

/-- On the whole of a finite type, the inversions of `f` are all the pairs `a < b` with
`f b < f a`. -/
theorem inversions_univ [Fintype α] (f : α → β) :
    univ.inversions f = univ.filter fun p : α × α ↦ p.1 < p.2 ∧ f p.2 < f p.1 := by
  rw [inversions, univ_product_univ]

/-- A product over the inversions of `f` on `s` is the double product over all pairs `(i, j)` of
elements of `s` whose factor is `w i j` when `i < j` and `f j < f i`, and `1` otherwise. -/
@[to_additive /-- A sum over the inversions of `f` on `s` is the double sum over all pairs `(i, j)`
of elements of `s` whose term is `w i j` when `i < j` and `f j < f i`, and `0` otherwise. -/]
theorem prod_inversions {M : Type*} [CommMonoid M] (s : Finset α) (f : α → β) (w : α → α → M) :
    ∏ p ∈ s.inversions f, w p.1 p.2 =
      ∏ i ∈ s, ∏ j ∈ s, if i < j ∧ f j < f i then w i j else 1 := by
  rw [inversions, prod_filter, prod_product]

/-- A product over the inversions of `f` on a whole finite type is the double product over all
pairs `(i, j)` whose factor is `w i j` when `i < j` and `f j < f i`, and `1` otherwise. -/
@[to_additive /-- A sum over the inversions of `f` on a whole finite type is the double sum over
all pairs `(i, j)` whose term is `w i j` when `i < j` and `f j < f i`, and `0` otherwise. -/]
theorem prod_univ_inversions {M : Type*} [CommMonoid M] [Fintype α] (f : α → β)
    (w : α → α → M) :
    ∏ p ∈ univ.inversions f, w p.1 p.2 = ∏ i, ∏ j, if i < j ∧ f j < f i then w i j else 1 :=
  prod_inversions univ f w

/-- The inversions of `f` on `s` only depend on the values of `f` on `s`. -/
theorem inversions_congr {f g : α → β} {s : Finset α} (h : ∀ a ∈ s, f a = g a) :
    s.inversions f = s.inversions g := by
  ext ⟨a, b⟩
  simp only [mem_inversions]
  exact and_congr_right fun ha ↦ and_congr_right fun hb ↦ by rw [h a ha, h b hb]

/-- The inversions of the inverse of an equivalence `e` on `e(s)` are the images of the inversions
of `e` on `s`, with their entries exchanged. -/
theorem inversions_map_symm (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).inversions e.symm =
      (s.inversions e).map ((Equiv.prodComm α α).trans (e.prodCongr e)).toEmbedding := by
  ext ⟨c, d⟩
  simp only [mem_inversions, mem_map_equiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.apply_symm_apply]
  tauto

/-- **The inverse of an equivalence reverses as many pairs.** The pairs of `e(s)` whose order
`e.symm` reverses are the images of the pairs of `s` whose order `e` reverses, with their entries
exchanged. -/
theorem card_inversions_map_symm (e : α ≃ β) (s : Finset α) :
    #((s.map e.toEmbedding).inversions e.symm) = #(s.inversions e) := by
  rw [inversions_map_symm, card_map]

end LT

section Preorder

/-- A map that is monotone on `s` has no inversions on `s`. -/
theorem inversions_eq_empty_of_monotoneOn [Preorder α] [DecidableLT α] [Preorder β] [DecidableLT β]
    {f : α → β} {s : Finset α} (hf : MonotoneOn f s) : s.inversions f = ∅ := by
  ext p
  simp only [mem_inversions, notMem_empty, iff_false, not_and]
  exact fun h₁ h₂ h ↦ (hf h₁ h₂ h.le).not_gt

/-- On a partial order, a map into a linear order has no inversions on `s` if and only if it is
monotone on `s`. -/
theorem inversions_eq_empty_iff [PartialOrder α] [DecidableLT α] [LinearOrder β]
    {f : α → β} {s : Finset α} : s.inversions f = ∅ ↔ MonotoneOn f s := by
  refine ⟨fun h a ha b hb hab ↦ ?_, inversions_eq_empty_of_monotoneOn⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact not_lt.mp fun hgt ↦
      notMem_empty (a, b) (h ▸ mem_inversions.mpr ⟨ha, hb, hlt, hgt⟩)

@[simp]
theorem inversions_id [Preorder α] [DecidableLT α] (s : Finset α) : s.inversions id = ∅ :=
  inversions_eq_empty_of_monotoneOn monotoneOn_id

/-- **Exchanging the values at an inversion lowers the inversion count.** If `(i, j)` is an
inversion of `f` on `s`, then `f ∘ swap i j`, which takes the value `f j` at `i` and `f i` at `j`,
has strictly fewer inversions on `s` than `f`. -/
theorem card_inversions_comp_swap_lt [Preorder α] [DecidableEq α] [DecidableLT α]
    [Preorder β] [DecidableLT β] {f : α → β} {s : Finset α} {i j : α}
    (h : (i, j) ∈ s.inversions f) :
    #(s.inversions (f ∘ Equiv.swap i j)) < #(s.inversions f) := by
  set τ := Equiv.swap i j
  obtain ⟨hi, hj, hij, hfij⟩ := mem_inversions.mp h
  have hτmem {x : α} : τ x ∈ s ↔ x ∈ s := by
    simp only [τ, Equiv.swap_apply_def]; split_ifs <;> simp_all
  -- Send an inversion `p` of `f ∘ τ` to `τ p` if `τ` keeps it ordered, and to `p` otherwise.
  let m : α × α → α × α := fun p ↦ if τ p.1 < τ p.2 then (τ p.1, τ p.2) else p
  refine (card_le_card_of_injOn m (fun ⟨a, b⟩ hp ↦ ?_) fun ⟨a, b⟩ hp ⟨c, d⟩ hq he ↦ ?_).trans_lt
    (card_erase_lt_of_mem h)
  · obtain ⟨ha, hb, hab, hfab⟩ := mem_inversions.mp hp
    simp only [coe_erase, Set.mem_sdiff, mem_coe, mem_inversions, Set.mem_singleton_iff, m]
    split_ifs with hτ
    · refine ⟨⟨hτmem.mpr ha, hτmem.mpr hb, hτ, hfab⟩, fun heq ↦ ?_⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact hij.asymm ((by simpa [τ] using congrArg τ h1 : a = j) ▸
        (by simpa [τ] using congrArg τ h2 : b = i) ▸ hab)
    · have hne : (a, b) ≠ (i, j) := fun heq ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hfij.asymm (by simpa [τ] using hfab)
      refine ⟨⟨ha, hb, hab, ?_⟩, hne⟩
      have hsub : i = a ∨ j = b := by
        by_contra hnot; push Not at hnot; apply hτ
        simp only [τ, Equiv.swap_apply_def, hnot.1.symm, hnot.2.symm, ite_false]
        split_ifs with h1 h2 h2
        · exact absurd (h1 ▸ h2 ▸ hab) hij.asymm
        · exact hij.trans (h1 ▸ hab)
        · exact (h2 ▸ hab).trans hij
        · exact hab
      rcases hsub with rfl | rfl
      · have hbj : b ≠ j := fun hbj ↦ hne (Prod.ext rfl hbj)
        exact (by simpa [τ, Equiv.swap_apply_of_ne_of_ne hab.ne' hbj] using hfab : f b < f j).trans
          hfij
      · have hai : a ≠ i := fun hai ↦ hne (Prod.ext hai rfl)
        exact hfij.trans
          (by simpa [τ, Equiv.swap_apply_of_ne_of_ne hai hab.ne] using hfab : f i < f a)
  · obtain ⟨_, _, hab, _⟩ := mem_inversions.mp hp; obtain ⟨_, _, hcd, _⟩ := mem_inversions.mp hq
    simp only [m] at he; split_ifs at he with h1 h2 h2
    · obtain ⟨hac, hbd⟩ := Prod.mk.inj he; exact Prod.ext (τ.injective hac) (τ.injective hbd)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact absurd (by simpa [τ] using hab) h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact absurd (by simpa [τ] using hcd) h1
    · exact he

/-- An increasing pair cannot be the image of an inversion under the swap of its entries. -/
theorem mk_notMem_map_inversions_swap [Preorder α] [DecidableEq α] [DecidableLT α]
    [LT β] [DecidableLT β] {f : α → β} {s : Finset α} {i j : α} (hij : i < j) :
    (i, j) ∉ (s.inversions f).map
      (Equiv.prodCongr (Equiv.swap i j) (Equiv.swap i j)).toEmbedding := by
  simp only [mem_map_equiv, Equiv.prodCongr_symm, Equiv.symm_swap,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mem_inversions]
  exact fun ⟨_, _, hji, _⟩ ↦ lt_asymm hij hji

/-- Adjoining a new element `a` to `s` splits a product over the inversions on `insert a s` into
the product over the inversions on `s`, the factors at `(b, a)` with `b < a`, and the factors at
`(a, b)` with `a < b`. -/
@[to_additive /-- Adjoining a new element `a` to `s` splits a sum over the inversions on
`insert a s` into the sum over the inversions on `s`, the terms at `(b, a)` with `b < a`, and the
terms at `(a, b)` with `a < b`. -/]
theorem prod_inversions_insert [Preorder α] [DecidableEq α] [DecidableLT α]
    [LT β] [DecidableLT β] {M : Type*} [CommMonoid M] (f : α → β) {s : Finset α} {a : α}
    (ha : a ∉ s) (w : α → α → M) :
    ∏ p ∈ (insert a s).inversions f, w p.1 p.2 =
      (∏ p ∈ s.inversions f, w p.1 p.2) * (∏ b ∈ s with b < a ∧ f a < f b, w b a) *
        ∏ b ∈ s with a < b ∧ f b < f a, w a b := by
  have hdecomp : (insert a s).inversions f = s.inversions f ∪
      {b ∈ s | b < a ∧ f a < f b}.image (·, a) ∪ {b ∈ s | a < b ∧ f b < f a}.image (a, ·) := by
    ext ⟨x, y⟩
    simp only [mem_inversions, mem_insert, mem_union, mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | hx, rfl | hy, hxy, hf⟩
      · exact absurd hxy (lt_irrefl _)
      · exact Or.inr ⟨y, ⟨hy, hxy, hf⟩, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨x, ⟨hx, hxy, hf⟩, rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨hx, hy, hxy, hf⟩)
    · rintro ((⟨hx, hy, hxy, hf⟩ | ⟨b, ⟨hb, hba, hfb⟩, rfl, rfl⟩) | ⟨b, ⟨hb, hab, hfb⟩, rfl, rfl⟩)
      · exact ⟨Or.inr hx, Or.inr hy, hxy, hf⟩
      · exact ⟨Or.inr hb, Or.inl rfl, hba, hfb⟩
      · exact ⟨Or.inl rfl, Or.inr hb, hab, hfb⟩
  rw [hdecomp, prod_union, prod_union,
    prod_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1,
    prod_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
  · rw [disjoint_left]
    simp only [mem_inversions, mem_image, mem_filter, not_exists, not_and]
    rintro p ⟨-, hp, -⟩ b - rfl
    exact ha hp
  · rw [disjoint_left]
    simp only [mem_union, mem_inversions, mem_image, mem_filter, not_exists, not_and]
    rintro p (⟨hp, -⟩ | ⟨b, ⟨hb, -⟩, rfl⟩) c - h
    · subst h
      exact ha hp
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact ha hb

/-- Adjoining a new element `a` to `s` adds the inversions `(b, a)` with `b < a` and the
inversions `(a, b)` with `a < b`. -/
theorem card_inversions_insert [Preorder α] [DecidableEq α] [DecidableLT α]
    [LT β] [DecidableLT β] (f : α → β) {s : Finset α} {a : α} (ha : a ∉ s) :
    #((insert a s).inversions f) = #(s.inversions f) + #{b ∈ s | b < a ∧ f a < f b} +
      #{b ∈ s | a < b ∧ f b < f a} := by
  simpa only [card_eq_sum_ones] using sum_inversions_insert f ha fun _ _ ↦ 1

/-- For a map into a linear order, a pair `i < j` of elements of `s` fails to be an inversion of
`f` on `s` exactly when `f i ≤ f j`. -/
theorem notMem_inversions_iff [LT α] [DecidableLT α] [LinearOrder β] {f : α → β} {s : Finset α}
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) :
    (i, j) ∉ s.inversions f ↔ f i ≤ f j := by
  simp [mem_inversions, hi, hj, hij]

/-- Postcomposing a map injective on `s` with a strictly decreasing map turns its noninversions on
`s` into inversions. The complement is taken among the pairs `a < b` in `s`. -/
theorem inversions_comp_strictAnti [Preorder α] [DecidableEq α] [DecidableLT α] [LinearOrder β]
    [Preorder γ] [DecidableLT γ] {f : α → β} {s : Finset α} (hf : Set.InjOn f s)
    {g : β → γ} (hg : StrictAnti g) :
    s.inversions (g ∘ f) = ((s ×ˢ s).filter fun p => p.1 < p.2) \ s.inversions f := by
  ext ⟨i, j⟩
  simp only [mem_inversions, Function.comp_apply, hg.lt_iff_gt, mem_sdiff, mem_filter,
    mem_product]
  constructor
  · rintro ⟨hi, hj, hij, h⟩
    exact ⟨⟨⟨hi, hj⟩, hij⟩, fun h' => h.not_gt h'.2.2.2⟩
  · rintro ⟨⟨⟨hi, hj⟩, hij⟩, h⟩
    exact ⟨hi, hj, hij, lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨hi, hj, hij, h'⟩)
      (hf.ne hi hj hij.ne)⟩

/-- Postcomposing a map `f` injective on `s` with a strictly decreasing map `g` exchanges
inversions and noninversions, so the numbers of inversions of `g ∘ f` and of `f` on `s` add up to
the number `(#s).choose 2` of pairs `a < b` of elements of `s`. -/
theorem card_inversions_comp_strictAnti_add_card_inversions [LinearOrder α] [LinearOrder β]
    [Preorder γ] [DecidableLT γ] {f : α → β} {s : Finset α} (hf : Set.InjOn f s)
    {g : β → γ} (hg : StrictAnti g) :
    #(s.inversions (g ∘ f)) + #(s.inversions f) = (#s).choose 2 := by
  rw [inversions_comp_strictAnti hf hg, card_sdiff_add_card_eq_card
    (inversions_subset_filter_lt s f), card_product_filter_lt]

/-- **Reversing the order of the values of a map injective on `s` complements its inversions**: on
a finite set `s` of a linear order, a map injective on `s` with `m` inversions has
`(#s).choose 2 - m` inversions when its values are compared in the reversed order. For a word of
length `n` with distinct letters this is the inversion count of its **complement**. -/
theorem card_inversions_toDual_comp [LinearOrder α] [LinearOrder β] {f : α → β} {s : Finset α}
    (hf : Set.InjOn f s) :
    #(s.inversions (OrderDual.toDual ∘ f)) = (#s).choose 2 - #(s.inversions f) :=
  Nat.eq_sub_of_add_eq <|
    card_inversions_comp_strictAnti_add_card_inversions hf (g := OrderDual.toDual)
      strictMono_id.dual_right

/-- Swapping the values at adjacent elements `i ⋖ j` of `s` with `f i < f j` adds the inversion
`(i, j)` and relabels all other inversions by the same swap. -/
theorem inversions_comp_swap [LinearOrder α] [Preorder β] [DecidableLT β]
    {f : α → β} {s : Finset α} {i j : α} (hij : i ⋖ j)
    (hi : i ∈ s) (hj : j ∈ s) (h : f i < f j) :
    s.inversions (f ∘ Equiv.swap i j) = insert (i, j) ((s.inversions f).map
      (Equiv.prodCongr (Equiv.swap i j) (Equiv.swap i j)).toEmbedding) := by
  have hτ {a : α} : Equiv.swap i j a ∈ s ↔ a ∈ s := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  ext ⟨a, b⟩
  simp only [mem_insert, mem_map_equiv, mem_inversions, Equiv.prodCongr_symm,
    Equiv.symm_swap, Equiv.prodCongr_apply, Prod.map_apply, comp_apply, hτ]
  by_cases hp : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := hp
    simp [hi, hj, hij.lt, h]
  · constructor
    · rintro ⟨ha, hb, hab, hf⟩
      exact Or.inr ⟨ha, hb, Equiv.swap_apply_lt_swap_apply hij hab hp, hf⟩
    · rintro (he | ⟨ha, hb, hab, hf⟩)
      · exact (hp (Prod.mk.inj he)).elim
      · have hne : ¬(Equiv.swap i j a = i ∧ Equiv.swap i j b = j) := by
          rintro ⟨he₁, he₂⟩
          rw [he₁, he₂] at hf
          exact lt_asymm h hf
        exact ⟨ha, hb, by simpa using Equiv.swap_apply_lt_swap_apply hij hab hne, hf⟩

/-- **Exchanging the values at an adjacent inversion removes exactly that inversion.** If
`i ⋖ j` are elements of `s` with `f j < f i`, then `f ∘ swap i j`, which takes the value `f j` at
`i` and `f i` at `j`, has exactly one inversion fewer on `s` than `f`. -/
theorem card_inversions_comp_swap_add_one [LinearOrder α] [Preorder β] [DecidableLT β]
    {f : α → β} {s : Finset α} {i j : α} (hij : i ⋖ j)
    (hi : i ∈ s) (hj : j ∈ s) (h : f j < f i) :
    #(s.inversions (f ∘ Equiv.swap i j)) + 1 = #(s.inversions f) := by
  have hset := inversions_comp_swap (f := f ∘ Equiv.swap i j) hij hi hj (by simpa using h)
  have hcomp : (f ∘ Equiv.swap i j) ∘ Equiv.swap i j = f := funext fun x ↦ by simp
  rw [hcomp] at hset
  rw [hset, card_insert_of_notMem (mk_notMem_map_inversions_swap hij.lt), card_map]

/-- Exchanging adjacent unequal entries flips the inversion sign, even with repeated
values elsewhere in the word. -/
theorem neg_one_pow_card_inversions_comp_swap [LinearOrder α] [LinearOrder β]
    {R : Type*} [Monoid R] [HasDistribNeg R] {f : α → β} {s : Finset α} {i j : α}
    (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s) (h : f i ≠ f j) :
    (-1 : R) ^ #(s.inversions (f ∘ Equiv.swap i j)) = -((-1) ^ #(s.inversions f)) := by
  rcases h.lt_or_gt with hlt | hgt
  · have hcard := card_inversions_comp_swap_add_one (f := f ∘ Equiv.swap i j) hij hi hj
      (by simpa using hlt)
    simp only [comp_def, Equiv.swap_apply_self] at hcard
    simp only [comp_def, ← hcard, pow_succ, mul_neg_one]
  · rw [← card_inversions_comp_swap_add_one hij hi hj hgt, pow_succ, mul_neg_one, neg_neg]

/-- Swapping adjacent indices in a product over ordered pairs of `s` exchanges the factor `f i j`
for `f j i`. -/
@[to_additive /-- Swapping adjacent indices in a sum over ordered pairs of `s` exchanges the term
`f i j` for `f j i`. -/]
theorem prod_lt_comp_swap_mul [LinearOrder α] {M : Type*} [CommMonoid M]
    (f : α → α → M) {s : Finset α} {i j : α} (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s) :
    (∏ a ∈ s, ∏ b ∈ s, if a < b then f (Equiv.swap i j a) (Equiv.swap i j b) else 1) * f i j =
      (∏ a ∈ s, ∏ b ∈ s, if a < b then f a b else 1) * f j i := by
  set τ := Equiv.swap i j
  have hτ {x : α} : τ x ∈ s ↔ x ∈ s := by
    simp only [τ, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hreindex :
      (∏ a ∈ s, ∏ b ∈ s, if a < b then f (τ a) (τ b) else 1) =
        ∏ p ∈ (s ×ˢ s).filter fun p ↦ τ p.1 < τ p.2, f p.1 p.2 := by
    rw [← prod_product', ← prod_filter]
    refine prod_equiv (τ.prodCongr τ) (fun p ↦ ?_) fun _ _ ↦ by simp [τ]
    simp [hτ, τ]
  have hset : insert (i, j) ((s ×ˢ s).filter fun p ↦ τ p.1 < τ p.2) =
      insert (j, i) ((s ×ˢ s).filter fun p ↦ p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [mem_insert, mem_filter, mem_product, Prod.mk.injEq]
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hi, hj, hij.lt]
    · by_cases h2 : a = j ∧ b = i
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hi, hj, hij.lt, τ]
      · simp [h1, h2, Equiv.swap_apply_lt_swap_apply_iff hij h1 h2, τ]
  have hnotL : (i, j) ∉ (s ×ˢ s).filter fun p ↦ τ p.1 < τ p.2 := by
    simp [τ, hij.lt.not_gt]
  have hnotR : (j, i) ∉ (s ×ˢ s).filter fun p ↦ p.1 < p.2 := by
    simp [hij.lt.not_gt]
  rw [hreindex, ← prod_product', ← prod_filter, mul_comm _ (f i j),
    ← prod_insert (f := fun p : α × α ↦ f p.1 p.2) hnotL, hset, prod_insert hnotR, mul_comm]

/-- Swapping adjacent indices in a product over ordered pairs of `s` replaces only their mutual
factor. -/
@[to_additive /-- Swapping adjacent indices in a sum over ordered pairs of `s` replaces only their
mutual term. -/]
theorem prod_lt_comp_swap [LinearOrder α] {M : Type*} [CommGroup M]
    (f : α → α → M) {s : Finset α} {i j : α} (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s) :
    (∏ a ∈ s, ∏ b ∈ s, if a < b then f (Equiv.swap i j a) (Equiv.swap i j b) else 1) =
      (∏ a ∈ s, ∏ b ∈ s, if a < b then f a b else 1) * f j i / f i j :=
  eq_div_of_mul_eq' (prod_lt_comp_swap_mul f hij hi hj)

end Preorder

section LinearOrder

variable [LinearOrder α] [LinearOrder β]

/-- For `a ∉ s`, the inversions of `f` on `insert a s` and the elements of `s` below `a` together
count the inversions on `s`, the elements of `s` whose value lies below `f a`, and the elements of
`s` below `a` whose value equals `f a`, up to an even number. Elements are counted in `s`, so equal
values of `f` count with multiplicity. -/
theorem card_inversions_insert_add_card_filter_lt (f : α → β) {s : Finset α} {a : α}
    (ha : a ∉ s) :
    #((insert a s).inversions f) + #{b ∈ s | b < a} =
      #(s.inversions f) + #{b ∈ s | f b < f a} + #{b ∈ s | b < a ∧ f b = f a} +
        2 * #{b ∈ s | b < a ∧ f a < f b} := by
  have hne {b : α} (hb : b ∈ s) : b ≠ a := fun h ↦ ha (h ▸ hb)
  have h₁ : #{b ∈ s | b < a} = #{b ∈ s | b < a ∧ f b < f a} +
      #{b ∈ s | b < a ∧ f b = f a} + #{b ∈ s | b < a ∧ f a < f b} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rcases lt_trichotomy (f b) (f a) with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h₂ : #{b ∈ s | f b < f a} = #{b ∈ s | b < a ∧ f b < f a} +
      #{b ∈ s | a < b ∧ f b < f a} := by
    simp only [card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun b hb ↦ ?_
    rcases (hne hb).lt_or_gt with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  rw [card_inversions_insert f ha]
  omega

/-- **Reordering signs along an edge.** For `a ∉ s` such that no element of `s` below `a` has the
value `f a`, the inversion sign of `f` on `insert a s`, times the sign of the number of elements of
`s` below `a`, is the inversion sign of `f` on `s` times the sign of the number of elements of `s`
whose value lies below `f a`, counted with multiplicity. If `f` is injective on `s`, the last number
is the number of elements of the image `f(s)` below `f a`. -/
theorem neg_one_pow_card_inversions_insert {R : Type*} [Monoid R] [HasDistribNeg R]
    {f : α → β} {s : Finset α} {a : α} (hf : ∀ b ∈ s, b < a → f b ≠ f a) (ha : a ∉ s) :
    (-1 : R) ^ #((insert a s).inversions f) * (-1) ^ #{b ∈ s | b < a} =
      (-1) ^ #(s.inversions f) * (-1) ^ #{b ∈ s | f b < f a} := by
  have heq : #{b ∈ s | b < a ∧ f b = f a} = 0 :=
    card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun b hb h ↦ hf b hb h.1 h.2
  rw [← pow_add, ← pow_add, card_inversions_insert_add_card_filter_lt f ha, heq, add_zero,
    pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

/-- The parities of the inversion counts of `f` on `s`, of `g` on `f(s)` and of `g ∘ f` on `s` add
up to zero, for `f` injective on `s` and `g` injective on `f(s)`. -/
theorem even_card_inversions_comp [LinearOrder γ] {f : α → β} {g : β → γ} {s : Finset α}
    (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    Even (#(s.inversions (g ∘ f)) + #(s.inversions f) + #((s.image f).inversions g)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : (s : Set α) ⊆ (insert a s : Finset α) := coe_subset.mpr (subset_insert a s)
    have hfa : f a ∉ s.image f := by
      simp only [mem_image, not_exists, not_and]
      exact fun b hb h ↦ ha <| hf (mem_insert_of_mem hb) (mem_insert_self a s) h ▸ hb
    have hgf : Set.InjOn (g ∘ f) (insert a s : Finset α) :=
      hg.comp hf fun b hb ↦ mem_image_of_mem f hb
    have h₁ := card_inversions_insert_add_card_filter_lt (g ∘ f) ha
    have h₂ := card_inversions_insert_add_card_filter_lt f ha
    have h₃ := card_inversions_insert_add_card_filter_lt g hfa
    have heq₁ : #{b ∈ s | b < a ∧ g (f b) = g (f a)} = 0 :=
      card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun b hb ⟨hlt, heq⟩ ↦
        hlt.ne <| hgf (mem_insert_of_mem hb) (mem_insert_self a s) heq
    have heq₂ : #{b ∈ s | b < a ∧ f b = f a} = 0 :=
      card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun b hb ⟨hlt, heq⟩ ↦
        hlt.ne <| hf (mem_insert_of_mem hb) (mem_insert_self a s) heq
    have heq₃ : #{c ∈ s.image f | c < f a ∧ g c = g (f a)} = 0 :=
      card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun c hc ⟨hlt, heq⟩ ↦
        hlt.ne <| hg (image_subset_image (subset_insert a s) hc)
          (mem_image_of_mem f (mem_insert_self a s)) heq
    rw [image_insert]
    rw [filter_image, filter_image, card_image_of_injOn (hf.mono fun b hb ↦ by grind),
      card_image_of_injOn (hf.mono fun b hb ↦ by grind)] at h₃
    simp only [comp_apply, heq₁, heq₂, heq₃, add_zero] at h₁ h₂ h₃ ⊢
    have ih := ih (hf.mono hs) (hg.mono (coe_subset.mpr (image_subset_image (subset_insert a s))))
    rw [Nat.even_iff] at ih ⊢
    omega

/-- **Inversion signs are multiplicative.** For `f` injective on `s` and `g` injective on `f(s)`,
the inversion sign of `g ∘ f` on `s` is the product of the inversion signs of `f` on `s` and of `g`
on `f(s)`. -/
theorem neg_one_pow_card_inversions_comp [LinearOrder γ] {R : Type*} [Monoid R] [HasDistribNeg R]
    {f : α → β} {g : β → γ} {s : Finset α} (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    (-1 : R) ^ #(s.inversions (g ∘ f)) =
      (-1) ^ #(s.inversions f) * (-1) ^ #((s.image f).inversions g) := by
  have h := even_card_inversions_comp hf hg
  rw [add_assoc, Nat.even_add] at h
  rw [← pow_add]
  exact neg_one_pow_congr h

end LinearOrder

section Tuple

variable {n : ℕ}

/-- The inversions in a concatenation consist of the inversions within each word and
one cross inversion for each pair of a first-word letter and a smaller second-word letter. -/
theorem card_univ_inversions_append [LT β] [DecidableLT β] {m : ℕ}
    (u : Fin m → β) (v : Fin n → β) :
    #(univ.inversions (Fin.append u v)) = #(univ.inversions u) +
      (∑ i, #{j | v j < u i}) + #(univ.inversions v) := by
  have split {r : ℕ} (w : Fin r → β) :
      #(univ.inversions w) = ∑ i, ∑ j, if i < j ∧ w j < w i then 1 else 0 := by
    simpa only [card_eq_sum_ones] using sum_univ_inversions w fun _ _ ↦ (1 : ℕ)
  have h (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
    simp [Fin.lt_def]
    omega
  simp [split, Fin.sum_univ_add, h, fun i j ↦ (h i j).not_gt, sum_add_distrib,
    -sum_boole, card_filter, add_assoc, (Fin.strictMono_castAdd n).lt_iff_lt]

/-- Appending a common tail preserves the difference of inversion counts of words
with the same multiset of letters. -/
theorem card_univ_inversions_append_add_eq_of_map_eq [LT β] [DecidableLT β]
    {m : ℕ} {u v : Fin m → β} (a : Fin n → β) (h : univ.val.map u = univ.val.map v) :
    #(univ.inversions (Fin.append u a)) + #(univ.inversions v) =
      #(univ.inversions (Fin.append v a)) + #(univ.inversions u) := by
  have cross : (∑ i, #{j | a j < u i}) = ∑ i, #{j | a j < v i} := by
    simpa only [Multiset.map_map, sum_map_val, Function.comp_apply] using
      congrArg (fun s : Multiset β ↦ (s.map fun x ↦ #{j | a j < x}).sum) h
  rw [card_univ_inversions_append, card_univ_inversions_append, cross]
  ac_rfl

/-- Deleting the entry at `k` of a tuple `b` splits a product over the inversions of `b` into the
product over the inversions of the remaining entries and the factors at the inversions `(k, j)`
and `(i, k)`. -/
@[to_additive /-- Deleting the entry at `k` of a tuple `b` splits a sum over the inversions of `b`
into the sum over the inversions of the remaining entries and the terms at the inversions `(k, j)`
and `(i, k)`. -/]
theorem prod_univ_inversions_eq_comp_succAbove [LT β] [DecidableLT β] {M : Type*} [CommMonoid M]
    (b : Fin (n + 1) → β) (k : Fin (n + 1)) (w : Fin (n + 1) → Fin (n + 1) → M) :
    ∏ p ∈ univ.inversions b, w p.1 p.2 =
      (∏ p ∈ univ.inversions (b ∘ k.succAbove), w (k.succAbove p.1) (k.succAbove p.2)) *
        (∏ j with k < j ∧ b j < b k, w k j) * ∏ i with i < k ∧ b k < b i, w i k := by
  rw [prod_univ_inversions, prod_univ_inversions (w := fun i j ↦ w (k.succAbove i) (k.succAbove j))]
  simp only [prod_filter, Fin.prod_univ_succAbove _ k, lt_self_iff_false, false_and, ite_false,
    one_mul, prod_mul_distrib, comp_apply, Fin.succAbove_lt_succAbove_iff]
  ac_rfl

/-- Deleting the entry at `k` of a tuple `b` removes the inversions `(k, j)` and `(i, k)`. -/
theorem card_univ_inversions_eq_comp_succAbove [LT β] [DecidableLT β]
    (b : Fin (n + 1) → β) (k : Fin (n + 1)) :
    #(univ.inversions b) = #(univ.inversions (b ∘ k.succAbove)) + #{j | k < j ∧ b j < b k} +
      #{i | i < k ∧ b k < b i} := by
  simpa only [card_eq_sum_ones] using sum_univ_inversions_eq_comp_succAbove b k fun _ _ ↦ 1

/-- **Deleting an entry changes the inversion sign by a position count.** The inversion sign of a
tuple `b`, times the sign recording the number of earlier entries equal to `b k`, is the sign
recording the sum of the position `k` and the number of entries smaller than `b k`, times the
inversion sign of the tuple with its entry at `k` deleted. -/
theorem neg_one_pow_card_univ_inversions_comp_succAbove [LinearOrder β]
    {R : Type*} [Monoid R] [HasDistribNeg R] (b : Fin (n + 1) → β) (k : Fin (n + 1)) :
    (-1 : R) ^ #(univ.inversions b) * (-1) ^ #{i | i < k ∧ b i = b k} =
      (-1) ^ (#{i | b i < b k} + (k : ℕ)) * (-1) ^ #(univ.inversions (b ∘ k.succAbove)) := by
  have hins := card_inversions_insert_add_card_filter_lt b (notMem_erase k univ)
  rw [insert_erase (mem_univ k)] at hins
  have hcard : #((univ.erase k).inversions b) = #(univ.inversions (b ∘ k.succAbove)) := by
    have h₁ := card_inversions_insert b (notMem_erase k univ)
    rw [insert_erase (mem_univ k)] at h₁
    have h₂ := card_univ_inversions_eq_comp_succAbove b k
    have hf₁ : {i ∈ univ.erase k | i < k ∧ b k < b i} =
        {i ∈ (univ : Finset (Fin (n + 1))) | i < k ∧ b k < b i} := by
      ext i; grind
    have hf₂ : {j ∈ univ.erase k | k < j ∧ b j < b k} =
        {j ∈ (univ : Finset (Fin (n + 1))) | k < j ∧ b j < b k} := by
      ext j; grind
    rw [hf₁, hf₂] at h₁
    omega
  have hk : #{i ∈ univ.erase k | i < k} = (k : ℕ) := by
    have : {i ∈ univ.erase k | i < k} = Iio k := by
      ext i; grind
    rw [this, Fin.card_Iio]
  have hlt : {i ∈ univ.erase k | b i < b k} =
      {i ∈ (univ : Finset (Fin (n + 1))) | b i < b k} := by
    ext i; grind
  have heq : {i ∈ univ.erase k | i < k ∧ b i = b k} =
      {i ∈ (univ : Finset (Fin (n + 1))) | i < k ∧ b i = b k} := by
    ext i; grind
  rw [hcard, hk, hlt, heq] at hins
  rw [← pow_add, ← pow_add]
  exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)

/-- Every increasing pair of positions is an inversion of the reversal of `Fin n`. -/
theorem inversions_univ_rev (n : ℕ) :
    univ.inversions (Fin.rev : Fin n → Fin n) = univ.filter fun p ↦ p.1 < p.2 := by
  rw [inversions_univ]
  exact filter_congr fun p _ ↦ by simp

/-- Every pair of positions is an inversion of the reversal of `Fin n`, so it has
`n.choose 2` inversions. -/
theorem card_univ_inversions_rev (n : ℕ) : #(univ.inversions (Fin.rev : Fin n → Fin n)) =
    n.choose 2 := by
  rw [inversions_univ_rev, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- **The inversions of an indicator.** For `c > 0`, the inversions of `Pi.single l c` are the
pairs `(l, b)` with `l < b`, so there are `n - 1 - l` of them. -/
theorem card_univ_inversions_single {M : Type*} [Zero M] [Preorder M] [DecidableLT M]
    {c : M} (hc : 0 < c) (l : Fin n) :
    #(univ.inversions (Pi.single l c : Fin n → M)) = n - 1 - l := by
  have hset : univ.inversions (Pi.single l c : Fin n → M) =
      (Ioi l).map ⟨(l, ·), Prod.mk_right_injective l⟩ := by
    ext ⟨a, b⟩
    simp only [mem_inversions, mem_univ, true_and, mem_map, mem_Ioi,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hf⟩
      rcases eq_or_ne a l with rfl | hal
      · exact ⟨b, hab, rfl, rfl⟩
      · rcases eq_or_ne b l with rfl | hbl
        · simp [hal, hc.not_gt] at hf
        · simp [hal, hbl] at hf
    · rintro ⟨b, hlb, rfl, rfl⟩
      simp [hlb, hlb.ne', hc]
  rw [hset, card_map, Fin.card_Ioi]

/-- **Reading a word backwards, with the order of the letters reversed, preserves the number of
inversions.** The order of the letters is reversed by a strictly decreasing map `g`, for instance
`OrderDual.toDual`, and the letters of the word may repeat. -/
theorem card_univ_inversions_comp_comp_rev [LinearOrder β] [Preorder γ] [DecidableLT γ]
    {g : β → γ} (hg : StrictAnti g) (w : Fin n → β) :
    #(univ.inversions (g ∘ w ∘ Fin.rev)) = #(univ.inversions w) :=
  card_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) fun p ↦ by
    simp [hg.lt_iff_gt]

/-- The numbers of inversions of a word of length `n` with distinct letters and of its reversal
`w ∘ Fin.rev` add up to `n.choose 2`. -/
theorem card_univ_inversions_comp_rev_add_card_univ_inversions [LinearOrder β]
    {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) + #(univ.inversions w) = n.choose 2 := by
  have hg : StrictAnti (OrderDual.toDual : β → βᵒᵈ) := strictMono_id.dual_right
  have h := card_inversions_comp_strictAnti_add_card_inversions
    (s := univ) (hw.comp Fin.rev_injective).injOn hg
  rwa [card_univ_inversions_comp_comp_rev hg, card_fin, add_comm] at h

/-- The **reversal** of a word `w` of length `n` with distinct letters has `n.choose 2 - inv(w)`
inversions, where `inv(w)` is the number of inversions of `w`. -/
theorem card_univ_inversions_comp_rev [LinearOrder β] {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) = n.choose 2 - #(univ.inversions w) :=
  Nat.eq_sub_of_add_eq (card_univ_inversions_comp_rev_add_card_univ_inversions hw)

/-- **Reversing a tuple multiplies its inversion sign by the sign of the reversal.** For an
injective tuple `k` of length `n`, the inversion sign of `k ∘ Fin.rev` is that of `k` times
`(-1) ^ n.choose 2`. -/
theorem neg_one_pow_card_univ_inversions_comp_rev [LinearOrder β]
    {R : Type*} [Monoid R] [HasDistribNeg R] {k : Fin n → β} (hk : Injective k) :
    (-1 : R) ^ n.choose 2 * (-1) ^ #(univ.inversions (k ∘ Fin.rev)) =
      (-1) ^ #(univ.inversions k) := by
  rw [← card_univ_inversions_comp_rev_add_card_univ_inversions hk, ← pow_add, add_right_comm,
    pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

end Tuple

end Finset

/-- A non-monotone map from a finite partial order to a linear order has an adjacent inversion
`i ⋖ j` with `f j < f i`. -/
theorem exists_covBy_inversion_of_not_monotone {α β : Type*} [PartialOrder α] [Finite α]
    [LinearOrder β] {f : α → β} (h : ¬ Monotone f) : ∃ i j : α, i ⋖ j ∧ f j < f i := by
  classical
  have := Fintype.ofFinite α
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  by_contra hall
  push Not at hall
  exact h ((monotone_iff_forall_covBy f).mpr hall)

namespace Equiv.Perm

open _root_.Finset

/-- A monotone permutation of a well-ordered type, for instance of a finite linear order, is the
identity. -/
theorem eq_one_of_monotone {α : Type*} [LinearOrder α] [WellFoundedLT α] {π : Equiv.Perm α}
    (h : Monotone π) : π = 1 :=
  Equiv.ext fun x ↦ by
    simpa using DFunLike.congr_fun (Subsingleton.elim
      ((h.strictMono_of_injective π.injective).orderIsoOfSurjective π π.surjective) (.refl α)) x

/-- Swapping adjacent values that occur in increasing order adds exactly the inversion
between their preimages. All other inversions, as pairs of source positions, are unchanged. -/
theorem inversions_swap_mul_of_lt {α : Type*} [LinearOrder α] [Fintype α]
    (σ : Perm α) {i j : α} (hij : i ⋖ j) (h : σ⁻¹ i < σ⁻¹ j) :
    univ.inversions (swap i j * σ) = insert (σ⁻¹ i, σ⁻¹ j) (univ.inversions σ) := by
  ext ⟨a, b⟩
  simp only [mem_inversions, mem_univ, true_and, mem_insert, Prod.mk.injEq,
    mul_apply, swap_apply_def]
  have hi : ∀ x, σ x = i ↔ x = σ⁻¹ i := fun x => σ.eq_symm_apply.symm
  have hj : ∀ x, σ x = j ↔ x = σ⁻¹ j := fun x => σ.eq_symm_apply.symm
  have hn (x : α) : ¬(i < x ∧ x < j) := fun hx => hij.2 hx.1 hx.2
  have hne := hij.lt
  split_ifs <;> grind

/-- Inverting a permutation exchanges the two images in each inversion. This reindexes
weighted inversion products without any symmetry assumption on the weights. -/
@[to_additive sum_inversions_inv /-- Inverting a permutation exchanges the two images in each
inversion. This reindexes weighted inversion sums without any symmetry assumption on the
weights. -/]
theorem prod_inversions_inv {α G : Type*} [LT α] [DecidableLT α] [Fintype α] [CommMonoid G]
    (σ : Perm α) (f : α → α → G) :
    ∏ p ∈ univ.inversions (σ⁻¹ : Perm α), f p.1 p.2 =
      ∏ p ∈ univ.inversions σ, f (σ p.2) (σ p.1) := by
  have h := inversions_map_symm σ univ
  rw [map_univ_equiv] at h
  rw [Equiv.Perm.inv_def, h, prod_map]
  simp only [Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodComm_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Prod.fst_swap, Prod.snd_swap]

end Equiv.Perm
