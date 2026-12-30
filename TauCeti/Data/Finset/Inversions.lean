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

For a map `f : α → β` between linear orders and a finite set `s ⊆ α`, the inversions of `f` on
`s` are the pairs `a < b` of elements of `s` whose order `f` reverses, `f b < f a`. When `f` is
injective, the parity of their number is the sign of the permutation of `s` obtained by comparing
the order of `s` with the order of its image `f(s)`. For a permutation `σ` of `Fin n`,
`TauCeti.sign_eq_neg_one_pow_card_inversion` identifies `(-1) ^ #(Finset.univ.inversions σ)` with
`Equiv.Perm.sign σ`.

These signs compare two orderings of the same finite set. In a signed cube totalization the edge
`S ⟶ S ∪ {a}` carries the sign `(-1) ^ #{b ∈ S | b < a}`, and reordering the indices of the cube
by `f` changes these signs by the inversion signs of `f` on the two vertices of the edge
(`Finset.neg_one_pow_card_inversions_insert`). Inversion signs are multiplicative under
composition (`Finset.neg_one_pow_card_inversions_comp`).

## Main definitions

* `Finset.inversions f s`: the pairs `(a, b)` of elements of `s` with `a < b` and `f b < f a`.

## Main results

* `Finset.inversions_univ`: on a whole finite type, the inversions are all pairs `a < b` with
  `f b < f a`.
* `Finset.prod_univ_inversions`: a product over the inversions of `f` on a whole finite type is the
  double product over all pairs `(i, j)` of the factors at the inversions, and `1` elsewhere.
* `Finset.card_inversions_comp_strictAnti_add_card_inversions`: for an injective `f` and a strictly
  decreasing `g`, the numbers of inversions of `g ∘ f` and of `f` on `s` add up to the number of
  pairs of elements of `s`.
* `Finset.inversions_comp_swap`: swapping adjacent entries that are in order adds their inversion
  and relabels the others.
* `Finset.mk_notMem_map_inversions_swap`: the exchanged increasing pair is absent from the
  relabelled inversions.
* `Finset.card_inversions_comp_swap_add_one`: exchanging the values at an inversion `(i, j)` with
  `i ⋖ j` removes exactly one inversion.
* `Finset.sum_lt_comp_swap`: exchanging adjacent indices in a weighted sum over ordered pairs
  replaces only their mutual contribution.
* `Finset.notMem_inversions_iff`: for an injective map, a pair `i < j` of elements of `s` is not an
  inversion exactly when `f i < f j`.
* `Finset.card_inversions_insert`: adjoining a new element `a` to `s` adds the inversions
  involving `a`.
* `Finset.card_inversions_insert_add_card_filter_lt`: for an injective map, the same comparison
  of `insert a s` with `s` as a count of elements, up to an even number.
* `Finset.neg_one_pow_card_inversions_insert`: the inversion sign of an injective map on
  `insert a s`, compared with that on `s`, is the sign relating the position of `a` in `s` to the
  position of `f a` in `f(s)`.
* `Finset.even_card_inversions_comp`: the inversion counts of `f` on `s`, of `g` on `f(s)` and of
  `g ∘ f` on `s` add up to an even number.
* `Finset.neg_one_pow_card_inversions_comp`: the inversion sign of `g ∘ f` on `s` is the product
  of the inversion signs of `f` on `s` and of `g` on `f(s)`.
* `Finset.card_inversions_map_symm`: the inverse of an equivalence `e` has as many inversions on
  `e(s)` as `e` has on `s`.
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
* `Finset.card_univ_inversions_toDual_comp`: comparing the values of an injective map on a finite
  linear order with `N` elements in the reversed order turns `m` inversions into `N.choose 2 - m`.
* `Finset.card_univ_inversions_comp_rev`: the reversal `w ∘ Fin.rev` of a word `w` of length `n`
  with distinct letters has `n.choose 2` minus the number of inversions of `w`.
* `Finset.neg_one_pow_card_univ_inversions_comp_rev`: reversing an injective tuple of length `n`
  multiplies its inversion sign by `(-1) ^ n.choose 2`.
* `Equiv.Perm.inversions_swap_mul_of_lt`: swapping adjacent target values in increasing
  source order inserts exactly the inversion between their preimages.
* `Equiv.Perm.sum_inversions_inv`: inversion reindexes a weighted inversion sum by exchanging
  the images in each source pair.
* `Equiv.Perm.eq_one_of_monotone`: a monotone permutation of a finite linear order is the identity.
* `exists_covBy_inversion_of_not_monotone`: a non-monotone map on a finite linear order has an
  adjacent inversion `i ⋖ j` with `f j < f i`.
-/

public section

open Function

namespace Finset

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The inversions of `f` on `s`: the pairs `(a, b)` of elements of `s` with `a < b` whose order
`f` reverses, `f b < f a`. -/
def inversions (f : α → β) (s : Finset α) : Finset (α × α) :=
  {p ∈ s ×ˢ s | p.1 < p.2 ∧ f p.2 < f p.1}

@[simp]
theorem mem_inversions {f : α → β} {s : Finset α} {p : α × α} :
    p ∈ s.inversions f ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ f p.2 < f p.1 := by
  simp [inversions, and_assoc]

/-- For an injective map, a pair `i < j` of elements of `s` fails to be an inversion of `f` on `s`
exactly when `f` keeps it in order. -/
theorem notMem_inversions_iff {f : α → β} (hf : Injective f) {s : Finset α} {i j : α}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) : (i, j) ∉ s.inversions f ↔ f i < f j := by
  have hne : f i ≠ f j := fun h ↦ ne_of_lt hij (hf h)
  constructor
  · intro h
    exact lt_of_le_of_ne (not_lt.mp fun hlt ↦
      h (mem_inversions.mpr ⟨hi, hj, hij, hlt⟩)) hne
  · intro h h'
    obtain ⟨_, _, _, hlt⟩ := mem_inversions.mp h'
    exact (not_lt_of_ge h.le) hlt

/-- Every inversion of `f` on `s` is an increasing pair of elements of `s`. -/
theorem inversions_subset_filter_lt (s : Finset α) (f : α → β) :
    s.inversions f ⊆ (s ×ˢ s).filter (fun p => p.1 < p.2) := by
  intro p hp
  obtain ⟨hi, hj, hij, _⟩ := mem_inversions.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩

/-- Postcomposing an injective map with a strictly decreasing map turns its noninversions
into inversions. The complement is taken among the pairs `a < b` in the indexing set. -/
theorem inversions_comp_strictAnti {f : α → β} (hf : Injective f) {g : β → γ}
    (hg : StrictAnti g) (s : Finset α) :
    s.inversions (g ∘ f) = ((s ×ˢ s).filter fun p => p.1 < p.2) \ s.inversions f := by
  ext ⟨i, j⟩
  simp only [mem_inversions, Function.comp_apply, hg.lt_iff_gt, mem_sdiff, mem_filter,
    mem_product]
  constructor
  · rintro ⟨hi, hj, hij, h⟩
    exact ⟨⟨⟨hi, hj⟩, hij⟩, fun h' => h.not_gt h'.2.2.2⟩
  · rintro ⟨⟨⟨hi, hj⟩, hij⟩, h⟩
    exact ⟨hi, hj, hij, lt_of_le_of_ne (le_of_not_gt fun h' => h ⟨hi, hj, hij, h'⟩)
      (hf.ne hij.ne)⟩

/-- Postcomposing an injective map `f` with a strictly decreasing map `g` exchanges inversions and
noninversions, so the numbers of inversions of `g ∘ f` and of `f` on `s` add up to the number
`(#s).choose 2` of pairs `a < b` of elements of `s`. -/
theorem card_inversions_comp_strictAnti_add_card_inversions {f : α → β} (hf : Injective f)
    {g : β → γ} (hg : StrictAnti g) (s : Finset α) :
    #(s.inversions (g ∘ f)) + #(s.inversions f) = (#s).choose 2 := by
  rw [inversions_comp_strictAnti hf hg, card_sdiff_add_card_eq_card
    (inversions_subset_filter_lt s f), card_product_filter_lt]

@[simp]
theorem inversions_empty (f : α → β) : (∅ : Finset α).inversions f = ∅ := by
  ext
  simp

/-- A monotone map has no inversions. -/
theorem inversions_eq_empty_of_monotone {f : α → β} (hf : Monotone f) (s : Finset α) :
    s.inversions f = ∅ := by
  ext p
  simp only [mem_inversions, notMem_empty, iff_false, not_and]
  exact fun _ _ h ↦ (hf h.le).not_gt

/-- On the whole of a finite type, the inversions of `f` are all the pairs `a < b` with
`f b < f a`. -/
theorem inversions_univ [Fintype α] (f : α → β) :
    univ.inversions f = univ.filter fun p : α × α ↦ p.1 < p.2 ∧ f p.2 < f p.1 := by
  rw [inversions, univ_product_univ]

/-- A product over the inversions of `f` on a whole finite type is the double product over all
pairs `(i, j)` whose factor is `w i j` when `i < j` and `f j < f i`, and `1` otherwise. -/
@[to_additive /-- A sum over the inversions of `f` on a whole finite type is the double sum over
all pairs `(i, j)` whose term is `w i j` when `i < j` and `f j < f i`, and `0` otherwise. -/]
theorem prod_univ_inversions {M : Type*} [CommMonoid M] [Fintype α] (f : α → β)
    (w : α → α → M) :
    ∏ p ∈ univ.inversions f, w p.1 p.2 = ∏ i, ∏ j, if i < j ∧ f j < f i then w i j else 1 := by
  rw [inversions_univ, prod_filter, ← univ_product_univ, prod_product]

@[simp]
theorem inversions_id (s : Finset α) : s.inversions id = ∅ :=
  inversions_eq_empty_of_monotone monotone_id s

/-- The inversions of `f` on `s` only depend on the values of `f` on `s`. -/
theorem inversions_congr {f g : α → β} {s : Finset α} (h : ∀ a ∈ s, f a = g a) :
    s.inversions f = s.inversions g := by
  ext p
  simp only [mem_inversions]
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;> exact ⟨h₁, h₂, h₃, by simpa [h _ h₁, h _ h₂] using h₄⟩

/-- **Exchanging the values at an inversion lowers the inversion count.** If `(i, j)` is an
inversion of `f` on `s`, then `f ∘ swap i j`, which takes the value `f j` at `i` and `f i` at `j`,
has strictly fewer inversions on `s` than `f`. -/
theorem card_inversions_comp_swap_lt {f : α → β} {s : Finset α} {i j : α}
    (h : (i, j) ∈ s.inversions f) :
    #(s.inversions (f ∘ Equiv.swap i j)) < #(s.inversions f) := by
  set τ := Equiv.swap i j
  -- An inversion of `f ∘ τ` is sent to its image under `τ` when `τ` keeps the pair in order, and
  -- to itself otherwise; either way the result is an inversion of `f` other than `(i, j)`, and
  -- distinct inversions of `f ∘ τ` are sent to distinct ones.
  let m : α × α → α × α := fun p ↦ if τ p.1 < τ p.2 then (τ p.1, τ p.2) else p
  refine (card_le_card_of_injOn m (fun p hp ↦ ?_) fun p hp p' hp' he ↦ ?_).trans_lt
    (card_erase_lt_of_mem h)
  · grind [mem_inversions]
  · grind [mem_inversions]

/-- An increasing pair cannot be the image of an inversion under the swap of its entries. -/
theorem mk_notMem_map_inversions_swap {f : α → β} {s : Finset α} {i j : α} (hij : i < j) :
    (i, j) ∉ (s.inversions f).map
      (Equiv.prodCongr (Equiv.swap i j) (Equiv.swap i j)).toEmbedding := by
  simp only [mem_map_equiv, Equiv.prodCongr_symm, Equiv.symm_swap,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mem_inversions]
  exact fun ⟨_, _, hji, _⟩ ↦ lt_asymm hij hji

/-- Swapping adjacent entries that `f` keeps in order adds their inversion and relabels all
other inversions by the same swap. -/
theorem inversions_comp_swap {f : α → β} {s : Finset α} {i j : α} (hij : i ⋖ j)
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
theorem card_inversions_comp_swap_add_one {f : α → β} {s : Finset α} {i j : α} (hij : i ⋖ j)
    (hi : i ∈ s) (hj : j ∈ s) (h : f j < f i) :
    #(s.inversions (f ∘ Equiv.swap i j)) + 1 = #(s.inversions f) := by
  have hset := inversions_comp_swap (f := f ∘ Equiv.swap i j) hij hi hj (by simpa using h)
  simp only [comp_def, Equiv.swap_apply_self] at hset
  rw [hset, card_insert_of_notMem (mk_notMem_map_inversions_swap hij.lt), card_map]
  rfl

/-- Exchanging adjacent unequal entries flips the inversion sign, even with repeated
values elsewhere in the word. -/
theorem neg_one_pow_card_inversions_comp_swap {R : Type*} [Monoid R] [HasDistribNeg R]
    {f : α → β} {s : Finset α} {i j : α} (hij : i ⋖ j) (hi : i ∈ s) (hj : j ∈ s)
    (h : f i ≠ f j) :
    (-1 : R) ^ #(s.inversions (f ∘ Equiv.swap i j)) = -((-1) ^ #(s.inversions f)) := by
  rcases h.lt_or_gt with hlt | hgt
  · have hcard := card_inversions_comp_swap_add_one (f := f ∘ Equiv.swap i j) hij hi hj
      (by simpa using hlt)
    simp only [comp_def, Equiv.swap_apply_self] at hcard
    simp only [comp_def, ← hcard, pow_succ, mul_neg_one]
  · rw [← card_inversions_comp_swap_add_one hij hi hj hgt, pow_succ, mul_neg_one, neg_neg]

/-- Swapping adjacent indices in a sum over ordered pairs replaces only their mutual term. -/
theorem sum_lt_comp_swap [Fintype α] {M : Type*} [AddCommGroup M]
    (f : α → α → M) {i j : α} (hij : i ⋖ j) :
    (∑ a, ∑ b, if a < b then f (Equiv.swap i j a) (Equiv.swap i j b) else 0) =
      (∑ a, ∑ b, if a < b then f a b else 0) + f j i - f i j := by
  classical
  let τ := Equiv.swap i j
  have key (a b : α) :
      (if τ a < τ b then f a b else 0) = (if a < b then f a b else 0) +
        (if a = j ∧ b = i then f j i else 0) -
        (if a = i ∧ b = j then f i j else 0) := by
    have ha : ¬(i < a ∧ a < j) := fun h ↦ hij.2 h.1 h.2
    have hb : ¬(i < b ∧ b < j) := fun h ↦ hij.2 h.1 h.2
    have := hij.lt
    simp only [τ, Equiv.swap_apply_def]
    split_ifs <;> grind
  have hreindex :
      (∑ a, ∑ b, if a < b then f (τ a) (τ b) else 0) =
        ∑ a, ∑ b, if τ a < τ b then f a b else 0 := by
    apply Fintype.sum_equiv τ
    intro a
    apply Fintype.sum_equiv τ
    intro b
    simp [τ]
  rw [hreindex]
  simp_rw [key, sum_sub_distrib, sum_add_distrib]
  simp [ite_and]

/-- A monotone permutation of a finite linear order is the identity. -/
theorem _root_.Equiv.Perm.eq_one_of_monotone [Finite α] {π : Equiv.Perm α} (h : Monotone π) :
    π = 1 := by
  have := Fintype.ofFinite α
  exact DFunLike.ext _ _ fun i ↦ DFunLike.congr_fun
    (Subsingleton.elim (OrderIso.ofRelIsoLT ⟨π, (h.strictMono_of_injective π.injective).lt_iff_lt⟩)
      (OrderIso.refl α)) i

/-- A non-monotone map from a finite linear order to a linear order has an adjacent inversion
`i ⋖ j` with `f j < f i`. -/
theorem _root_.exists_covBy_inversion_of_not_monotone [Finite α] {f : α → β}
    (h : ¬ Monotone f) : ∃ i j : α, i ⋖ j ∧ f j < f i := by
  have := Fintype.ofFinite α
  let : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
  by_contra hall
  push Not at hall
  exact h ((monotone_iff_forall_covBy f).mpr hall)

/-- Adjoining a new element `a` to `s` adds the inversions `(b, a)` with `b < a` and the
inversions `(a, b)` with `a < b`. -/
theorem card_inversions_insert (f : α → β) {s : Finset α} {a : α} (ha : a ∉ s) :
    #((insert a s).inversions f) = #(s.inversions f) + #{b ∈ s | b < a ∧ f a < f b} +
      #{b ∈ s | a < b ∧ f b < f a} := by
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
  rw [hdecomp, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ (Prod.mk_left_injective a),
    card_image_of_injective _ (Prod.mk_right_injective a)]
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

/-- For an injective map and `a ∉ s`, the inversions on `insert a s` and the elements of `s`
below `a` together count the inversions on `s` and the elements of `s` whose image lies below
`f a`, up to an even number. -/
theorem card_inversions_insert_add_card_filter_lt {f : α → β} (hf : Injective f)
    {s : Finset α} {a : α} (ha : a ∉ s) :
    #((insert a s).inversions f) + #{b ∈ s | b < a} =
      #(s.inversions f) + #{b ∈ s | f b < f a} + 2 * #{b ∈ s | b < a ∧ f a < f b} := by
  have hne {b : α} (hb : b ∈ s) : b ≠ a := fun h ↦ ha (h ▸ hb)
  -- Split the elements below `a`, and those whose image lies below `f a`, according to the
  -- other order.
  have h₁ := card_filter_add_card_filter_not (s := {b ∈ s | b < a}) (fun b ↦ f b < f a)
  have h₂ := card_filter_add_card_filter_not (s := {b ∈ s | f b < f a}) (fun b ↦ b < a)
  simp only [filter_filter] at h₁ h₂
  rw [filter_congr fun b hb ↦ show b < a ∧ ¬f b < f a ↔ b < a ∧ f a < f b by
    grind [hf.ne (hne hb)]] at h₁
  rw [filter_congr fun b hb ↦ show f b < f a ∧ ¬b < a ↔ a < b ∧ f b < f a by
    grind [hne hb]] at h₂
  rw [filter_congr fun b _ ↦ show f b < f a ∧ b < a ↔ b < a ∧ f b < f a from and_comm] at h₂
  rw [card_inversions_insert f ha]
  omega

/-- **Reordering signs along an edge.** For an injective map `f` and `a ∉ s`, the inversion sign
of `f` on `insert a s`, times the sign recording the position of `a` in `s`, is the inversion sign
of `f` on `s` times the sign recording the position of `f a` in `f(s)`. -/
theorem neg_one_pow_card_inversions_insert {R : Type*} [Monoid R] [HasDistribNeg R]
    {f : α → β} (hf : Injective f) {s : Finset α} {a : α} (ha : a ∉ s) :
    (-1 : R) ^ #((insert a s).inversions f) * (-1) ^ #{b ∈ s | b < a} =
      (-1) ^ #(s.inversions f) * (-1) ^ #{b ∈ s | f b < f a} := by
  rw [← pow_add, ← pow_add, card_inversions_insert_add_card_filter_lt hf ha, pow_add _ _ (2 * _),
    pow_mul, neg_one_sq, one_pow, mul_one]

/-- The parities of the inversion counts of `f` on `s`, of `g` on `f(s)` and of `g ∘ f` on `s` add
up to zero. -/
theorem even_card_inversions_comp {f : α ↪ β} {g : β → γ} (hg : Injective g)
    (s : Finset α) :
    Even (#(s.inversions (g ∘ f)) + #(s.inversions f) + #((s.map f).inversions g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ∉ s.map f := by simpa using ha
    have h₁ := card_inversions_insert_add_card_filter_lt (hg.comp f.injective) ha
    have h₂ := card_inversions_insert_add_card_filter_lt f.injective ha
    have h₃ := card_inversions_insert_add_card_filter_lt hg hfa
    rw [map_insert]
    rw [filter_map, card_map, filter_map, card_map] at h₃
    simp only [comp_apply] at h₁ h₃ ⊢
    rw [Nat.even_iff] at ih ⊢
    omega

/-- **Inversion signs are multiplicative.** For an embedding `f` and an injective map `g`, the
inversion sign of `g ∘ f` on `s` is the product of the inversion signs of `f` on `s` and of `g` on
`f(s)`. -/
theorem neg_one_pow_card_inversions_comp {R : Type*} [Monoid R] [HasDistribNeg R] (f : α ↪ β)
    {g : β → γ} (hg : Injective g) (s : Finset α) :
    (-1 : R) ^ #(s.inversions (g ∘ f)) =
      (-1) ^ #(s.inversions f) * (-1) ^ #((s.map f).inversions g) := by
  have h := even_card_inversions_comp (f := f) hg s
  rw [add_assoc, Nat.even_add] at h
  rw [← pow_add]
  exact neg_one_pow_congr h

/-- **The inverse of an equivalence reverses as many pairs.** The pairs of `e(s)` whose order
`e.symm` reverses are the images of the pairs of `s` whose order `e` reverses, with their entries
exchanged. -/
theorem card_inversions_map_symm (e : α ≃ β) (s : Finset α) :
    #((s.map e.toEmbedding).inversions e.symm) = #(s.inversions e) := by
  refine card_nbij' (fun p => (e.symm p.2, e.symm p.1)) (fun p => (e p.2, e p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_inversions, mem_map_equiv, Equiv.apply_symm_apply] at h ⊢
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_coe, mem_inversions, mem_map_equiv, Equiv.symm_apply_apply] at h ⊢
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  · rintro ⟨a, b⟩ -
    simp
  · rintro ⟨a, b⟩ -
    simp

section Tuple

variable {n : ℕ}

/-- The inversions in a concatenation consist of the inversions within each word and
one cross inversion for each pair of a first-word letter and a smaller second-word letter. -/
theorem card_univ_inversions_append {m : ℕ} (u : Fin m → β) (v : Fin n → β) :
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
theorem card_univ_inversions_append_add_eq_of_map_eq {m : ℕ} {u v : Fin m → β}
    (a : Fin n → β) (h : univ.val.map u = univ.val.map v) :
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
theorem prod_univ_inversions_eq_comp_succAbove {M : Type*} [CommMonoid M] (b : Fin (n + 1) → β)
    (k : Fin (n + 1)) (w : Fin (n + 1) → Fin (n + 1) → M) :
    ∏ p ∈ univ.inversions b, w p.1 p.2 =
      (∏ p ∈ univ.inversions (b ∘ k.succAbove), w (k.succAbove p.1) (k.succAbove p.2)) *
        (∏ j with k < j ∧ b j < b k, w k j) * ∏ i with i < k ∧ b k < b i, w i k := by
  rw [prod_univ_inversions, prod_univ_inversions (w := fun i j ↦ w (k.succAbove i) (k.succAbove j))]
  simp only [prod_filter, Fin.prod_univ_succAbove _ k, lt_self_iff_false, false_and, ite_false,
    one_mul, prod_mul_distrib, comp_apply, Fin.succAbove_lt_succAbove_iff]
  ac_rfl

/-- Deleting the entry at `k` of a tuple `b` removes the inversions `(k, j)` and `(i, k)`. -/
theorem card_univ_inversions_eq_comp_succAbove (b : Fin (n + 1) → β) (k : Fin (n + 1)) :
    #(univ.inversions b) = #(univ.inversions (b ∘ k.succAbove)) + #{j | k < j ∧ b j < b k} +
      #{i | i < k ∧ b k < b i} := by
  simpa only [card_eq_sum_ones] using sum_univ_inversions_eq_comp_succAbove b k fun _ _ ↦ 1

/-- **Deleting an entry changes the inversion sign by a position count.** The inversion sign of a
tuple `b`, times the sign recording the earlier entries equal to `b k`, is the sign recording the
position `k` and the number of entries smaller than `b k`, times the inversion sign of the tuple
with its entry at `k` deleted. -/
theorem neg_one_pow_card_univ_inversions_comp_succAbove {R : Type*} [Monoid R] [HasDistribNeg R]
    (b : Fin (n + 1) → β) (k : Fin (n + 1)) :
    (-1 : R) ^ #(univ.inversions b) * (-1) ^ #{i | i < k ∧ b i = b k} =
      (-1) ^ (#{i | b i < b k} + (k : ℕ)) * (-1) ^ #(univ.inversions (b ∘ k.succAbove)) := by
  have hk : (k : ℕ) = #{i | i < k ∧ b i < b k} + #{i | i < k ∧ b i = b k} +
      #{i | i < k ∧ b k < b i} := by
    have : #{i : Fin (n + 1) | i < (k : ℕ)} = k := by
      rw [Fin.card_filter_val_lt]
      omega
    rw [← this, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (b i) (b k) with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hL : #{i | b i < b k} = #{i | i < k ∧ b i < b k} + #{j | k < j ∧ b j < b k} := by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  have h := card_univ_inversions_eq_comp_succAbove b k
  rw [← pow_add, ← pow_add, show #{i | b i < b k} + (k : ℕ) + #(univ.inversions (b ∘ k.succAbove)) =
    #(univ.inversions b) + #{i | i < k ∧ b i = b k} + 2 * #{i | i < k ∧ b i < b k} by omega,
    pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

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
theorem card_univ_inversions_single {M : Type*} [Zero M] [LinearOrder M] {c : M} (hc : 0 < c)
    (l : Fin n) : #(univ.inversions (Pi.single l c : Fin n → M)) = n - 1 - l := by
  rw [inversions_univ, ← Fin.card_Ioi]
  -- A pair `a < b` counts exactly when `a = l`, and it is then determined by `b ∈ (l, n)`.
  have hcount (p : Fin n × Fin n) :
      (p.1 < p.2 ∧ (Pi.single l c : Fin n → M) p.2 < (Pi.single l c : Fin n → M) p.1) ↔
        p.1 = l ∧ l < p.2 := by
    by_cases h₁ : p.1 = l
    · subst h₁
      by_cases h₂ : p.2 = p.1 <;> simp [h₂, hc, lt_iff_le_and_ne]
    · by_cases h₂ : p.2 = l <;> simp [h₁, h₂, hc.not_gt]
  rw [filter_congr fun p _ ↦ hcount p]
  refine card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_) fun b hb ↦ ?_
  · rw [mem_filter] at hp
    exact mem_Ioi.mpr hp.2.2
  · rw [mem_filter] at hp hq
    exact Prod.ext (hp.2.1.trans hq.2.1.symm) hpq
  · exact ⟨(l, b), by simpa using mem_Ioi.mp hb, rfl⟩

/-- **Reading a word backwards, with the order of the letters reversed, preserves the number of
inversions.** The order of the letters is reversed by a strictly decreasing map `g`, for instance
`OrderDual.toDual`, and the letters of the word may repeat. -/
theorem card_univ_inversions_comp_comp_rev {g : β → γ} (hg : StrictAnti g) (w : Fin n → β) :
    #(univ.inversions (g ∘ w ∘ Fin.rev)) = #(univ.inversions w) :=
  card_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm)) fun p ↦ by
    simp [hg.lt_iff_gt]

/-- **Reversing the order of the values of an injective map complements its inversions**: on a
finite linear order with `N` elements, an injective map with `m` inversions has `N.choose 2 - m`
inversions when its values are compared in the reversed order. For a word of length `n` with
distinct letters this is the inversion count of its **complement**. -/
theorem card_univ_inversions_toDual_comp [Fintype α] {f : α → β} (hf : Injective f) :
    #(univ.inversions (OrderDual.toDual ∘ f)) =
      (Fintype.card α).choose 2 - #(univ.inversions f) :=
  Nat.eq_sub_of_add_eq <| card_inversions_comp_strictAnti_add_card_inversions hf
    (g := OrderDual.toDual) strictMono_id.dual_right univ

/-- The numbers of inversions of a word of length `n` with distinct letters and of its reversal
`w ∘ Fin.rev` add up to `n.choose 2`. -/
theorem card_univ_inversions_comp_rev_add_card_univ_inversions {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) + #(univ.inversions w) = n.choose 2 := by
  have hg : StrictAnti (OrderDual.toDual : β → βᵒᵈ) := strictMono_id.dual_right
  have h := card_inversions_comp_strictAnti_add_card_inversions (hw.comp Fin.rev_injective) hg univ
  rwa [card_univ_inversions_comp_comp_rev hg, card_fin, add_comm] at h

/-- The **reversal** of a word `w` of length `n` with distinct letters has `n.choose 2 - inv(w)`
inversions, where `inv(w)` is the number of inversions of `w`. -/
theorem card_univ_inversions_comp_rev {w : Fin n → β} (hw : Injective w) :
    #(univ.inversions (w ∘ Fin.rev)) = n.choose 2 - #(univ.inversions w) :=
  Nat.eq_sub_of_add_eq (card_univ_inversions_comp_rev_add_card_univ_inversions hw)

/-- **Reversing a tuple multiplies its inversion sign by the sign of the reversal.** For an
injective tuple `k` of length `n`, the inversion sign of `k ∘ Fin.rev` is that of `k` times
`(-1) ^ n.choose 2`. -/
theorem neg_one_pow_card_univ_inversions_comp_rev {R : Type*} [Monoid R] [HasDistribNeg R]
    {k : Fin n → β} (hk : Injective k) :
    (-1 : R) ^ n.choose 2 * (-1) ^ #(univ.inversions (k ∘ Fin.rev)) =
      (-1) ^ #(univ.inversions k) := by
  rw [← card_univ_inversions_comp_rev_add_card_univ_inversions hk, ← pow_add, add_right_comm,
    pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

end Tuple

end Finset

namespace Equiv.Perm

open _root_.Finset

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Swapping adjacent values that occur in increasing order adds exactly the inversion
between their preimages. All other inversions, as pairs of source positions, are unchanged. -/
theorem inversions_swap_mul_of_lt (σ : Perm α) {i j : α} (hij : i ⋖ j)
    (h : σ⁻¹ i < σ⁻¹ j) :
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
weighted inversion sums without any symmetry assumption on the weights. -/
theorem sum_inversions_inv {G : Type*} [AddCommMonoid G] (σ : Perm α) (f : α → α → G) :
    ∑ p ∈ univ.inversions (σ⁻¹ : Perm α), f p.1 p.2 =
      ∑ p ∈ univ.inversions σ, f (σ p.2) (σ p.1) := by
  classical
  symm
  apply sum_bij (fun p _ => (σ p.2, σ p.1))
  · intro p hp
    simpa only [mem_inversions, mem_univ, true_and, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] using
      And.symm (mem_inversions.mp hp).2.2
  · intro p _ q _ hpq
    have hp := Prod.mk.inj hpq
    exact Prod.ext (σ.injective hp.2) (σ.injective hp.1)
  · intro p hp
    refine ⟨(σ⁻¹ p.2, σ⁻¹ p.1), ?_, by simp⟩
    simpa only [mem_inversions, mem_univ, true_and, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] using
      And.symm (mem_inversions.mp hp).2.2
  · intro p _
    rfl

end Equiv.Perm
