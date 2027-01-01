/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Order.Chain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import TauCeti.Order.Preorder.Finite

/-!
# Krull dimension of products, intervals, unions of upper sets, monotone maps and chains

Facts about Krull dimension and heights in preorders and in linear orders. The height of a pair is
at most the sum of the heights of its components, so the Krull dimension of a product is at most the
sum of the Krull dimensions of the factors. In the other direction, for `a ≤ b ≤ c` a strict chain
in `[a, b]` and one in `[b, c]` concatenate to a strict chain in `[a, c]`, so the Krull dimension of
`[a, c]` is at least the sum of those of `[a, b]` and `[b, c]`. In an upper modular lattice this is
an equality (`Order.krullDim_Icc_eq_krullDim_Icc_add_krullDim_Icc`).

Similarly, a strict chain ending at the first element of a strict chain `p` followed by `p` is a
strict chain ending at the last element of `p`, so heights grow at least by the length along `p`.

Next, a strict chain in a union of two upper sets lies entirely in the set that contains its
first element, so the Krull dimension of the union is the larger of the two Krull dimensions. In a
prime spectrum the closed sets are upper sets for the inclusion order, so this computes the
dimension of a union of two closed subsets, for instance the support of `M ⧸ r s M` as the union
of the supports of `M ⧸ r M` and `M ⧸ s M`.

Then, if a strictly monotone map `f : α → β` takes no maximal value, then
`krullDim α + 1 ≤ krullDim β`: every strict chain of `α` maps to a strict chain of `β` that can be
extended above its last element. In topology this gives `dim Z + 1 ≤ dim Y` for a closed subset
`Z` of a space `Y` that contains no irreducible component of `Y`.

A monotone map `f : α → β` controls the Krull dimension of `α` by that of `β` and the steps at
which `f` stalls: along a strict chain of `α`, each step either raises the height of the image in
`β` or is a step at which `f` does not increase strictly. So if every strict chain of `α` has at
most `n` such steps, then `krullDim α ≤ krullDim β + n`. This bounds the height of a valuation
subring by the height of its restriction to a subfield and the transcendence degree. In an upper
modular lattice it gives the upper bound in the additivity of Krull dimension on intervals.

Next, a linear order has Krull dimension `n` exactly when it has `n + 1` elements: an infinite
linear order contains strict chains of every length, and a finite one is a single strict chain.
Such an order then has exactly one element of each coheight `i ≤ n`.
This computes the height of a valuation ring, whose prime ideals form a chain, as the number of
its nonzero prime ideals.

Finally, a preorder has Krull dimension at least `n` exactly when it has a strict chain with `n + 1`
elements. For a finite poset this says when the number of chains with `n + 1` elements is nonzero.
In a finite preorder all heights and coheights are finite, and the lemmas on `(height a).toNat` and
`(coheight a).toNat` treat them as natural numbers.

## Main results

* `Order.height_prod_le`: the height of a pair is at most the sum of the heights of its
  components.
* `Order.krullDim_prod_le`: `dim (α × β) ≤ dim α + dim β`.
* `Order.krullDim_Icc_add_krullDim_Icc_le`: `dim [a, b] + dim [b, c] ≤ dim [a, c]` for
  `a ≤ b ≤ c`.
* `Order.height_head_add_length_le_height_last`: the last element of a strict chain `p` has
  height at least the height of its first element plus the length of `p`.
* `Order.krullDim_union_of_isUpperSet`: the Krull dimension of a union of two upper sets is the
  larger of their Krull dimensions.
* `Order.krullDim_add_one_le_of_strictMono`: `dim α + 1 ≤ dim β` for a strictly monotone
  `f : α → β` taking no maximal value.
* `Order.length_le_height_apply_last_add_card`: along a monotone map `f`, the length of a strict
  chain `p` is at most the height of `f p.last` plus the number of steps at which `f` stalls.
* `Order.krullDim_le_krullDim_add_of_monotone`: `dim α ≤ dim β + n` for a monotone `f : α → β`
  stalling at most `n` times along every strict chain.
* `Order.krullDim_eq_natCast_iff_natCard_eq`: a linear order has Krull dimension `n` exactly when
  it has `n + 1` elements.
* `Order.existsUnique_coheight_eq_of_krullDim_eq`: a linear order of Krull dimension `d` has
  exactly one element of each coheight `i ≤ d`.
* `Order.le_krullDim_iff_exists_isChain`: a preorder has Krull dimension at least `n` exactly
  when it has a strict chain with `n + 1` elements.
* `TauCeti.chainCount_succ_ne_zero_iff`: a finite poset `P` has a chain with `k + 1` elements
  exactly when `k ≤ Order.krullDim P`.
* `Order.height_add_coheight_le_krullDim`: the height and the coheight of an element add up to at
  most the Krull dimension.
* `Order.krullDim_eq_of_strictMono`: strictly monotone maps in both directions give equal Krull
  dimensions.
* `Order.krullDim_fin_succ`: the chain `Fin (n + 1)` has Krull dimension `n`.
* `Order.height_lt_card`: in a finite preorder, each height is less than the number of elements.
* `Set.Finite.height_lt_top`: every point of a finite set has finite height in the set.
* `Order.natCast_succ_le_height_iff`: an element has height at least `k + 1` exactly when some
  smaller element has height at least `k`.
* `Order.natCast_toNat_height`, `Order.toNat_height_strictMono`, `StrictMono.toNat_height_le`: in a
  finite preorder the height is a strictly monotone map to `ℕ`, and it is the least one.
* `Order.sum_toNat_height_le_choose_two`: the heights of a finite preorder with `p` elements add up
  to at most `C(p, 2)`.
* `StrictMono.add_toNat_coheight_lt`: a strictly monotone map `g` to a chain of `n` elements
  satisfies `g a + coheight a < n`.

## Implementation notes

`Order.height_prod_le` is proved by induction on a natural number bounding the sum of the heights
of the components, through `Order.height_le_coe_iff`: an element below a pair is a pair with one
component strictly smaller and the other no larger, and heights are strictly monotone where they
are finite. The lower bound for intervals bounds the Krull dimensions of `[a, b]` and `[b, c]` by
the height and the coheight of `b` in `[a, c]`, whose sum is at most the Krull dimension of
`[a, c]` (`Order.height_add_coheight_le_krullDim`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, 2nd ed., Cambridge University Press (2012),
  Chapter 3, for chains and products of partially ordered sets.
* The statement of `TauCeti.chainCount_succ_ne_zero_iff` is adapted from
  `chainCount_hat_ne_zero_iff` in
  `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace Order

variable {α β : Type*} [Preorder α] [Preorder β]

/-- **The height of a pair is at most the sum of the heights of its components.** -/
theorem height_prod_le (x : α × β) : height x ≤ height x.1 + height x.2 := by
  -- Below a pair whose components have finite height, the sum of the heights drops.
  have hlt {x y : α × β} (hy : y < x) (hfin : height x.1 + height x.2 < ⊤) :
      height y.1 + height y.2 + 1 ≤ height x.1 + height x.2 := by
    have hfin₁ : height x.1 < ⊤ := le_self_add.trans_lt hfin
    have hfin₂ : height x.2 < ⊤ := le_add_self.trans_lt hfin
    rcases Prod.lt_iff.1 hy with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
    · rw [add_right_comm]
      exact add_le_add (Order.add_one_le_of_lt (height_strictMono hy₁
        ((height_mono hy₁.le).trans_lt hfin₁))) (height_mono hy₂)
    · rw [add_assoc]
      exact add_le_add (height_mono hy₁) (Order.add_one_le_of_lt (height_strictMono hy₂
        ((height_mono hy₂.le).trans_lt hfin₂)))
  -- Bound `height x` by every natural number bounding the right-hand side.
  suffices h : ∀ n : ℕ, ∀ x : α × β, height x.1 + height x.2 ≤ n → height x ≤ n by
    cases hx : height x.1 + height x.2 with
    | top => exact le_top
    | coe n => exact h n x hx.le
  intro n
  induction n with
  | zero =>
    intro x hx
    refine height_le_coe_iff.2 fun y hy ↦ absurd ((hlt hy (hx.trans_lt (by simp))).trans hx) ?_
    simp
  | succ n ih =>
    intro x hx
    refine height_le_coe_iff.2 fun y hy ↦ (ih y ?_).trans_lt (by exact_mod_cast n.lt_succ_self)
    have := (hlt hy (hx.trans_lt (by simp))).trans hx
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by exact_mod_cast this)

/-- **The Krull dimension of a product is at most the sum of the Krull dimensions of the
factors.** -/
theorem krullDim_prod_le : krullDim (α × β) ≤ krullDim α + krullDim β := by
  rw [krullDim_eq_iSup_height (α := α × β)]
  refine iSup_le fun x ↦ ?_
  calc (height x : WithBot ℕ∞) ≤ (height x.1 : WithBot ℕ∞) + height x.2 := by
        exact_mod_cast height_prod_le x
    _ ≤ krullDim α + krullDim β := add_le_add (height_le_krullDim _) (height_le_krullDim _)

/-- Two preorders with strictly monotone maps in both directions have the same Krull dimension. -/
theorem krullDim_eq_of_strictMono {f : α → β} {g : β → α} (hf : StrictMono f)
    (hg : StrictMono g) : krullDim α = krullDim β :=
  (krullDim_le_of_strictMono f hf).antisymm (krullDim_le_of_strictMono g hg)

/-- The height and the coheight of an element add up to at most the Krull dimension. -/
theorem height_add_coheight_le_krullDim (a : α) :
    ((height a + coheight a : ℕ∞) : WithBot ℕ∞) ≤ krullDim α := by
  have : Nonempty α := ⟨a⟩
  rw [krullDim_eq_iSup_height_add_coheight_of_nonempty, WithBot.coe_le_coe]
  exact le_iSup (fun x ↦ height x + coheight x) a

/-- **Krull dimension is superadditive on adjacent intervals**: for `a ≤ b ≤ c`, a strict chain in
`[a, b]` followed by one in `[b, c]` is a strict chain in `[a, c]`. -/
theorem krullDim_Icc_add_krullDim_Icc_le {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    krullDim (Set.Icc a b) + krullDim (Set.Icc b c) ≤ krullDim (Set.Icc a c) := by
  let b' : Set.Icc a c := ⟨b, hab, hbc⟩
  -- `[a, b]` embeds below `b` and `[b, c]` above `b`, inside `[a, c]`.
  have h₁ : krullDim (Set.Icc a b) ≤ height b' := by
    rw [height_eq_krullDim_Iic]
    exact krullDim_le_of_strictMono
      (fun x ↦ ⟨⟨x, x.property.1, x.property.2.trans hbc⟩, x.property.2⟩) fun _ _ h ↦ h
  have h₂ : krullDim (Set.Icc b c) ≤ coheight b' := by
    rw [coheight_eq_krullDim_Ici]
    exact krullDim_le_of_strictMono
      (fun x ↦ ⟨⟨x, hab.trans x.property.1, x.property.2⟩, x.property.1⟩) fun _ _ h ↦ h
  exact (add_le_add h₁ h₂).trans (height_add_coheight_le_krullDim b')

/-- **Heights add along a strict chain**: the last element of a strict chain `p` has height at
least the height of its first element plus the length of `p`, since a strict chain ending at
`p.head` followed by `p` is a strict chain ending at `p.last`. -/
theorem height_head_add_length_le_height_last (p : LTSeries α) :
    height p.head + p.length ≤ height p.last := by
  cases h : height p.head with
  | top => rw [top_add, ← h]; exact height_mono p.head_le_last
  | coe n =>
    obtain ⟨q, hq, hlen⟩ := exists_series_of_height_eq_coe p.head h
    simpa [hlen] using length_le_height_last (p := q.smash p hq)

/-- The Krull dimension of a union of two upper sets is the larger of their Krull dimensions. -/
theorem krullDim_union_of_isUpperSet {s t : Set α} (hs : IsUpperSet s) (ht : IsUpperSet t) :
    krullDim ↥(s ∪ t) = max (krullDim ↥s) (krullDim ↥t) := by
  refine le_antisymm ?_ (max_le
    (krullDim_le_of_strictMono (Set.inclusion Set.subset_union_left) fun _ _ h ↦ h)
    (krullDim_le_of_strictMono (Set.inclusion Set.subset_union_right) fun _ _ h ↦ h))
  refine iSup_le fun p ↦ ?_
  -- The whole chain lies in whichever of `s` and `t` contains its first element.
  have hmem {u : Set α} (hu : IsUpperSet u) (h : (p.head : α) ∈ u) (i : Fin (p.length + 1)) :
      (p i : α) ∈ u :=
    hu (p.monotone (Fin.zero_le i)) h
  rcases p.head.property with h | h
  · exact le_max_of_le_left (LTSeries.length_le_krullDim
      ⟨p.length, fun i ↦ ⟨p i, hmem hs h i⟩, fun i ↦ p.step i⟩)
  · exact le_max_of_le_right (LTSeries.length_le_krullDim
      ⟨p.length, fun i ↦ ⟨p i, hmem ht h i⟩, fun i ↦ p.step i⟩)

/-- **A strictly monotone map into non-maximal elements raises the Krull dimension by one.** If
`f : α → β` is strictly monotone and no `f a` is maximal, then `dim α + 1 ≤ dim β`: a strict chain
in `α` maps to one in `β` whose last element can still be strictly enlarged. -/
theorem krullDim_add_one_le_of_strictMono (f : α → β) (hf : StrictMono f)
    (hmax : ∀ a, ¬IsMax (f a)) : krullDim α + 1 ≤ krullDim β := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [krullDim_eq_bot]
  have : Nonempty β := ⟨f hα.some⟩
  rw [krullDim_eq_iSup_height_of_nonempty, krullDim_eq_iSup_height_of_nonempty, ← WithBot.coe_one,
    ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add]
  refine iSup_le fun a ↦ ?_
  obtain ⟨b, hb⟩ := not_isMax_iff.mp (hmax a)
  calc height a + 1 ≤ height (f a) + 1 := by
        gcongr
        exact height_le_height_apply_of_strictMono f hf a
    _ ≤ height b := height_add_one_le hb
    _ ≤ ⨆ b, height b := le_iSup height b

/-- **Heights along a monotone map.** Let `f : α → β` be monotone and `p` a strict chain in `α`.
The length of `p` is at most the height of `f p.last` plus the number of steps of `p` at which `f`
does not increase strictly. -/
theorem length_le_height_apply_last_add_card (f : α → β) (hf : Monotone f) (p : LTSeries α) :
    (p.length : ℕ∞) ≤ height (f p.last) +
      Nat.card {i : Fin p.length // ¬f (p i.castSucc) < f (p i.succ)} := by
  classical
  induction p using RelSeries.inductionOn' with
  | singleton x => simp
  | snoc p x hx ih =>
    -- The steps of `p.snoc x hx` are those of `p` followed by the step from `p.last` to `x`.
    have hcard : Nat.card {i : Fin (p.snoc x hx).length //
        ¬f (p.snoc x hx i.castSucc) < f (p.snoc x hx i.succ)} =
        Nat.card {i : Fin p.length // ¬f (p i.castSucc) < f (p i.succ)} +
          if f p.last < f x then 0 else 1 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine (Fin.sum_univ_castSucc (n := p.length) _).trans ?_
      -- The successor in `Fin (p.snoc x hx).length` of an index of `p`; the length
      -- `(p.snoc x hx).length` is `p.length + 1` by definition, as in `RelSeries.last_snoc'`.
      have h₁ (i : Fin p.length) :
          p.snoc x hx (Fin.succ (n := (p.snoc x hx).length) i.castSucc) = p i.succ :=
        (congrArg (p.snoc x hx) (Fin.succ_castSucc i)).trans (RelSeries.snoc_castSucc p x hx _)
      have h₂ : p.snoc x hx (Fin.succ (n := (p.snoc x hx).length) (Fin.last p.length)) = x :=
        (congrArg (p.snoc x hx) (Fin.succ_last p.length)).trans (RelSeries.last_snoc' p x hx)
      simp only [RelSeries.snoc_castSucc, h₁, h₂, RelSeries.last]
      split_ifs <;> simp_all
    rw [hcard, RelSeries.snoc_length, RelSeries.last_snoc]
    split_ifs with h
    · -- `f` increases strictly at the last step, which raises the height.
      calc ((p.length + 1 : ℕ) : ℕ∞) ≤ height (f p.last) + 1 + _ := by
            push_cast; rw [add_right_comm]; gcongr
        _ ≤ height (f x) + _ := by
            rw [Nat.add_zero]; gcongr; exact height_add_one_le h
    · -- `f` does not increase strictly at the last step, which is counted.
      calc ((p.length + 1 : ℕ) : ℕ∞) ≤ height (f p.last) + _ + 1 := by push_cast; gcongr
        _ ≤ height (f x) + _ := by
            rw [add_assoc]; push_cast; gcongr; exact hf hx.le

/-- **Krull dimension along a monotone map.** If `f : α → β` is monotone and along every strict
chain of `α` there are at most `n` steps at which `f` does not increase strictly, then
`dim α ≤ dim β + n`. -/
theorem krullDim_le_krullDim_add_of_monotone (f : α → β) (hf : Monotone f) {n : ℕ∞}
    (hn : ∀ p : LTSeries α, (Nat.card {i : Fin p.length // ¬f (p i.castSucc) < f (p i.succ)} : ℕ∞) ≤
      n) :
    krullDim α ≤ krullDim β + n := by
  refine iSup_le fun p ↦ ?_
  calc (p.length : WithBot ℕ∞) ≤ ((height (f p.last) + n : ℕ∞) : WithBot ℕ∞) := by
        exact_mod_cast (length_le_height_apply_last_add_card f hf p).trans (by gcongr; exact hn p)
    _ ≤ krullDim β + n := by
        rw [WithBot.coe_add]
        gcongr
        exact height_le_krullDim _

/-- **A finite nonempty linear order has Krull dimension one less than its number of elements.**
A linear order has Krull dimension `n` exactly when it has `n + 1` elements. -/
theorem krullDim_eq_natCast_iff_natCard_eq {α : Type*} [LinearOrder α] {n : ℕ} :
    krullDim α = n ↔ Nat.card α = n + 1 := by
  -- a finite linear order of cardinality `m + 1` is a strict chain of length `m`
  have key (m : ℕ) (hm : Nat.card α = m + 1) : krullDim α = m := by
    have : Finite α := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype α := Fintype.ofFinite α
    let e := Fintype.orderIsoFinOfCardEq α (by rw [← Nat.card_eq_fintype_card, hm])
    refine le_antisymm (iSup_le fun p ↦ ?_) ?_
    · have := p.length_lt_card
      exact_mod_cast (by rw [← Nat.card_eq_fintype_card] at this; omega : p.length ≤ m)
    · exact LTSeries.length_le_krullDim (LTSeries.mk m e e.strictMono)
  refine ⟨fun h ↦ ?_, key n⟩
  have : Finite α := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have : krullDim α = ⊤ := krullDim_eq_top_iff.mpr ⟨fun k ↦ by
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α (k + 1)
      exact ⟨LTSeries.mk k (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono, rfl⟩⟩
    rw [this] at h
    exact ENat.top_ne_natCast n (WithBot.coe_injective h)
  have : Nonempty α := by
    by_contra hα
    rw [not_nonempty_iff, ← krullDim_eq_bot_iff] at hα
    exact WithBot.bot_ne_coe (hα ▸ h)
  have hpos : Nat.card α ≠ 0 := Nat.card_ne_zero.mpr ⟨‹_›, ‹_›⟩
  have hk : ((Nat.card α - 1 : ℕ) : WithBot ℕ∞) = n := (key _ (by omega)).symm.trans h
  have : Nat.card α - 1 = n := by exact_mod_cast hk
  omega

/-- A chain with `n + 1` elements has Krull dimension `n`. -/
@[simp]
theorem krullDim_fin_succ (n : ℕ) : krullDim (Fin (n + 1)) = n :=
  krullDim_eq_natCast_iff_natCard_eq.mpr (by simp)

/-- A preorder has Krull dimension at least `n` exactly when it has a strict chain with `n + 1`
elements. -/
theorem le_krullDim_iff_exists_isChain {n : ℕ} :
    n ≤ krullDim α ↔ ∃ C : Finset α, IsChain (· < ·) (C : Set α) ∧ C.card = n + 1 := by
  classical
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := le_krullDim_iff.1 h
    refine ⟨Finset.univ.map ⟨l, l.strictMono.injective⟩, ?_, by simp⟩
    rw [Finset.coe_map, Finset.coe_univ]
    exact (isChain_of_trichotomous _).image_of_map_rel _ _ _ fun _ _ h => l.strictMono h
  · rintro ⟨C, hC, hcard⟩
    -- The order induced from `α` on the chain is linear.
    let := hC.linearOrder
    have hn : krullDim (C : Set α) = n := krullDim_eq_natCast_iff_natCard_eq.2 (by simp [hcard])
    exact hn ▸ krullDim_le_of_strictMono _ (Subtype.val_strictMono _)

/-- In a finite preorder, every height is less than the number of elements. -/
theorem height_lt_card [Fintype α] (x : α) : height x < Fintype.card α :=
  (height_le fun p _ ↦ ENat.natCast_le_natCast.mpr (Nat.le_sub_one_of_lt p.length_lt_card)).trans_lt
    (ENat.natCast_lt_natCast.mpr (Nat.sub_one_lt_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩)))

/-- An element has height at least `k + 1` exactly when some smaller element has height at least
`k`. -/
theorem natCast_succ_le_height_iff {x : α} {k : ℕ} :
    (k + 1 : ℕ) ≤ height x ↔ ∃ y < x, k ≤ height y := by
  rw [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le, height_le_coe_iff]
  simp

section ToNat

open Finset

/-- If the Krull dimension is at most `n`, then so is every height, as a natural number. -/
theorem toNat_height_le {n : ℕ} (h : krullDim α ≤ n) (a : α) : (height a).toNat ≤ n :=
  ENat.toNat_le_of_le_natCast <| by exact_mod_cast (height_le_krullDim a).trans h

/-- If the Krull dimension is at most `n`, then so is every coheight, as a natural number. -/
theorem toNat_coheight_le {n : ℕ} (h : krullDim α ≤ n) (a : α) : (coheight a).toNat ≤ n :=
  ENat.toNat_le_of_le_natCast <| by exact_mod_cast (coheight_le_krullDim a).trans h

/-- A strictly monotone map to `ℕ` is at least the height. -/
theorem _root_.StrictMono.toNat_height_le {g : α → ℕ} (hg : StrictMono g) (a : α) :
    (height a).toNat ≤ g a :=
  ENat.toNat_le_of_le_natCast <|
    (height_le_height_apply_of_strictMono g hg a).trans_eq (height_nat _)

/-- **The heights of a finite preorder with `p` elements add up to at most `C(p, 2)`.** -/
theorem sum_toNat_height_le_choose_two [Fintype α] :
    ∑ a : α, (height a).toNat ≤ (Fintype.card α).choose 2 := by
  classical
  -- the height of an element is at most the number of elements below it, and at most `C(p, 2)`
  -- pairs are comparable
  have hlt : StrictMono fun a : α => #{b : α | b < a} := fun _ _ hab => by
    simpa only [TauCeti.strictRank_def, id] using
      TauCeti.strictRank_lt_strictRank_of_lt (x := id) hab
  have hswap : ∑ a : α, #{b : α | b < a} = ∑ a : α, #{b : α | a < b} :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (· < ·)).symm
  refine (sum_le_sum fun a _ => hlt.toNat_height_le a).trans ?_
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos, mul_two]
  nth_rw 2 [hswap]
  rw [← sum_add_distrib, ← smul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun a _ => ?_
  -- the elements below `a` and those above `a` are disjoint sets that do not contain `a`
  rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h => h.asymm),
    ← card_erase_of_mem (mem_univ a)]
  exact card_le_card fun b hb => by
    rcases mem_union.mp hb with hb | hb
    · simpa using (mem_filter.mp hb).2.ne
    · simpa using (mem_filter.mp hb).2.ne'

/-- A strictly monotone map `g` to a chain of `n` elements satisfies `g a + coheight a < n`: there
is room above `g a` for the coheight of `a`. -/
theorem _root_.StrictMono.add_toNat_coheight_lt {n : ℕ} {g : α → Fin n} (hg : StrictMono g)
    (a : α) : (g a : ℕ) + (coheight a).toNat < n := by
  cases h : coheight a with
  | top => simp
  | coe k =>
    obtain ⟨q, rfl, rfl⟩ := exists_series_of_coheight_eq_coe a h
    have hg' : StrictMono fun b => (g b : ℕ) := fun _ _ h => Fin.lt_def.mp (hg h)
    have hq := LTSeries.head_add_length_le_nat (q.map _ hg')
    rw [LTSeries.head_map, LTSeries.last_map, LTSeries.map_length] at hq
    exact hq.trans_lt (g q.last).isLt

variable [Finite α]

/-- The heights of a finite order are natural numbers. -/
@[simp]
theorem natCast_toNat_height (a : α) : ((height a).toNat : ℕ∞) = height a := by
  have := Fintype.ofFinite α
  exact ENat.natCast_toNat (height_lt_card a).ne_top

/-- The coheights of a finite order are natural numbers. -/
@[simp]
theorem natCast_toNat_coheight (a : α) : ((coheight a).toNat : ℕ∞) = coheight a :=
  natCast_toNat_height (OrderDual.toDual a)

/-- The natural-number valued height of a finite order is strictly monotone. -/
theorem toNat_height_strictMono : StrictMono fun a : α => (height a).toNat := fun a b hab => by
  have := Fintype.ofFinite α
  rw [← ENat.natCast_lt_natCast, natCast_toNat_height, natCast_toNat_height]
  exact height_strictMono hab (height_lt_card a).lt_top

/-- The natural-number valued coheight of a finite order is strictly antitone. -/
theorem toNat_coheight_strictAnti : StrictAnti fun a : α => (coheight a).toNat := fun _ _ hab =>
  toNat_height_strictMono (OrderDual.toDual_lt_toDual.mpr hab)

end ToNat

/-- **A linear order of Krull dimension `d` has exactly one element of each coheight `i ≤ d`.** -/
theorem existsUnique_coheight_eq_of_krullDim_eq {α : Type*} [LinearOrder α] {d i : ℕ}
    (h : krullDim α = d) (hi : i ≤ d) : ∃! a : α, coheight a = i := by
  have hcard := krullDim_eq_natCast_iff_natCard_eq.mp h
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  -- the coheights are `d + 1` distinct numbers in `[0, d]`, so each of them occurs
  have hinj := (toNat_coheight_strictAnti (α := α)).injective
  let φ (a : α) : Fin (d + 1) :=
    ⟨(coheight a).toNat, Nat.lt_succ_of_le (toNat_coheight_le h.le a)⟩
  have hφ : Function.Bijective φ :=
    Function.Injective.bijective_of_nat_card_le (fun _ _ hab ↦ hinj (congrArg Fin.val hab))
      (by simp [hcard])
  obtain ⟨a, ha⟩ := hφ.2 ⟨i, Nat.lt_succ_of_le hi⟩
  have hai : coheight a = i := by
    rw [← natCast_toNat_coheight, show (coheight a).toNat = i from congrArg Fin.val ha]
  exact ⟨a, hai, fun b hb ↦ hinj (congrArg ENat.toNat (hb.trans hai.symm))⟩

end Order

/-- Every point of a finite set has finite height in the set. -/
theorem Set.Finite.height_lt_top {α : Type*} [Preorder α] {s : Set α} (hs : s.Finite) (x : s) :
    Order.height x < ⊤ :=
  have := hs.fintype
  (Order.height_lt_card x).trans (ENat.natCast_lt_top _)

/-- A finite poset has a chain with `k + 1` elements exactly when `Order.krullDim P`, the length of
its longest chain, is at least `k`. -/
theorem TauCeti.chainCount_succ_ne_zero_iff (P : Type*) [PartialOrder P] [Finite P] {k : ℕ} :
    chainCount P (k + 1) ≠ 0 ↔ (k : WithBot ℕ∞) ≤ Order.krullDim P := by
  have := Fintype.ofFinite P
  have h (C : Finset P) : IsChain (· ≤ ·) (C : Set P) ↔ IsChain (· < ·) (C : Set P) :=
    ⟨IsChain.lt_of_le, fun hC => hC.mono_rel fun _ _ => le_of_lt⟩
  simp_rw [chainCount_def, Nat.card_ne_zero, Order.le_krullDim_iff_exists_isChain, h,
    nonempty_subtype, and_iff_left Subtype.finite]
