/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Countable ranges, pigeonhole, and predicates with countable truth sides

This file collects elementary set-theoretic countability results (with no topology or cardinal
machinery):

* closure of countable-range functions under pointwise binary operations and finite folds/suprema;
* countable closures of countable sets under maps with countable values;
* extending a partially injective map to a left inverse into `α ⊕ ℕ` that stays injective on an
  extra countable set;
* the uncountable pigeonhole principle for sets and countable witness selection for relations on a
  countable domain;
* simultaneous constancy and countable-range results for countably many predicates `P i` on a type
  `X`, each of which *splits* `X` with a countable side (either `{x | P i x}` or `{x | ¬ P i x}` is
  countable). Off the union of the countable sides, every `P i` is constant, so anything determined
  by their truth values takes countably many values. In descriptive set theory this bounds the
  number of classes of an equivalence relation decided by countably many tests, such as the truth
  values of countably many sentences.

## Main results

* `Set.Countable.range_comp₂`: combining two countable-range functions with any binary operation
  yields a countable-range function.
* `Finset.countable_range_fold`: the pointwise fold over a finset of countable-range functions has
  countable range; `Finset.countable_range_sup` is the case of `Finset.sup`.
* `Set.Countable.exists_countable_superset_forall_subset`: a countable set lies in a countable set
  closed under a map with countable values.
* `Set.InjOn.exists_injOn_eq_inl`: a map `g : α → β` injective on `T` has a left inverse
  `β → α ⊕ ℕ` on `T`, through `Sum.inl`, that is injective on `g '' T ∪ S` for a given countable
  set `S`.
* `TauCeti.exists_not_countable_inter_preimage_singleton_of_countable_image`: a map taking
  countably many values on an uncountable set has an uncountable fiber in that set;
  `TauCeti.exists_not_countable_inter_preimage_singleton` is the case of a countable codomain.
* `TauCeti.exists_countable_forall_exists_mem`: for a relation between a countable type and an
  arbitrary type, countably many elements of the second type serve as witnesses for every element
  of the first that has a witness.
* `TauCeti.exists_countable_exceptions_of_splits`: outside one countable set, every `P i` is
  constant.
* `TauCeti.countable_range_of_splits`: a map that depends only on the truth values of the `P i`
  has countable range.
* `TauCeti.constant_off_countable_of_splits`: on a nonempty type, such a map is constant off a
  countable set; `TauCeti.constant_off_countable_of_separating_splits` is the case of a map whose
  values are separated by countably many tests.

## References

* Ported from `cameronfreer/infinitary-logic` at commit
  `518a366cba97b1ae8c4dc64a297a396939bc3e0b`, `InfinitaryLogic/Descriptive/CountableSplits.lean`.
* Divergences from that source: the constancy result is stated for any map determined by the
  predicates, with the separating-tests form as a corollary, and assumes only that the domain is
  nonempty rather than uncountable.
  `TauCeti.exists_countable_forall_exists_mem` is not from that source; it is the choice of
  witnesses in the proof of Lemma 2.9 of V. Guirardel and G. Levitt, *JSJ decompositions of
  groups*, Astérisque 395 (2017).
  `TauCeti.exists_not_countable_inter_preimage_singleton_of_countable_image` and
  `TauCeti.exists_not_countable_inter_preimage_singleton` are not from that source either; they
  are the uncountable case of the infinite pigeonhole principle.
-/

public section

/-! ### Countable ranges of pointwise operations -/

/-- If `f` and `g` have countable ranges, then so does `fun x ↦ op (f x) (g x)` for any binary
operation `op`. -/
theorem Set.Countable.range_comp₂ {α : Sort*} {β γ δ : Type*} {f : α → β} {g : α → γ}
    (hf : (Set.range f).Countable) (hg : (Set.range g).Countable) (op : β → γ → δ) :
    (Set.range fun x ↦ op (f x) (g x)).Countable :=
  (hf.image2 hg op).mono (by rintro _ ⟨x, rfl⟩; exact ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩)

/-- The pointwise fold over a finset of countable-range functions has countable range. -/
theorem Finset.countable_range_fold {κ α : Type*} {Ω : Sort*} (s : Finset κ) (op : α → α → α)
    [Std.Commutative op] [Std.Associative op] (b : α) {f : κ → Ω → α}
    (hf : ∀ j ∈ s, (Set.range (f j)).Countable) :
    (Set.range fun ω ↦ s.fold op b (fun j ↦ f j ω)).Countable := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.fold_empty] using (Set.countable_singleton b).mono Set.range_const_subset
  | cons a s ha ih =>
    simpa only [Finset.fold_cons] using
      (hf a (Finset.mem_cons_self a s)).range_comp₂
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)) op

/-- The pointwise finite supremum of countable-range functions has countable range.
The empty supremum is the constant bottom function. -/
theorem Finset.countable_range_sup {κ α : Type*} {Ω : Sort*} [SemilatticeSup α] [OrderBot α]
    (s : Finset κ) {f : κ → Ω → α} (hf : ∀ j ∈ s, (Set.range (f j)).Countable) :
    (Set.range fun ω ↦ s.sup (fun j ↦ f j ω)).Countable :=
  s.countable_range_fold (· ⊔ ·) ⊥ hf

/-! ### Countable closures -/

/-- A countable set lies in a countable set `t` closed under a map `f` with countable values:
`f a ⊆ t` for every `a ∈ t`. -/
theorem Set.Countable.exists_countable_superset_forall_subset {α : Type*} {s : Set α}
    (hs : s.Countable) {f : α → Set α} (hf : ∀ a, (f a).Countable) :
    ∃ t, s ⊆ t ∧ t.Countable ∧ ∀ a ∈ t, f a ⊆ t := by
  let T : ℕ → Set α := fun n ↦ Nat.rec s (fun _ u ↦ u ∪ ⋃ a ∈ u, f a) n
  have hT (n : ℕ) : T (n + 1) = T n ∪ ⋃ a ∈ T n, f a := rfl
  refine ⟨⋃ n, T n, Set.subset_iUnion T 0, Set.countable_iUnion fun n ↦ ?_, fun a ha ↦ ?_⟩
  · induction n with
    | zero => exact hs
    | succ n ih => rw [hT]; exact ih.union (ih.biUnion fun a _ ↦ hf a)
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    refine (Set.subset_biUnion_of_mem hn).trans ?_
    exact Set.subset_union_right.trans ((hT n).ge.trans (Set.subset_iUnion T (n + 1)))

/-! ### Extending injective maps over a countable set -/

/-- A map `g : α → β` injective on `T` has a left inverse `p : β → α ⊕ ℕ` on `T`, through
`Sum.inl`, that is injective on `g '' T ∪ S` for any countable set `S`. -/
theorem Set.InjOn.exists_injOn_eq_inl {α β : Type*} {g : α → β} {T : Set α}
    (hg : T.InjOn g) {S : Set β} (hS : S.Countable) :
    ∃ p : β → α ⊕ ℕ, (g '' T ∪ S).InjOn p ∧ ∀ x ∈ T, p (g x) = Sum.inl x := by
  classical
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.mp hS
  let p : β → α ⊕ ℕ := fun y ↦ if h : y ∈ g '' T then Sum.inl h.choose else Sum.inr (e y)
  have hpg {x : α} (hx : x ∈ T) : p (g x) = Sum.inl x := by
    have h : g x ∈ g '' T := ⟨x, hx, rfl⟩
    simp only [p, dite_eq_left h, Sum.inl.injEq]
    exact hg h.choose_spec.1 hx h.choose_spec.2
  refine ⟨p, fun y hy z hz hyz ↦ ?_, fun x hx ↦ hpg hx⟩
  by_cases hy' : y ∈ g '' T <;> by_cases hz' : z ∈ g '' T
  · obtain ⟨x, hx, rfl⟩ := hy'
    obtain ⟨x', hx', rfl⟩ := hz'
    rw [hpg hx, hpg hx', Sum.inl.injEq] at hyz
    rw [hyz]
  · simp only [p, dite_eq_left hy', dite_eq_right hz', reduceCtorEq] at hyz
  · simp only [p, dite_eq_right hy', dite_eq_left hz', reduceCtorEq] at hyz
  · simp only [p, dite_eq_right hy', dite_eq_right hz', Sum.inr.injEq] at hyz
    exact he (hy.resolve_left hy') (hz.resolve_left hz') hyz

namespace TauCeti

open Set

/-! ### Uncountable pigeonhole and countable witnesses -/

/-- **Uncountable pigeonhole principle, countable image.** A map taking countably many values on an
uncountable set has an uncountable fiber in that set. -/
theorem exists_not_countable_inter_preimage_singleton_of_countable_image {ι γ : Type*}
    {s : Set ι} (hs : ¬s.Countable) {g : ι → γ} (hg : (g '' s).Countable) :
    ∃ c, ¬(s ∩ g ⁻¹' {c}).Countable := by
  by_contra! h
  exact hs ((hg.biUnion fun c _ ↦ h c).mono fun i hi ↦
    mem_biUnion (mem_image_of_mem g hi) (⟨hi, rfl⟩ : i ∈ s ∩ g ⁻¹' {g i}))

/-- **Uncountable pigeonhole principle.** A map from an uncountable set to a countable type has an
uncountable fiber in that set. -/
theorem exists_not_countable_inter_preimage_singleton {ι γ : Type*} [Countable γ] {s : Set ι}
    (hs : ¬s.Countable) (g : ι → γ) : ∃ c, ¬(s ∩ g ⁻¹' {c}).Countable :=
  exists_not_countable_inter_preimage_singleton_of_countable_image hs (to_countable _)

/-- **Countably many witnesses.** For a relation `P` between a countable type and an arbitrary
type, some countable set of elements of the second type contains, for every `a` with `P a i` for
some `i`, an element `j` with `P a j`. -/
theorem exists_countable_forall_exists_mem {α : Sort*} {ι : Type*} [Countable α]
    (P : α → ι → Prop) : ∃ J : Set ι, J.Countable ∧ ∀ a i, P a i → ∃ j ∈ J, P a j :=
  ⟨range fun a : {a // ∃ i, P a i} => a.property.choose, countable_range _,
    fun a i hi => ⟨_, ⟨⟨a, i, hi⟩, rfl⟩, (⟨i, hi⟩ : ∃ i, P a i).choose_spec⟩⟩

/-! ### Predicates with countable truth sides -/

variable {X : Type*} {ι : Sort*} [Countable ι]

/-- **Simultaneous constancy off a countable set.** If each of countably many predicates has a
countable truth side, then outside one countable set every predicate takes a single value. -/
theorem exists_countable_exceptions_of_splits {P : ι → X → Prop}
    (hsplit : ∀ i, {x | P i x}.Countable ∨ {x | ¬ P i x}.Countable) :
    ∃ N : Set X, N.Countable ∧ ∀ x ∉ N, ∀ y ∉ N, ∀ i, P i x ↔ P i y := by
  have h : ∀ i, ∃ S : Set X, S.Countable ∧ ∀ x ∉ S, ∀ y ∉ S, P i x ↔ P i y := fun i ↦
    (hsplit i).elim (fun h ↦ ⟨_, h, fun _ hx _ hy ↦ iff_of_false hx hy⟩)
      (fun h ↦ ⟨_, h, fun _ hx _ hy ↦ iff_of_true (not_not.mp hx) (not_not.mp hy)⟩)
  choose S hS hoff using h
  exact ⟨⋃ i, S i, countable_iUnion hS, fun x hx y hy i ↦
    hoff i x (fun h ↦ hx (mem_iUnion_of_mem i h)) y (fun h ↦ hy (mem_iUnion_of_mem i h))⟩

/-- **Countable range.** A map that depends only on the truth values of countably many predicates,
each with a countable truth side, has countable range: the countable exceptional set contributes
countably many values, and its complement at most one. -/
theorem countable_range_of_splits {Y : Type*} {P : ι → X → Prop} (g : X → Y)
    (hg : ∀ x y, (∀ i, P i x ↔ P i y) → g x = g y)
    (hsplit : ∀ i, {x | P i x}.Countable ∨ {x | ¬ P i x}.Countable) :
    (range g).Countable := by
  obtain ⟨N, hN, hconst⟩ := exists_countable_exceptions_of_splits hsplit
  have hsub : (g '' Nᶜ).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hg x y (hconst x hx y hy)
  rw [← image_univ, ← union_compl_self N, image_union]
  exact (hN.image g).union hsub.countable

/-- **Constant off a countable set.** On a nonempty type, a map that depends only on the truth
values of countably many predicates, each with a countable truth side, agrees with one of its
values outside a countable set. -/
theorem constant_off_countable_of_splits [Nonempty X] {Y : Sort*} {P : ι → X → Prop}
    (g : X → Y) (hg : ∀ x y, (∀ i, P i x ↔ P i y) → g x = g y)
    (hsplit : ∀ i, {x | P i x}.Countable ∨ {x | ¬ P i x}.Countable) :
    ∃ x₀, {x | g x ≠ g x₀}.Countable := by
  obtain ⟨N, hN, hconst⟩ := exists_countable_exceptions_of_splits hsplit
  by_cases h : ∃ x₀, x₀ ∉ N
  · obtain ⟨x₀, hx₀⟩ := h
    exact ⟨x₀, hN.mono fun x hx ↦ by_contra fun hxN ↦ hx (hg _ _ (hconst x hxN x₀ hx₀))⟩
  · -- every point is exceptional, so the whole type is countable
    push Not at h
    exact ⟨Classical.arbitrary X, hN.mono fun x _ ↦ h x⟩

/-- **Constant off a countable set, separating tests.** On a nonempty type, a map whose values are
separated by countably many tests, each with a countable truth side along the map, agrees with
one of its values outside a countable set. -/
theorem constant_off_countable_of_separating_splits [Nonempty X] {Y : Sort*} (f : X → Y)
    (test : ι → Y → Prop) (hsep : ∀ y z, (∀ i, test i y ↔ test i z) → y = z)
    (hsplit : ∀ i, {x | test i (f x)}.Countable ∨ {x | ¬ test i (f x)}.Countable) :
    ∃ x₀, {x | f x ≠ f x₀}.Countable :=
  constant_off_countable_of_splits f (fun _ _ h ↦ hsep _ _ h) hsplit

end TauCeti
