/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card

/-!
# Transversals of a fixed-point-free involution on a finite set

Let `f : α → α` map a finite set `S` to itself, involutively and without fixed points, so that
`S` is partitioned into the two-element orbits `{a, f a}`. A *transversal* of `f` on `S` is a
subset `T ⊆ S` meeting each orbit exactly once; equivalently, `a ∈ T ↔ f a ∉ T` for every
`a ∈ S`.

This file introduces `TauCeti.IsInvolutionTransversal`, provides the two ways of recognising a
transversal (by the defining equivalence, or from a covering by `T` and its image), records the
resulting splitting of a product over `S`, and counts the transversals: there are `2 ^ (#S / 2)`
of them, one binary choice per orbit. It also determines when a transversal exists with a prescribed
number of elements in each fibre of a map that intertwines `f` with an involution.

The counting theorem is the combinatorial half of `TauCeti.ncard_setOf_mul_map_eq_prod`, where
`f` is the action of a ring endomorphism, acting involutively on a set of primes of a Dedekind
domain, and a transversal picks one prime from each conjugate pair.

A fixed-point-free involution of a whole type is a perfect matching in the sense of
`TauCeti.IsPerfectMatching`; the notion here is its relative form, carried by a `Finset` rather
than by a type, which is what the arithmetic application supplies.

The induction used for the count — strip off one orbit, doubling the number of transversals —
is the one in `exists_transversal_family` of the formalization
[kim-em/erdos-unit-distance](https://github.com/kim-em/erdos-unit-distance), written for Alpöge's
disproof of the uniform-constant Erdős unit-distance conjecture, where it is run on ideals of a
CM field rather than on an abstract finite set.

## Main definitions

* `TauCeti.IsInvolutionTransversal`: `T` meets every orbit `{a, f a}`, `a ∈ S`, exactly once.

## Main results

* `TauCeti.isInvolutionTransversal_of_cover`: a subset disjoint from its image and covering `S`
  together with it is a transversal.
* `TauCeti.isInvolutionTransversal_map_iff`: an embedding that intertwines two maps carries the
  transversals of the one to transversals of the other.
* `TauCeti.IsInvolutionTransversal.prod_mul_prod_comp`: a transversal splits a product over `S`
  into the product over `T` and the product over `T` of the composite with `f`.
* `TauCeti.IsInvolutionTransversal.two_mul_card`: a transversal contains half of the elements.
* `TauCeti.map_mem_sdiff_pair`: removing one orbit `{a, f a}` of an involution of `S` leaves a
  set it still maps to itself.
* `TauCeti.IsInvolutionTransversal.card_filter_add_card_filter`,
  `TauCeti.exists_isInvolutionTransversal_card_filter_eq_iff`: if `π ∘ f = g ∘ π` on `S` for an
  involution `g`, a transversal with `n b` elements over each `b` exists exactly when
  `n b + n (g b)` is the number of elements of `S` over `b`.
* `TauCeti.ncard_setOf_isInvolutionTransversal`: there are `2 ^ (#S / 2)` transversals.
-/

public section

namespace TauCeti

variable {α : Type*} {f : α → α} {S T : Finset α}

/-- `T` is a transversal of the involution `f` on the finite set `S`: a subset of `S` containing
exactly one of `a` and `f a` for every `a ∈ S`. -/
structure IsInvolutionTransversal (f : α → α) (S T : Finset α) : Prop where
  /-- A transversal is a subset of the set it is a transversal of. -/
  subset : T ⊆ S
  /-- A transversal contains exactly one element of each orbit. -/
  mem_iff_notMem : ∀ a ∈ S, (a ∈ T ↔ f a ∉ T)

namespace IsInvolutionTransversal

/-- A transversal omits the partner of each of its elements. -/
theorem map_notMem_of_mem (hT : IsInvolutionTransversal f S T) {a : α} (ha : a ∈ T) :
    f a ∉ T := (hT.mem_iff_notMem a (hT.subset ha)).1 ha

/-- A transversal contains the partner of each element of `S` it omits. -/
theorem map_mem_of_notMem (hT : IsInvolutionTransversal f S T) {a : α} (ha : a ∈ S)
    (haT : a ∉ T) : f a ∈ T :=
  not_not.1 <| mt (hT.mem_iff_notMem a ha).2 haT

end IsInvolutionTransversal

/-- For `f` involutive on `T`, a subset `T` of `S` disjoint from its image and covering `S`
together with it is a transversal. -/
theorem isInvolutionTransversal_of_cover (hinvol : ∀ a ∈ T, f (f a) = a) (hsub : T ⊆ S)
    (hdisj : ∀ a ∈ T, f a ∉ T) (hcover : ∀ a ∈ S, a ∈ T ∨ ∃ b ∈ T, f b = a) :
    IsInvolutionTransversal f S T where
  subset := hsub
  mem_iff_notMem a ha := ⟨hdisj a, fun hfa => (hcover a ha).resolve_right
    fun ⟨b, hbT, hb⟩ => hfa (by rwa [← hb, hinvol b hbT])⟩

/-- Let the embedding `e` intertwine `f` on `S` with `g`. Then `T` is a transversal of `f` on `S`
exactly when its image under `e` is a transversal of `g` on the image of `S`. -/
theorem isInvolutionTransversal_map_iff {β : Type*} (e : α ↪ β) {g : β → β}
    (h : ∀ a ∈ S, g (e a) = e (f a)) :
    IsInvolutionTransversal g (S.map e) (T.map e) ↔ IsInvolutionTransversal f S T := by
  refine ⟨fun hT ↦ ⟨Finset.map_subset_map.1 hT.subset, fun a ha ↦ ?_⟩,
    fun hT ↦ ⟨Finset.map_subset_map.2 hT.subset, Finset.forall_mem_map.2 fun a ha ↦ ?_⟩⟩
  · simpa [h a ha] using hT.mem_iff_notMem (e a) (Finset.mem_map_of_mem e ha)
  · simpa [h a ha] using hT.mem_iff_notMem a ha

/-- A transversal of `f` on `S` splits a product over `S`: the factors indexed by `T` and the
factors indexed by its `f`-image together exhaust `S`. -/
@[to_additive /-- A sum over an involution-stable finset `S` splits over a transversal `T`: it is
the sum of `g` over `T` plus the sum of `g ∘ f` over `T`. -/]
theorem IsInvolutionTransversal.prod_mul_prod_comp (hT : IsInvolutionTransversal f S T)
    {M : Type*} [CommMonoid M] (g : α → M) (hmaps : ∀ a ∈ S, f a ∈ S)
    (hinvol : ∀ a ∈ S, f (f a) = a) :
    (∏ a ∈ T, g a) * (∏ a ∈ T, g (f a)) = ∏ a ∈ S, g a := by
  classical
  rw [← Finset.prod_sdiff hT.subset, mul_comm]
  congr 1
  refine Finset.prod_nbij' f f (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => hinvol a (hT.subset ha)) (fun a ha => hinvol a (Finset.mem_sdiff.1 ha).1)
    fun _ _ => rfl
  · exact Finset.mem_sdiff.2 ⟨hmaps a (hT.subset ha), hT.map_notMem_of_mem ha⟩
  · exact hT.map_mem_of_notMem (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 ha).2

/-- A transversal of an involution of `S` contains half of the elements of `S`. -/
theorem IsInvolutionTransversal.two_mul_card (hT : IsInvolutionTransversal f S T)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinvol : ∀ a ∈ S, f (f a) = a) : 2 * T.card = S.card := by
  rw [two_mul, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact hT.sum_add_sum_comp (fun _ ↦ 1) hmaps hinvol

/-- There are only finitely many transversals, since each is a subset of `S`. -/
theorem finite_setOf_isInvolutionTransversal (f : α → α) (S : Finset α) :
    {T : Finset α | IsInvolutionTransversal f S T}.Finite :=
  Set.Finite.subset S.powerset.finite_toSet fun _ hT => Finset.mem_powerset.2 hT.subset

/-- **Removing one orbit of an involution preserves its properties on the rest.** If `f` maps `S`
to itself and is involutive on it, then it maps `S \ {a, f a}` to itself: an element outside the
pair cannot be sent into it, since applying `f` twice returns it. -/
theorem map_mem_sdiff_pair [DecidableEq α]
    (hmaps : ∀ x ∈ S, f x ∈ S) (hinvol : ∀ x ∈ S, f (f x) = x)
    {a x : α} (ha : a ∈ S) (hx : x ∈ S \ {a, f a}) : f x ∈ S \ {a, f a} := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
  obtain ⟨hxS, hxa, hxb⟩ := hx
  refine ⟨hmaps x hxS, fun h => hxb ?_, fun h => hxa ?_⟩
  · rw [← hinvol x hxS, h]
  · rw [← hinvol x hxS, h, hinvol a ha]

/-- Adjoining an element `c` of the orbit `{a, f a}` to a transversal of `S \ {a, f a}` gives a
transversal of `S`. -/
private lemma isInvolutionTransversal_insert_of_sdiff_pair [DecidableEq α]
    (hinvol : ∀ x ∈ S, f (f x) = x)
    (hfree : ∀ x ∈ S, f x ≠ x) {a c : α} (hc : c ∈ S)
    (hcpair : ({c, f c} : Finset α) = {a, f a}) {T' : Finset α}
    (hT' : IsInvolutionTransversal f (S \ {a, f a}) T') :
    IsInvolutionTransversal f S (insert c T') := by
  have hS'c : S \ {a, f a} = S \ {c, f c} := by rw [hcpair]
  have hfcT' : f c ∉ T' := fun h => (by simp [hS'c] : f c ∉ S \ {a, f a}) (hT'.subset h)
  refine ⟨Finset.insert_subset hc (hT'.subset.trans Finset.sdiff_subset), fun x hx => ?_⟩
  by_cases hxc : x = c
  · subst hxc
    simp [Finset.mem_insert, hfree x hx, hfcT']
  by_cases hxfc : x = f c
  · subst hxfc
    simp [Finset.mem_insert, hinvol c hc, hfree c hc, hfcT']
  have hxS' : x ∈ S \ {a, f a} := by rw [hS'c]; simp [hx, hxc, hxfc]
  have hfxc : f x ≠ c := fun h => hxfc (by rw [← hinvol x hx, h])
  rw [Finset.mem_insert, Finset.mem_insert]
  simp only [hxc, hfxc, false_or]
  exact hT'.mem_iff_notMem x hxS'

/-- Restricting a transversal of `S` to `S \ {a, f a}` gives a transversal there. -/
private lemma isInvolutionTransversal_sdiff_pair [DecidableEq α] (hmaps : ∀ x ∈ S, f x ∈ S)
    (hinvol : ∀ x ∈ S, f (f x) = x) {a : α} (ha : a ∈ S) (hT : IsInvolutionTransversal f S T) :
    IsInvolutionTransversal f (S \ {a, f a}) (T \ {a, f a}) := by
  refine ⟨Finset.sdiff_subset_sdiff hT.subset (Finset.Subset.refl _), fun x hx => ?_⟩
  have hfx := map_mem_sdiff_pair hmaps hinvol ha hx
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hfx ⊢
  simp only [hx.2.1, hx.2.2, hfx.2.1, hfx.2.2, not_false_eq_true, and_true]
  exact hT.mem_iff_notMem x hx.1

/-- The transversals of `S` are the two extensions, by `a` or by `f a`, of the transversals of
`S \ {a, f a}`. -/
private lemma setOf_isInvolutionTransversal_eq_image_union [DecidableEq α]
    (hmaps : ∀ x ∈ S, f x ∈ S)
    (hinvol : ∀ x ∈ S, f (f x) = x) (hfree : ∀ x ∈ S, f x ≠ x) {a : α} (ha : a ∈ S) :
    {T : Finset α | IsInvolutionTransversal f S T} =
      (insert a '' {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T}) ∪
        (insert (f a) '' {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T}) := by
  ext T
  constructor
  · intro hT
    by_cases haT : a ∈ T
    · have herase : T \ {a, f a} = T.erase a := by
        rw [Finset.sdiff_insert, Finset.sdiff_singleton_eq_erase,
          Finset.erase_eq_of_notMem (hT.map_notMem_of_mem haT)]
      exact Or.inl ⟨_, isInvolutionTransversal_sdiff_pair hmaps hinvol ha hT, by
        rw [herase]; exact Finset.insert_erase haT⟩
    · have hfaT : f a ∈ T := hT.map_mem_of_notMem ha haT
      have herase : T \ {a, f a} = T.erase (f a) := by
        rw [Finset.sdiff_insert_of_notMem haT, Finset.sdiff_singleton_eq_erase]
      exact Or.inr ⟨_, isInvolutionTransversal_sdiff_pair hmaps hinvol ha hT, by
        rw [herase]; exact Finset.insert_erase hfaT⟩
  · rintro (⟨T', hT', rfl⟩ | ⟨T', hT', rfl⟩)
    · exact isInvolutionTransversal_insert_of_sdiff_pair hinvol hfree ha rfl hT'
    · exact isInvolutionTransversal_insert_of_sdiff_pair hinvol hfree (hmaps a ha)
        (by rw [hinvol a ha, Finset.pair_comm]) hT'

/-- Removing one orbit `{a, f a}` of a fixed-point-free involution halves the number of
transversals: each transversal of the rest extends in exactly two ways. -/
private lemma ncard_setOf_isInvolutionTransversal_eq_two_mul [DecidableEq α]
    (hmaps : ∀ x ∈ S, f x ∈ S)
    (hinvol : ∀ x ∈ S, f (f x) = x) (hfree : ∀ x ∈ S, f x ≠ x) {a : α} (ha : a ∈ S) :
    {T : Finset α | IsInvolutionTransversal f S T}.ncard =
      2 * {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T}.ncard := by
  have haS' : a ∉ S \ {a, f a} := by simp
  have hfaS' : f a ∉ S \ {a, f a} := by simp
  have hinsert : ∀ c ∉ S \ {a, f a},
      Set.InjOn (insert c) {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T} := by
    intro c hc
    refine (Finset.insert_injOn_notMem c).mono ?_
    intro T hT h
    exact hc (hT.subset h)
  have hdisj : Disjoint
      (insert a '' {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T})
      (insert (f a) '' {T : Finset α | IsInvolutionTransversal f (S \ {a, f a}) T}) := by
    rw [Set.disjoint_left]
    rintro U ⟨T₁, _, rfl⟩ ⟨T₂, h₂, h⟩
    have hmem : a ∈ insert (f a) T₂ := h ▸ Finset.mem_insert_self a T₁
    rcases Finset.mem_insert.1 hmem with h' | h'
    · exact hfree a ha h'.symm
    · exact haS' (h₂.subset h')
  have hfin := finite_setOf_isInvolutionTransversal f (S \ {a, f a})
  rw [setOf_isInvolutionTransversal_eq_image_union hmaps hinvol hfree ha,
    Set.ncard_union_eq hdisj (hfin.image _) (hfin.image _),
    (hinsert a haS').ncard_image, (hinsert (f a) hfaS').ncard_image, two_mul]

/-- **The transversal count.** A fixed-point-free involution of a finite set `S` has exactly
`2 ^ (#S / 2)` transversals: one binary choice per orbit. -/
theorem ncard_setOf_isInvolutionTransversal (hmaps : ∀ a ∈ S, f a ∈ S)
    (hinvol : ∀ a ∈ S, f (f a) = a) (hfree : ∀ a ∈ S, f a ≠ a) :
    {T : Finset α | IsInvolutionTransversal f S T}.ncard = 2 ^ (S.card / 2) := by
  classical
  revert hmaps hinvol hfree
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro hmaps hinvol hfree
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have hsingle : {T : Finset α | IsInvolutionTransversal f ∅ T} = {∅} :=
        Set.eq_singleton_iff_unique_mem.2
          ⟨⟨Finset.Subset.refl _, fun a ha => absurd ha (by simp)⟩,
            fun T hT => Finset.subset_empty.1 hT.subset⟩
      simp [hsingle]
    -- Induction step: remove the orbit `{a, f a}` of a chosen element, which doubles the count
    -- while `#S` drops by `2`.
    have hab : f a ≠ a := hfree a ha
    have hpair : ({a, f a} : Finset α) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ha
      · exact Finset.mem_singleton.1 hx ▸ hmaps a ha
    have hpaircard : ({a, f a} : Finset α).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hab.symm), Finset.card_singleton]
    have hcard : S.card = (S \ {a, f a}).card + 2 := by
      have h2 : 2 ≤ S.card := hpaircard ▸ Finset.card_le_card hpair
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hpair, hpaircard]
      omega
    have hssub : S \ {a, f a} ⊂ S := ⟨Finset.sdiff_subset, fun h => by simpa using h ha⟩
    rw [ncard_setOf_isInvolutionTransversal_eq_two_mul hmaps hinvol hfree ha,
      ih _ hssub (fun x hx => map_mem_sdiff_pair hmaps hinvol ha hx)
        (fun x hx => hinvol x (Finset.sdiff_subset hx))
        (fun x hx => hfree x (Finset.sdiff_subset hx)), hcard]
    have hhalf : ((S \ {a, f a}).card + 2) / 2 = (S \ {a, f a}).card / 2 + 1 := by omega
    rw [hhalf, pow_succ]
    omega

open Finset in
/-- An involution on a finite set admits an invariant subset of every even size
up to the size of the set, even if the involution has fixed points. -/
theorem exists_subset_card_eq_two_mul_of_mapsTo {m : ℕ}
    (hS : ∀ x ∈ S, f x ∈ S) (hinvol : ∀ x ∈ S, f (f x) = x)
    (hm : 2 * m ≤ #S) : ∃ T ⊆ S, #T = 2 * m ∧ ∀ x ∈ T, f x ∈ T := by
  classical
  let A := S.filter fun x ↦ f x ≠ x
  have hAS : A ⊆ S := filter_subset _ _
  have hA : ∀ x ∈ A, f x ∈ A := by
    intro x hx
    obtain ⟨hxS, hne⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hS x hxS, by rw [hinvol x hxS]; exact hne.symm⟩
  -- Any extension of the moved points inside S adds only fixed points.
  by_cases h : #A ≤ 2 * m
  · obtain ⟨T, hAT, hTS, ht⟩ := exists_subsuperset_card_eq hAS h hm
    refine ⟨T, hTS, ht, fun x hx ↦ ?_⟩
    by_cases he : f x = x
    · exact he.symm ▸ hx
    · exact hAT (hA x (mem_filter.mpr ⟨hTS hx, he⟩))
  -- Otherwise select m representatives of two-element orbits and add their partners.
  have hi : ∀ x ∈ A, f (f x) = x := fun x hx ↦ hinvol x (hAS hx)
  obtain ⟨R, hR⟩ : ∃ R, IsInvolutionTransversal f A R := by
    apply Set.nonempty_of_ncard_ne_zero (s := {R | IsInvolutionTransversal f A R})
    rw [ncard_setOf_isInvolutionTransversal hA hi (fun _ hx ↦ (mem_filter.mp hx).2)]
    exact pow_ne_zero _ (by decide)
  have := hR.two_mul_card hA hi
  obtain ⟨U, hUR, hu⟩ := exists_subset_card_eq (by omega : m ≤ #R)
  have hUS := hUR.trans (hR.subset.trans hAS)
  have hT : IsInvolutionTransversal f (U ∪ U.image f) U :=
    isInvolutionTransversal_of_cover (fun x hx ↦ hinvol x (hUS hx)) subset_union_left
      (fun _ hx hf ↦ hR.map_notMem_of_mem (hUR hx) (hUR hf)) (by simp)
  have hTS : U ∪ U.image f ⊆ S :=
    union_subset hUS (image_subset_iff.mpr fun x hx ↦ hS x (hUS hx))
  have hclosed : ∀ x ∈ U ∪ U.image f, f x ∈ U ∪ U.image f := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact mem_union_right _ (mem_image_of_mem f hxU)
    · exact mem_union_left _ (hT.map_mem_of_notMem hx hxU)
  refine ⟨_, hTS, ?_, hclosed⟩
  rw [← hT.two_mul_card hclosed (fun x hx ↦ hinvol x (hTS hx)), hu]

/-! ### Transversals with prescribed fibre counts -/

section FibreCounts

variable {β : Type*} [DecidableEq β] {π : α → β} {g : β → β}

/-- Let `π` intertwine `f` on `S` with an involution `g`. The elements of a transversal over `b`
and over `g b` are together as many as the elements of `S` over `b`. -/
theorem IsInvolutionTransversal.card_filter_add_card_filter (hT : IsInvolutionTransversal f S T)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinvol : ∀ a ∈ S, f (f a) = a) (hg : Function.Involutive g)
    (hπ : ∀ a ∈ S, π (f a) = g (π a)) (b : β) :
    {a ∈ T | π a = b}.card + {a ∈ T | π a = g b}.card = {a ∈ S | π a = b}.card := by
  classical
  simp only [Finset.card_filter]
  rw [← hT.sum_add_sum_comp (fun a => if π a = b then 1 else 0) hmaps hinvol]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by simp only [hπ a (hT.subset ha), hg.eq_iff]

/-- Removing the orbit `{c, f c}` from `S` lowers the number of elements over `b` by one for each
of `b = π c` and `g b = π c`. -/
private lemma card_filter_sdiff_pair_add [DecidableEq α] (hmaps : ∀ a ∈ S, f a ∈ S)
    (hfree : ∀ a ∈ S, f a ≠ a) (hg : Function.Involutive g) (hπ : ∀ a ∈ S, π (f a) = g (π a))
    {c : α} (hc : c ∈ S) (b : β) :
    {a ∈ S \ {c, f c} | π a = b}.card + ((if b = π c then 1 else 0) +
      (if g b = π c then 1 else 0)) = {a ∈ S | π a = b}.card := by
  have hsub : ({c, f c} : Finset α) ⊆ S :=
    Finset.insert_subset hc (Finset.singleton_subset_iff.2 (hmaps c hc))
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_sdiff hsub,
    Finset.sum_pair (hfree c hc).symm, hπ c hc]
  simp only [eq_comm (b := b), hg.eq_iff]

/-- The existence half of `exists_isInvolutionTransversal_card_filter_eq_iff`. -/
private lemma exists_isInvolutionTransversal_card_filter_eq (hmaps : ∀ a ∈ S, f a ∈ S)
    (hinvol : ∀ a ∈ S, f (f a) = a) (hfree : ∀ a ∈ S, f a ≠ a) (hg : Function.Involutive g)
    (hπ : ∀ a ∈ S, π (f a) = g (π a)) (n : β → ℕ)
    (hn : ∀ b, n b + n (g b) = {a ∈ S | π a = b}.card) :
    ∃ T, IsInvolutionTransversal f S T ∧ ∀ b, {a ∈ T | π a = b}.card = n b := by
  classical
  induction S using Finset.strongInduction generalizing n with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · refine ⟨∅, ⟨Finset.Subset.refl _, by simp⟩, fun b => ?_⟩
      have := hn b
      simp only [Finset.filter_empty, Finset.card_empty] at this ⊢
      omega
    -- Choose an element `c` of the orbit of `a` whose fibre still has to be filled.
    obtain ⟨c, hc, hpos⟩ : ∃ c ∈ S, 0 < n (π c) := by
      have h1 : 0 < {x ∈ S | π x = π a}.card :=
        Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
      by_cases h : 0 < n (π a)
      · exact ⟨a, ha, h⟩
      · exact ⟨f a, hmaps a ha, by have := hn (π a); rw [hπ a ha]; omega⟩
    have hssub : S \ {c, f c} ⊂ S := ⟨Finset.sdiff_subset, fun h => by simpa using h hc⟩
    have hle : ∀ b, (if b = π c then 1 else 0) ≤ n b := fun b => by
      split_ifs with h
      · subst h; omega
      · omega
    obtain ⟨T, hT, hTn⟩ := ih _ hssub (fun x hx => map_mem_sdiff_pair hmaps hinvol hc hx)
      (fun x hx => hinvol x (Finset.sdiff_subset hx))
      (fun x hx => hfree x (Finset.sdiff_subset hx))
      (fun x hx => hπ x (Finset.sdiff_subset hx))
      (fun b => n b - if b = π c then 1 else 0) (fun b => by
        have h := card_filter_sdiff_pair_add hmaps hfree hg hπ hc b
        have h1 := hle b
        have h2 := hle (g b)
        have h3 := hn b
        omega)
    have hcT : c ∉ T := fun h => by simpa using hT.subset h
    refine ⟨insert c T, isInvolutionTransversal_insert_of_sdiff_pair hinvol hfree hc rfl hT,
      fun b => ?_⟩
    have h1 := hle b
    have h2 := hTn b
    rw [Finset.filter_insert]
    by_cases h : π c = b
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [hcT])]
      rw [ite_eq_left h.symm] at h1 h2
      omega
    · rw [ite_eq_right h]
      rw [ite_eq_right (Ne.symm h)] at h2
      omega

/-- **Transversals with prescribed fibre counts.** Let `f` be a fixed-point-free involution of
`S`, and let `π` intertwine it with an involution `g`. There is a transversal with `n b` elements
over each `b` exactly when `n b + n (g b)` is the number of elements of `S` over `b`. -/
theorem exists_isInvolutionTransversal_card_filter_eq_iff (hmaps : ∀ a ∈ S, f a ∈ S)
    (hinvol : ∀ a ∈ S, f (f a) = a) (hfree : ∀ a ∈ S, f a ≠ a) (hg : Function.Involutive g)
    (hπ : ∀ a ∈ S, π (f a) = g (π a)) (n : β → ℕ) :
    (∃ T, IsInvolutionTransversal f S T ∧ ∀ b, {a ∈ T | π a = b}.card = n b) ↔
      ∀ b, n b + n (g b) = {a ∈ S | π a = b}.card := by
  refine ⟨fun ⟨T, hT, hn⟩ b => ?_,
    exists_isInvolutionTransversal_card_filter_eq hmaps hinvol hfree hg hπ n⟩
  rw [← hn b, ← hn (g b)]
  exact hT.card_filter_add_card_filter hmaps hinvol hg hπ b

end FibreCounts

end TauCeti
