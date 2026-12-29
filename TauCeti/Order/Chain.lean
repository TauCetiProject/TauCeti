/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Bounds.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Extrema, injectivity and weights on finite chains, and counts of chains and maximal chains

A chain need not have a greatest element, and a finite set need not have one either, but a finite
chain always does: comparability upgrades a maximal element to a greatest one. Dually, a minimal
element of a finite chain is least. Well-foundedness can replace finiteness: a nonempty chain has a
greatest element if `>` is well-founded, and a least element if `<` is well-founded.

For these extremum results (`IsChain.exists_isGreatest`, `IsChain.exists_isLeast` and
`Finset.exists_max_image_of_forall_comparable`) the order is an arbitrary reflexive transitive `≤`
rather than a `Preorder`, matching the level of `Set.Finite.exists_maximal` and
`Set.Finite.exists_minimal`, so they also apply to a relation carrying no `Preorder` instance.
Every preorder supplies both instances. `Finset.exists_forall_of_isChain` states the greatest
element for a reflexive transitive relation `r` written as such, for relations that are not the
`≤` of their type.

The file also records that a function strictly monotone on a chain is injective on it and reflects
the order on it; these lemmas assume a partial order on the domain. Moreover, monotone Boolean
functions on a finite chain are compared by the number of elements where they are false.

If a finite family meets each chain of a strict order in at most `k` points, weights `l x`
and `u x` bound the number of its points on a chain strictly below and strictly above `x`,
respectively. Together with the membership indicator at `x`, they sum to `k`.

Maximal chains are elements of Mathlib's `Flag`. A bounded order has as many of them as its interval
`[⊥, ⊤]`.

Finally, `TauCeti.chainCount P j` counts the chains with `j` elements of a type `P` with a relation
`≤`. These are the chains as finite sets, so in a preorder that is not a partial order a chain may
contain distinct elements `x ≤ y ≤ x`.

## Main definitions

* `TauCeti.chainCount P j`: the number of chains of `P` with `j` elements.

## Main results

* `IsChain.exists_isGreatest`: a nonempty finite chain has a greatest element.
* `IsChain.exists_isLeast`: a nonempty finite chain has a least element.
* `IsChain.exists_isLeast_of_wellFoundedLT`, `IsChain.exists_isGreatest_of_wellFoundedGT`: ends of
  chains under well-foundedness hypotheses.
* `IsChain.decidableFinset`: being a chain for a decidable relation is decidable on finite sets.
* `IsChain.exists_embedding_mem_iff_subset`: for each set `F` in a finite chain strictly above `I`,
  choose a representative outside `I` that first appears at `F`.
* `IsChain.injOn_of_strictMonoOn`: a strictly monotone function is injective on a chain.
* `IsChain.le_iff_le_of_strictMonoOn`: a strictly monotone function reflects the order on a chain.
* `IsChain.exists_orderEmbedding_fin_map_eq`: a finite chain in a partial order is enumerated in
  increasing order by an order embedding of `Fin n`.
* `IsChain.card_filter_eq_false_lt`: if the monotone Boolean function `f` is false and `g` is true
  at some element of a finite chain, then `g` is false at fewer elements of the chain than `f`.
* `Finset.exists_chain_weights` constructs the weights `l` and `u`. Along a step from `x` to `y`,
  `l` increases by at least the indicator at `x` and `u` decreases by at least the indicator at `y`.
* `Finset.exists_forall_of_isChain`: a nonempty finite set that is a chain for a reflexive
  transitive relation `r` has an element above all its elements for `r`.
* `Finset.exists_max_image_of_forall_comparable`: a nonempty finite set on which a function to a
  reflexive transitive order takes pairwise comparable values has a point where the value is
  greatest.
* `TauCeti.natCard_flag_Icc_bot_top`: a bounded order has as many maximal chains as its interval
  `[⊥, ⊤]`.
* `TauCeti.chainCount_eq_zero_of_card_lt`: a finite order has no chain with more elements than the
  order.
* `OrderIso.chainCount_eq`: isomorphic orders have the same numbers of chains.

## References

* `TauCeti.chainCount_eq_zero_of_card_lt` is adapted from the lemma of the same name for chains
  between two elements in `EnumerativeCombinatorics/IncidenceAlgebra/ZetaPolynomial.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace IsChain

/-- Whether a finite set is a chain for a decidable relation is decidable. -/
instance decidableFinset {α : Type*} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]
    {s : Finset α} : Decidable (IsChain r (s : Set α)) :=
  decidable_of_iff' (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x) Iff.rfl

variable {α : Type*} [LE α] [IsTrans α (· ≤ ·)] [Std.Refl (· ≤ · : α → α → Prop)] {s : Set α}

/-- A nonempty finite chain has a greatest element. -/
theorem exists_isGreatest (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsGreatest s a := by
  obtain ⟨a, hmax⟩ := hfin.exists_maximal hne
  exact ⟨a, hmax.prop, fun b hb => (hchain.total hb hmax.prop).elim id (hmax.le_of_ge hb)⟩

/-- A nonempty finite chain has a least element. -/
theorem exists_isLeast (hchain : IsChain (· ≤ ·) s) (hfin : s.Finite) (hne : s.Nonempty) :
    ∃ a, IsLeast s a := by
  obtain ⟨a, hmin⟩ := hfin.exists_minimal hne
  exact ⟨a, hmin.prop, fun b hb => (hchain.total hmin.prop hb).elim id (hmin.le_of_le hb)⟩

end IsChain

/-- In a well-founded order every nonempty chain has a least element. -/
theorem IsChain.exists_isLeast_of_wellFoundedLT {α : Type*} [Preorder α] [WellFoundedLT α]
    {C : Set α} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) : ∃ a, IsLeast C a := by
  obtain ⟨a, ha⟩ := exists_minimal_of_wellFoundedLT (· ∈ C) hne
  exact ⟨a, ha.prop, fun x hx => (hC.total ha.prop hx).elim id (ha.le_of_le hx)⟩

/-- In an order with well-founded `>` every nonempty chain has a greatest element. -/
theorem IsChain.exists_isGreatest_of_wellFoundedGT {α : Type*} [Preorder α] [WellFoundedGT α]
    {C : Set α} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) : ∃ a, IsGreatest C a := by
  obtain ⟨a, ha⟩ := exists_maximal_of_wellFoundedGT (· ∈ C) hne
  exact ⟨a, ha.prop, fun x hx => (hC.total hx ha.prop).elim id (ha.le_of_ge hx)⟩

/-- The supremum of a finite chain is bottom or belongs to the chain. -/
theorem IsChain.sSup_eq_bot_or_mem {α : Type*} [PartialOrder α] [OrderBot α] [OrderSupSet α]
    {S : Set α} (hS : IsChain (· ≤ ·) S) (hfin : S.Finite) : sSup S = ⊥ ∨ sSup S ∈ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl sSup_empty
  obtain ⟨a, ha⟩ := hS.exists_isGreatest hfin hne
  rw [ha.isLUB.sSup_eq]
  exact Or.inr ha.1

open Set Function in
/-- Choose distinct representatives outside `I` for a finite chain strictly above `I`.
The representative of `F` first appears at `F` in the chain. -/
theorem IsChain.exists_embedding_mem_iff_subset {α : Type*} {C : Set (Set α)} {I : Set α}
    (hC : IsChain (· ⊆ ·) C) (hfin : C.Finite) (hI : ∀ F ∈ C, I ⊂ F) :
    ∃ p : C ↪ α, (∀ F, p F ∉ I) ∧ ∀ F G : C, p F ∈ G.val ↔ F.val ⊆ G.val := by
  have hD := hC.insert (a := I) fun F hF _ ↦ Or.inl (hI F hF).1
  have step (F : C) : ∃ x ∉ I, ∀ G : C, x ∈ G.val ↔ F.val ⊆ G.val := by
    -- Find the last set before `F`, including `I` as a possible predecessor.
    let D := {G ∈ insert I C | G ⊂ F.val}
    have hID : I ∈ D := ⟨mem_insert .., hI _ F.property⟩
    have hchain : IsChain (· ⊆ ·) D := hD.mono fun _ h ↦ h.1
    obtain ⟨A, hA, htop⟩ := hchain.exists_isGreatest ((hfin.insert I).sep (· ⊂ F.val)) ⟨I, hID⟩
    obtain ⟨x, hx, hxA⟩ := exists_of_ssubset hA.2
    refine ⟨x, fun hi ↦ hxA (htop hID hi), fun G ↦ ⟨fun hg ↦ ?_, fun h ↦ h hx⟩⟩
    by_contra hn
    have hGF := (hC.total F.property G.property).resolve_left hn
    exact hxA (htop ⟨mem_insert_of_mem _ G.property, hGF, hn⟩ hg)
  choose p hpI hp using step
  have hinj : Injective p := by
    intro F G he
    have hself (A : C) := (hp A A).2 Subset.rfl
    exact Subtype.ext (Subset.antisymm ((hp F G).1 (he.symm ▸ hself G))
      ((hp G F).1 (he ▸ hself F)))
  exact ⟨⟨p, hinj⟩, hpI, hp⟩

/-- A function that is strictly monotone on a chain is injective on it. -/
theorem IsChain.injOn_of_strictMonoOn {α β : Type*} [PartialOrder α] [Preorder β] {s : Set α}
    {f : α → β} (hs : IsChain (· ≤ ·) s) (hf : StrictMonoOn f s) : s.InjOn f := by
  intro x hx y hy hxy
  rcases hs.total hx hy with h | h
  · exact h.eq_of_not_lt fun h' ↦ (hf hx hy h').ne hxy
  · exact (h.eq_of_not_lt fun h' ↦ (hf hy hx h').ne hxy.symm).symm

/-- On a chain, a strictly monotone function reflects the order: two elements of the chain compare
as their values do. -/
theorem IsChain.le_iff_le_of_strictMonoOn {α β : Type*} [PartialOrder α] [Preorder β]
    {s : Set α} {f : α → β} (hs : IsChain (· ≤ ·) s) (hf : StrictMonoOn f s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : x ≤ y ↔ f x ≤ f y := by
  refine ⟨hf.monotoneOn hx hy, fun h ↦ ?_⟩
  rcases hs.total hx hy with hxy | hyx
  · exact hxy
  · rcases hyx.lt_or_eq with hyx | rfl
    · exact absurd h (hf hy hx hyx).not_ge
    · exact le_rfl

open Finset in
/-- A finite chain `c` in a partial order is enumerated in increasing order by an order embedding
of `Fin #c`. For a linear order this is `Finset.orderEmbOfFin`. -/
theorem IsChain.exists_orderEmbedding_fin_map_eq {α : Type*} [PartialOrder α] {c : Finset α}
    (hc : IsChain (· ≤ ·) (c : Set α)) : ∃ f : Fin #c ↪o α, univ.map f.toEmbedding = c := by
  classical
  induction h : #c generalizing c with
  | zero => exact ⟨OrderEmbedding.ofIsEmpty, by simp [card_eq_zero.1 h]⟩
  | succ n ih =>
    obtain ⟨a, ha, hmax⟩ := hc.exists_isGreatest c.finite_toSet
      (coe_nonempty.2 (card_pos.1 (by omega)))
    obtain ⟨f, hf⟩ := ih (c := c.erase a) (hc.mono (by simp))
      (by rw [card_erase_of_mem ha, h, Nat.add_sub_cancel])
    have hfc (m : Fin n) : f m ∈ c.erase a := hf ▸ mem_map_of_mem _ (mem_univ m)
    have hlt (m : Fin n) : f m < a :=
      lt_of_le_of_ne (hmax (mem_of_mem_erase (hfc m))) (ne_of_mem_erase (hfc m))
    have hmono : StrictMono (Fin.snoc (α := fun _ ↦ α) f a) := fun x y hxy ↦ by
      obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hxy)
      rcases y.eq_castSucc_or_eq_last with ⟨y, rfl⟩ | rfl
      · simpa using hxy
      · simpa using hlt x
    refine ⟨.ofStrictMono _ hmono, ?_⟩
    rw [← insert_erase ha, ← hf]
    ext b
    simp only [mem_map, mem_univ, true_and, mem_insert, Fin.exists_fin_succ',
      RelEmbedding.coe_toEmbedding, OrderEmbedding.coe_ofStrictMono, Fin.snoc_castSucc,
      Fin.snoc_last]
    exact or_comm.trans (or_congr_left eq_comm)

open Finset in
/-- On a finite chain `c`, if `f` is false and `g` is true at some element, then the monotone
function `g` is false at fewer elements of `c` than the monotone function `f`. -/
theorem IsChain.card_filter_eq_false_lt {α : Type*} [Preorder α] {c : Finset α}
    (hc : IsChain (· ≤ ·) (c : Set α)) {f g : α → Bool} (hf : Monotone f) (hg : Monotone g)
    {x : α} (hx : x ∈ c) (hfx : f x = false) (hgx : g x = true) :
    #{y ∈ c | g y = false} < #{y ∈ c | f y = false} := by
  refine card_lt_card ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rcases hc.total hy.1 hx with hyx | hxy
    · simpa [hfx] using Bool.le_iff_imp.1 (hf hyx)
    · simpa [hy.2] using Bool.le_iff_imp.1 (hg hxy) hgx
  · simpa [hgx] using (mem_filter.1 (h (mem_filter.2 ⟨hx, hfx⟩))).2

namespace Finset

/-- If every chain in `s` for a strict order `r` has at most `k` elements, the membership
indicator `w` extends to a sum `l + w + u = k` at every point. When `r x y` holds, `l`
increases by at least `w x` and `u` decreases by at least `w y`. -/
theorem exists_chain_weights {α : Type*} {r : α → α → Prop} [IsStrictOrder α r]
    {s : Finset α} [DecidablePred (· ∈ s)] {k : ℕ}
    (hs : ∀ t ⊆ s, IsChain r (t : Set α) → #t ≤ k) :
    ∃ l u : α → ℕ, (∀ x, l x + (if x ∈ s then 1 else 0) + u x = k) ∧
      ∀ x y, r x y → l x + (if x ∈ s then 1 else 0) ≤ l y ∧
        u y + (if y ∈ s then 1 else 0) ≤ u x := by
  let w (x : α) := if x ∈ s then 1 else 0
  classical
  let := partialOrderOfSO r
  let C (x : α) := s.powerset.filter fun t : Finset α ↦ IsChain r (t : Set α) ∧ ∀ z ∈ t, z < x
  choose t ht hm using fun x ↦ (C x).exists_max_image card ⟨∅, by simp [C]⟩
  have he (x : α) : ∃ a ⊆ s, IsChain r (a : Set α) ∧
      #a = #(t x) + w x ∧ ∀ z ∈ a, z ≤ x := by
    obtain ⟨hts, hc, hl⟩ := mem_filter.mp (ht x)
    have hsub := mem_powerset.mp hts
    by_cases hx : x ∈ s
    · refine ⟨insert x (t x), insert_subset hx hsub, ?_, ?_, ?_⟩
      · rw [coe_insert]
        exact hc.insert fun z hz _ ↦ Or.inr (hl z hz)
      · have hn : x ∉ t x := fun h ↦ (hl x h).false
        simp [hn, w, hx]
      · simpa using fun z hz ↦ (hl z hz).le
    · exact ⟨t x, hsub, hc, by simp [w, hx], fun z hz ↦ (hl z hz).le⟩
  have hb (x) : #(t x) + w x ≤ k := by
    obtain ⟨a, ha, hc, heq, -⟩ := he x
    exact heq ▸ hs a ha hc
  refine ⟨fun x ↦ #(t x), fun x ↦ k - (#(t x) + w x), fun x ↦ Nat.add_sub_of_le (hb x), ?_⟩
  intro x y hxy
  obtain ⟨a, ha, hc, heq, hl⟩ := he x
  have h := hm y a (mem_filter.mpr ⟨mem_powerset.mpr ha, hc,
    fun z hz ↦ (hl z hz).trans_lt hxy⟩)
  have := hb y
  dsimp only [w] at *
  omega

/-- A nonempty finite set that is a chain for a reflexive transitive relation `r` has an element
`a` with `r b a` for all of its elements `b`. -/
theorem exists_forall_of_isChain {α : Type*} {r : α → α → Prop} [Std.Refl r] [IsTrans α r]
    {s : Finset α} (hs : IsChain r (s : Set α)) (hne : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, r b a :=
  letI : LE α := ⟨r⟩
  (hs.exists_isGreatest s.finite_toSet hne).imp fun _ ha => ⟨ha.1, fun _ hb => ha.2 hb⟩

/-- On a nonempty finite set on which the values of `C` are pairwise comparable, some point has the
greatest value. -/
theorem exists_max_image_of_forall_comparable {α γ : Type*} [LE γ] [IsTrans γ (· ≤ ·)]
    [Std.Refl (· ≤ · : γ → γ → Prop)] (B : Finset α) (C : α → γ)
    (hC : ∀ a ∈ B, ∀ b ∈ B, C a ≤ C b ∨ C b ≤ C a) (hB : B.Nonempty) :
    ∃ t ∈ B, ∀ a ∈ B, C a ≤ C t := by
  have hchain : IsChain (· ≤ ·) (C '' (B : Set α)) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
    exact hC a ha b hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hgreat⟩ :=
    hchain.exists_isGreatest (B.finite_toSet.image C) ((coe_nonempty.mpr hB).image C)
  exact ⟨t, ht, fun a ha => hgreat ⟨a, ha, rfl⟩⟩

end Finset

namespace TauCeti

/-- A bounded order has as many maximal chains as its interval `[⊥, ⊤]`. -/
@[simp]
theorem natCard_flag_Icc_bot_top (α : Type*) [Preorder α] [BoundedOrder α] :
    Nat.card (Flag (Set.Icc (⊥ : α) ⊤)) = Nat.card (Flag α) :=
  Nat.card_congr <| Flag.map <| (Set.orderIsoOfEq _ _ Set.Icc_bot_top).trans OrderIso.Set.univ

open Finset

section ChainCount

variable (P : Type*) [LE P]

/-- The number of chains of `P` with `j` elements, counted as finite sets. Being a `Nat.card`, it
is `0` when there are infinitely many. -/
noncomputable def chainCount (j : ℕ) : ℕ :=
  Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ #C = j}

/-- `chainCount P j` is the `Nat.card` of the type of chains of `P` with `j` elements. -/
theorem chainCount_def (j : ℕ) :
    chainCount P j = Nat.card {C : Finset P // IsChain (· ≤ ·) (C : Set P) ∧ #C = j} := (rfl)

/-- The empty set is the only chain without elements. -/
@[simp]
theorem chainCount_zero : chainCount P 0 = 1 := by
  rw [chainCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨∅, by simp⟩, fun C => Subtype.ext (card_eq_zero.1 C.property.2)⟩

/-- The chains with one element are the elements of `P`. -/
@[simp]
theorem chainCount_one : chainCount P 1 = Nat.card P := by
  rw [chainCount_def]
  refine (Nat.card_eq_of_bijective (fun x : P => ⟨{x}, by simp⟩) ⟨fun x y h => ?_,
    fun C => ?_⟩).symm
  · simpa using h
  · obtain ⟨x, hx⟩ := card_eq_one.1 C.property.2
    exact ⟨x, Subtype.ext hx.symm⟩

/-- A finite order has no chain with more elements than the order. -/
theorem chainCount_eq_zero_of_card_lt [Finite P] {j : ℕ} (hj : Nat.card P < j) :
    chainCount P j = 0 := by
  rw [chainCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun C => hj.not_ge (C.property.2 ▸ C.val.card_le_natCard)⟩

variable {P} in
/-- Isomorphic orders have the same numbers of chains. -/
theorem _root_.OrderIso.chainCount_eq {Q : Type*} [LE Q] (e : P ≃o Q) (j : ℕ) :
    chainCount P j = chainCount Q j := by
  rw [chainCount_def, chainCount_def]
  refine Nat.card_congr (e.toEquiv.finsetCongr.subtypeEquiv fun C => ?_)
  rw [Equiv.finsetCongr_apply, coe_map, card_map]
  exact and_congr_left' IsChain.image_iso_iff.symm

end ChainCount

end TauCeti
