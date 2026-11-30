/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.WellFounded

/-!
# Sorting permutations of a finite linear order

Exactly one permutation of a finite linear order sorts the values of an injective map to a linear
order (`Equiv.Perm.existsUnique_strictMono_comp`). It is obtained from the order isomorphism of
the domain with the range given by Mathlib's `Fintype.orderIsoFinOfCardEq`.

Under any order isomorphism `e : n ≃o Fin N`, the image of a down-closed finset `T : Finset n` is
the initial segment `{j : Fin N | j.val < #T}` (`Finset.image_orderIso_eq_filter_lt`). For an
injective ranking `o : ι → α` into a linear order, `Finset.filter_le_eq_insert_filter_lt` splits
`{l | o l ≤ o k}` as `insert k {l | o l < o k}`, and `Finset.filter_lt_eq_empty_or_exists_filter_le`
shows every strict initial segment `{l | o l < o k}` is empty or a closed initial segment.
-/

public section

namespace Equiv.Perm

/-- Exactly one permutation of a finite linear order `α` sorts the values of an injective map
`f : α → β` to a linear order, that is, makes `f ∘ p` strictly increasing. -/
theorem existsUnique_strictMono_comp {α β : Type*} [LinearOrder α] [Finite α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) : ∃! p : Perm α, StrictMono (f ∘ p) := by
  have := Fintype.ofFinite α
  classical
  -- The order isomorphism of `α` with the range of `f` gives the sorting permutation.
  let o : α ≃o Set.range f := (Fintype.orderIsoFinOfCardEq α rfl).symm.trans
    (Fintype.orderIsoFinOfCardEq (Set.range f) (Set.card_range_of_injective hf))
  let p : Perm α := o.toEquiv.trans (Equiv.ofInjective f hf).symm
  have hp : StrictMono (f ∘ p) := fun a b hab => by
    simpa [p, Equiv.apply_ofInjective_symm hf] using o.strictMono hab
  refine ⟨p, hp, fun q hq => Equiv.ext fun a => hf ?_⟩
  -- Two sorting permutations give strictly increasing maps with the same range.
  have hrange : Set.range (f ∘ q) = Set.range (f ∘ p) := by
    rw [Set.range_comp, Set.range_comp, q.range_eq_univ, p.range_eq_univ]
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hq hp).1 hrange) a

end Equiv.Perm

namespace Finset

/-- The image of a down-closed finset `T` under an order isomorphism `e : n ≃o Fin N` is the
initial segment `{j : Fin N | j.val < #T}`. -/
theorem image_orderIso_eq_filter_lt {n : Type*} [LinearOrder n] {N : ℕ}
    (T : Finset n) (e : n ≃o Fin N) (hT : ∀ a b : n, a ≤ b → b ∈ T → a ∈ T) :
    T.image e = Finset.univ.filter fun j : Fin N ↦ j.val < #T := by
  let p : Fin N → Prop := (· ∈ T.map e.toEquiv.toEmbedding)
  have hp : ∀ i j : Fin N, j ≤ i → p i → p j := fun i j hji hi ↦ by
    simp only [p, Finset.mem_map_equiv] at hi ⊢
    exact hT _ _ (e.symm.monotone hji) hi
  have hmap : T.image e = T.map e.toEquiv.toEmbedding :=
    (Finset.map_eq_image e.toEquiv.toEmbedding T).symm
  rw [hmap]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_map e.toEquiv.toEmbedding]
  have h := (Fin.lt_card_filter_univ_iff_apply_of_imp p hp (j := j)).symm
  simpa only [p, Finset.filter_mem_eq_inter, Finset.univ_inter] using h

/-- For an injective ranking `o : ι → α` into a linear order, the closed initial segment
`{l | o l ≤ o k}` is `insert k` on the strict initial segment `{l | o l < o k}`. -/
theorem filter_le_eq_insert_filter_lt {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    {o : ι → α} (ho : Function.Injective o) (k : ι) :
    Finset.univ.filter (fun l ↦ o l ≤ o k) = insert k (Finset.univ.filter fun l ↦ o l < o k) := by
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq, ho.eq_iff, or_comm]

/-- In a finite type with a ranking `o : ι → α` into a linear order, every strict initial segment
`{l | o l < o k}` is either empty or equals a closed initial segment `{l | o l ≤ o m}` for some
`m : ι`. -/
theorem filter_lt_eq_empty_or_exists_filter_le {ι α : Type*} [Fintype ι] [LinearOrder α]
    (o : ι → α) (k : ι) :
    Finset.univ.filter (fun l ↦ o l < o k) = ∅ ∨
      ∃ m : ι, Finset.univ.filter (fun l ↦ o l < o k) =
        Finset.univ.filter (fun l ↦ o l ≤ o m) := by
  rcases (Finset.univ.filter (fun l ↦ o l < o k)).eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ o hne
    refine Or.inr ⟨m, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hl ↦ hmax l (mem_filter.mpr ⟨mem_univ l, hl⟩),
      fun hl ↦ hl.trans_lt (mem_filter.mp hm).2⟩

end Finset
