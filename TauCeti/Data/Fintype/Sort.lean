/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import TauCeti.Order.Monotone.FiberCard
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.WellFounded

/-!
# Sorting permutations of a finite linear order

Exactly one permutation of a finite linear order sorts the values of an injective map to a linear
order (`Equiv.Perm.existsUnique_strictMono_comp`). It is obtained from the order isomorphism of
the domain with the range given by Mathlib's `Fintype.orderIsoFinOfCardEq`.

Under any order isomorphism `e : n ≃o Fin N`, the image of a down-closed finset `T : Finset n` is
the initial segment `{j : Fin N | j.val < #T}` (`Finset.image_orderIso_eq_filter_lt`).

Given prescribed fiber sizes `m : ι → ℕ` summing to `Fintype.card n` and any score function
`e : n → α` into a linear order, there exists a map `b : n → ι` with `Monovary e b` and fiber
cardinalities `m` (`Fintype.exists_monovary_card_fiber`).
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

end Finset

namespace Fintype

open scoped BigOperators

/-- For any function `e : n → α` from a finite type into a linear order `α`, and prescribed fiber
sizes `m : ι → ℕ` summing to `Fintype.card n`, there exists a map `b : n → ι` with `Monovary e b`
whose fiber over each `a : ι` has cardinality `m a`. -/
theorem exists_monovary_card_fiber {n α ι : Type*} [Fintype n] [LinearOrder α]
    [Fintype ι] [LinearOrder ι] (e : n → α) {m : ι → ℕ}
    (hm : ∑ a : ι, m a = Fintype.card n) :
    ∃ b : n → ι, Monovary e b ∧ ∀ a : ι, Fintype.card {i : n // b i = a} = m a := by
  let f : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) ≃ n := (Tuple.sort (e ∘ f)).trans f
  have hg : Monotone (e ∘ g) := Tuple.monotone_sort (e ∘ f)
  obtain ⟨b₀, hb₀, hcard⟩ :=
    (TauCeti.existsUnique_monotone_card_fiber (ι := Fin (Fintype.card n))
      (by simpa using hm)).exists
  refine ⟨b₀ ∘ g.symm, ?_, fun a ↦ ?_⟩
  · simpa [Function.comp_def] using (hg.monovary hb₀).comp_right g.symm
  · exact (Fintype.card_congr (Equiv.subtypeEquiv g.symm fun _ ↦ Iff.rfl)).trans
      ((Fintype.card_subtype _).trans (hcard a))

end Fintype
