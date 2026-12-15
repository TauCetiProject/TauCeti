/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Finset.Sort
import TauCeti.Data.Set.Finite
import TauCeti.Order.Monotone.FiberCard

/-!
# Sorted tuples

For an injective tuple `b` in a linear order, the increasing rearrangement `b ∘ Tuple.sort b` is
the increasing enumeration of the set of entries of `b`, so it only depends on that set. The entry
`b k` sits at position `(Tuple.sort b).symm k`, the number of entries below `b k`. For every tuple,
deleting the entry at `k` from `b` deletes the entry at that position from the rearrangement.
Since `Tuple.sort` is stable, sorting the first coordinates of pairs whose second coordinates are
weakly increasing lists the pairs in lexicographic order.

## Main results

* `Tuple.comp_sort_eq_comp_sort_of_range_eq`: injective tuples with the same set of entries have
  the same increasing rearrangement.
* `Tuple.val_sort_symm_apply`: the position of an entry `b k` that occurs only once in the
  increasing rearrangement of `b` is the number of entries below `b k`.
* `Tuple.comp_succAbove_comp_sort`: deleting an entry of a tuple commutes with the increasing
  rearrangement.
* `Tuple.sort_comp_swap`, `Tuple.sign_sort_comp_swap`: exchanging two adjacent entries with
  different values composes the sorting permutation with their transposition, so it changes the
  sign of the sorting permutation.
* `Tuple.pairwise_ofFn_sort`: for pairs `(u k, v k)` in lexicographic order, the stable sort of the
  second coordinates keeps positions with equal first coordinates in increasing order.
* `Tuple.monotone_toLex_sort`: for a weakly increasing `u`, the stable sort of `v` lists the pairs
  `(v k, u k)` in lexicographic order.
-/

public section

open Finset

namespace Tuple

variable {β : Type*} [LinearOrder β] {m : ℕ}

/-- The increasing rearrangement of an injective tuple is strictly increasing. -/
theorem strictMono_comp_sort {b : Fin m → β} (hb : Function.Injective b) :
    StrictMono (b ∘ sort b) :=
  (monotone_sort b).strictMono_of_injective (hb.comp (sort b).injective)

/-- For an injective tuple, the ranks of two entries compare in the same order as their values. -/
theorem sort_symm_lt_sort_symm_iff {b : Fin m → β} (hb : Function.Injective b) (i j : Fin m) :
    (sort b).symm i < (sort b).symm j ↔ b i < b j := by
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    ((strictMono_comp_sort hb).lt_iff_lt
      (a := (sort b).symm i) (b := (sort b).symm j)).symm

/-- For a tuple with distinct entries, a permutation gives a strictly increasing rearrangement
exactly when it is the sorting permutation. -/
theorem strictMono_comp_perm_iff_sort_eq {b : Fin m → β} (hb : Function.Injective b)
    (σ : Equiv.Perm (Fin m)) : StrictMono (b ∘ σ) ↔ sort b = σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ strictMono_comp_sort hb⟩
  have heq := unique_monotone (monotone_sort b) h.monotone
  exact DFunLike.ext _ _ fun i ↦ hb (congrFun heq i)

/-- Rearranging a tuple does not change its set of entries. -/
theorem range_comp_sort (b : Fin m → β) : Set.range (b ∘ sort b) = Set.range b :=
  (sort b).surjective.range_comp b

/-- The increasing rearrangement of an injective tuple only depends on its set of entries. -/
theorem comp_sort_eq_comp_sort_of_range_eq {b b' : Fin m → β} (hb : Function.Injective b)
    (h : Set.range b = Set.range b') : b ∘ sort b = b' ∘ sort b' := by
  have hb' : Function.Injective b' := hb.of_range_eq h
  exact ((strictMono_comp_sort hb).range_inj_of_wellFoundedLT (strictMono_comp_sort hb')).1 <| by
    rw [range_comp_sort, range_comp_sort, h]

/-- The increasing rearrangement of an injective tuple is the increasing enumeration of its set of
entries. -/
theorem comp_sort_eq_orderEmbOfFin {b : Fin m → β} (hb : Function.Injective b) :
    b ∘ sort b = (univ.image b).orderEmbOfFin (by rw [card_image_of_injective _ hb, card_fin]) :=
  orderEmbOfFin_unique _ (fun _ ↦ mem_image_of_mem _ (mem_univ _)) (strictMono_comp_sort hb)

/-- The position of an entry `b k` that occurs only once in a tuple `b`, for instance an entry of
an injective tuple, in the increasing rearrangement of `b` is the number of entries smaller than
`b k`. -/
theorem val_sort_symm_apply {b : Fin m → β} {k : Fin m} (hk : ∀ i, b i = b k → i = k) :
    ((sort b).symm k : ℕ) = #{i | b i < b k} := by
  set p := (sort b).symm k
  have hp : sort b p = k := (sort b).apply_symm_apply k
  -- The increasing rearrangement puts the entries below `b k` exactly at the positions before `p`.
  have hlt (q : Fin m) : b (sort b q) < b k ↔ q < p := by
    refine ⟨fun h ↦ lt_of_not_ge fun hpq ↦ h.not_ge ?_, fun hqp ↦ ?_⟩
    · simpa [hp] using monotone_sort b hpq
    · refine lt_of_le_of_ne (by simpa [hp] using monotone_sort b hqp.le) fun h ↦ hqp.ne ?_
      exact (sort b).injective ((hk _ h).trans hp.symm)
  rw [← Fin.card_Iio p]
  exact card_equiv (sort b) fun q ↦ by simp [hlt]

/-- Deleting the entry at `k` from a tuple `b` deletes the entry at `(sort b).symm k` from its
increasing rearrangement. -/
theorem comp_succAbove_comp_sort {n : ℕ} {b : Fin (n + 1) → β} (k : Fin (n + 1)) :
    (b ∘ k.succAbove) ∘ sort (b ∘ k.succAbove) = (b ∘ sort b) ∘ ((sort b).symm k).succAbove := by
  refine Monotone.eq_of_card_filter_eq (monotone_sort _)
    ((monotone_sort b).comp (Fin.strictMono_succAbove _).monotone) fun a ↦ ?_
  have h1 := Fin.sum_univ_succAbove (fun x ↦ if b (sort b x) = a then 1 else 0 : Fin (n + 1) → ℕ)
    ((sort b).symm k)
  have h2 := Fin.sum_univ_succAbove (fun y ↦ if b y = a then 1 else 0 : Fin (n + 1) → ℕ) k
  have h3 := Equiv.sum_comp (sort b) (fun y ↦ if b y = a then 1 else 0 : Fin (n + 1) → ℕ)
  have h4 := Equiv.sum_comp (sort (b ∘ k.succAbove))
    (fun i : Fin n ↦ if b (k.succAbove i) = a then 1 else 0 : Fin n → ℕ)
  simp only [Equiv.apply_symm_apply, Function.comp_apply] at h1 h4 ⊢
  simp only [card_filter]
  -- Both sides count the occurrences of `a` among the entries of `b` other than the one at `k`:
  -- `h2` and `h3` reindex the total count along `sort b`, `h1` splits off the position
  -- `(sort b).symm k` from it, and `h4` reindexes the left-hand side along
  -- `sort (b ∘ k.succAbove)`.
  omega

/-- Exchanging two adjacent entries of different values of a tuple composes its sorting
permutation with the transposition of their positions. -/
theorem sort_comp_swap {b : Fin m → β} {i j : Fin m} (hij : (j : ℕ) = i + 1) (hb : b i ≠ b j) :
    sort (b ∘ Equiv.swap i j) = Equiv.swap i j * sort b := by
  refine (eq_sort_iff.mpr ⟨?_, fun x y hxy hxy' ↦ ?_⟩).symm
  · convert monotone_sort b using 1
    ext x
    simp
  · simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_self] at hxy' ⊢
    have hle := isStable_sort b hxy hxy'
    -- The transposition of adjacent positions preserves the order of every other pair; the pair
    -- `i < j` itself carries different values, so it cannot occur here.
    have hne : ¬(sort b x = i ∧ sort b y = j) := fun h ↦ hb (by rw [← h.1, ← h.2, hxy'])
    rw [Fin.le_iff_val_le_val] at hle ⊢
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.ext_iff] at hne ⊢
    split_ifs <;> omega

/-- Exchanging two adjacent entries of different values of a tuple changes the sign of its
sorting permutation. -/
theorem sign_sort_comp_swap {b : Fin m → β} {i j : Fin m} (hij : (j : ℕ) = i + 1)
    (hb : b i ≠ b j) :
    Equiv.Perm.sign (sort (b ∘ Equiv.swap i j)) = -Equiv.Perm.sign (sort b) := by
  rw [sort_comp_swap hij hb, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap
    (fun h ↦ by simp [h] at hij), neg_one_mul]

section Stable

open List

/-- The word of the inverse of the stable sort `Tuple.sort v` lists the letters with equal values
under the increasing rearrangement `v ∘ Tuple.sort v` in increasing order. -/
theorem pairwise_ofFn_inv_sort (v : Fin m → β) :
    (ofFn ⇑(sort v)⁻¹).Pairwise fun a b => v (sort v a) = v (sort v b) → a ≤ b := by
  rw [pairwise_ofFn]
  intro i j hij hfij
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hfij
  exact ((isStable_iff v _).mp (isStable_sort v) hfij).mp hij.le

variable {α : Type*} [Preorder α] {u : Fin m → α} {v : Fin m → β}

/-- If the pairs `(u k, v k)` are in lexicographic order, then the stable sort `Tuple.sort v` of
the second coordinates lists positions with equal first coordinates in increasing order. -/
theorem pairwise_ofFn_sort (hlex : Monotone fun k => toLex (u k, v k)) :
    (ofFn ⇑(sort v)).Pairwise fun a b => u a = u b → a ≤ b := by
  rw [pairwise_ofFn]
  intro i j hij huij
  by_contra hlt
  rw [not_le] at hlt
  -- Otherwise the lexicographic order of the pairs forces `v (sort v j) ≤ v (sort v i)`, so the
  -- two values are equal, and stability of the sort contradicts `sort v j < sort v i`.
  have hvle : v (sort v j) ≤ v (sort v i) :=
    ((Prod.Lex.toLex_le_toLex.mp (hlex hlt.le)).resolve_left (huij ▸ lt_irrefl _)).2
  exact hlt.not_ge (isStable_sort v hij.le (le_antisymm (monotone_sort v hij.le) hvle))

/-- If `u` is weakly increasing, then the pairs `(v k, u k)`, rearranged by the stable sort
`Tuple.sort v` of their first coordinates, are in lexicographic order. -/
theorem monotone_toLex_sort (hu : Monotone u) (v : Fin m → β) :
    Monotone fun j => toLex (v (sort v j), u (sort v j)) := by
  intro i j hij
  rcases (monotone_sort v hij).lt_or_eq with hlt | heq
  · exact (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt)).le
  · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, hu (isStable_sort v hij heq)⟩)

end Stable

end Tuple
