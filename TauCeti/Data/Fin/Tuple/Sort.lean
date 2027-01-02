/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Iterate
import TauCeti.Data.Fin.Tuple.Basic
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
weakly increasing wherever the first ones agree lists the pairs in lexicographic order.

## Main results

* `Tuple.ofFn_comp_sort`: the increasing rearrangement, as a list, is the merge sort of the list of
  entries.
* `Tuple.comp_sort_eq_comp_sort_of_range_eq`: injective tuples with the same set of entries have
  the same increasing rearrangement.
* `Tuple.val_sort_symm_apply`: the position of an entry `b k` that occurs only once in the
  increasing rearrangement of `b` is the number of entries below `b k`.
* `Tuple.comp_succAbove_comp_sort`: deleting an entry of a tuple commutes with the increasing
  rearrangement.
* `Tuple.sort_comp_perm`: permuting the positions of an injective tuple by `σ` composes the sorting
  permutation with `σ⁻¹`.
* `Tuple.sort_comp_swap`, `Tuple.sign_sort_comp_swap`: exchanging two adjacent entries with
  different values composes the sorting permutation with their transposition, so it changes the
  sign of the sorting permutation.
* `Tuple.isStable_sort_of_le`: if `v` is weakly increasing on each fibre of `u`, then the stable
  sort of `v` keeps the positions in each fibre of `u` in increasing order.
* `Tuple.monotone_toLex_sort`: if `u` is weakly increasing on each fibre of `v`, then the stable
  sort of `v` lists the pairs `(v k, u k)` in lexicographic order.
* `Tuple.monotone_sortReading`: following the sorting permutation for a fixed number of steps
  gives lexicographically ordered lists as the starting rank increases.
* `TauCeti.exists_equiv_antitone_apply_zero_eq`: a family indexed by a finite type can be listed in
  decreasing order starting at any prescribed index of a largest member.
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

/-- **Permuting the positions of an injective tuple** by `σ` composes its sorting permutation with
`σ⁻¹`. This fails for tuples with repeated entries: a constant tuple is sorted by the identity, for
every order of the positions. -/
theorem sort_comp_perm {b : Fin m → β} (hb : Function.Injective b) (σ : Equiv.Perm (Fin m)) :
    sort (b ∘ σ) = σ⁻¹ * sort b := by
  rw [← strictMono_comp_perm_iff_sort_eq (hb.comp σ.injective)]
  simpa [Function.comp_def] using strictMono_comp_sort hb

/-- Rearranging a tuple does not change its set of entries. -/
theorem range_comp_sort (b : Fin m → β) : Set.range (b ∘ sort b) = Set.range b :=
  (sort b).surjective.range_comp b

/-- The increasing rearrangement of a tuple, as a list, is the merge sort of its list of entries. -/
theorem ofFn_comp_sort (b : Fin m → β) :
    List.ofFn (b ∘ sort b) = (List.ofFn b).mergeSort (· ≤ ·) :=
  (((sort b).ofFn_comp_perm b).trans (List.mergeSort_perm _ _).symm).eq_of_sortedLE
    (monotone_sort b).sortedLE_ofFn List.sortedLE_mergeSort

/-- The `k`-th entry of the merge sort of a list is read off at the position where the stable sort
of its entries sends `k`. -/
theorem _root_.List.getElem_mergeSort (l : List β) (k : ℕ)
    (hk : k < (l.mergeSort (· ≤ ·)).length) :
    (l.mergeSort (· ≤ ·))[k] = l.get (sort l.get ⟨k, by simpa using hk⟩) := by
  have h := ofFn_comp_sort l.get
  rw [List.ofFn_get] at h
  simp [← h]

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

variable {α : Type*} {u : Fin m → α} {v : Fin m → β}

/-- If `v` is weakly increasing on each fibre of `u`, for instance if the pairs `(u k, v k)` are in
lexicographic order, then `Tuple.sort v`, which is stable for `v`, is also stable for `u`: it lists
the positions in each fibre of `u` in increasing order. -/
theorem isStable_sort_of_le (h : ∀ ⦃i j⦄, i ≤ j → u i = u j → v i ≤ v j) :
    IsStable u (sort v) := by
  intro i j hij huij
  by_contra hlt
  rw [not_le] at hlt
  -- Otherwise `h` forces `v (sort v j) ≤ v (sort v i)`, so the two values are equal, and
  -- stability of the sort contradicts `sort v j < sort v i`.
  exact hlt.not_ge (isStable_sort v hij (le_antisymm (monotone_sort v hij) (h hlt.le huij.symm)))

/-- If `u` is weakly increasing on each fibre of `v`, for instance if `u` is weakly increasing,
then the pairs `(v k, u k)`, rearranged by the stable sort `Tuple.sort v` of their first
coordinates, are in lexicographic order. -/
theorem monotone_toLex_sort [Preorder α] (h : ∀ ⦃i j⦄, i ≤ j → v i = v j → u i ≤ u j) :
    Monotone fun j => toLex (v (sort v j), u (sort v j)) := by
  intro i j hij
  rcases (monotone_sort v hij).lt_or_eq with hlt | heq
  · exact (Prod.Lex.toLex_lt_toLex.mpr (.inl hlt)).le
  · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, h (isStable_sort v hij heq) heq⟩)

end Stable

/-- The next `k` entries of `i` obtained by iterating the stable sorting permutation
from `x`, beginning at `sort i x`. -/
def sortReading (i : Fin m → β) (k : ℕ) (x : Fin m) : List β :=
  (List.iterate (sort i) x k).map (i ∘ sort i)

/-- A reading contains one entry per step, even when the permutation revisits a rank. -/
@[simp] theorem length_sortReading (i : Fin m → β) (k : ℕ) (x : Fin m) :
    (sortReading i k x).length = k := by
  rw [sortReading, List.length_map, List.length_iterate]

/-- Entry `j` is the letter visited on step `j + 1`. -/
@[simp] theorem getElem_sortReading (i : Fin m → β) (k : ℕ) (x : Fin m) (j : ℕ)
    (h : j < (sortReading i k x).length) :
    (sortReading i k x)[j] = i (sort i ((sort i ^ j) x)) := by
  simp only [sortReading, List.getElem_map, List.getElem_iterate, Function.comp_apply,
    Equiv.Perm.coe_pow]

/-- The reading as a list indexed by the steps of the permutation. -/
theorem sortReading_def (i : Fin m → β) (k : ℕ) (x : Fin m) :
    sortReading i k x = List.ofFn fun j : Fin k ↦ i (sort i ((sort i ^ (j : ℕ)) x)) := by
  apply List.ext_getElem <;> simp

/-- A reading contains exactly the entries visited in the first `k` steps. -/
@[simp] theorem mem_sortReading_iff {i : Fin m → β} {k : ℕ} {x : Fin m} {a : β} :
    a ∈ sortReading i k x ↔ ∃ j : Fin k, i (sort i ((sort i ^ (j : ℕ)) x)) = a := by
  rw [sortReading_def, List.mem_ofFn]

/-- Reading for zero steps gives the empty list. -/
@[simp] theorem sortReading_zero (i : Fin m → β) (x : Fin m) : sortReading i 0 x = [] := by
  simp [sortReading, List.iterate]

/-- After the first entry, reading continues from the next rank in the cycle. -/
@[simp] theorem sortReading_succ (i : Fin m → β) (k : ℕ) (x : Fin m) :
    sortReading i (k + 1) x = i (sort i x) :: sortReading i k (sort i x) := by
  simp [sortReading, List.iterate]

/-- If the last step returns to the starting rank, the last entry is its original letter. -/
theorem getLast_sortReading_of_pow_apply_eq_self (i : Fin m → β) {k : ℕ} {x : Fin m}
    (h : (sort i ^ (k + 1)) x = x) :
    (sortReading i (k + 1) x).getLast (by simp) = i x := by
  rw [pow_succ', Equiv.Perm.mul_apply] at h
  rw [List.getLast_eq_getElem, getElem_sortReading]
  simpa only [length_sortReading, Nat.add_sub_cancel] using congrArg i h

/-- For two strictly ordered ranks, either the first reading is smaller or the second
is a prefix of the first and the ranks are still strictly ordered at the end of the prefix. -/
theorem sortReading_lt_or_prefix (i : Fin m → β) (k l : ℕ)
    {x y : Fin m} (hxy : x < y) :
    sortReading i l x < sortReading i k y ∨
      sortReading i k y <+: sortReading i l x ∧ (sort i ^ k) x < (sort i ^ k) y := by
  induction k generalizing l x y with
  | zero => simp [hxy]
  | succ k ih =>
    obtain _ | l := l
    · simp
    rw [sortReading_succ, sortReading_succ, List.cons_lt_cons_iff]
    rcases (monotone_sort i hxy.le).lt_or_eq with h | h
    · exact .inl (.inl h)
    have hlt := (isStable_sort i hxy.le h).lt_of_ne ((sort i).injective.ne hxy.ne)
    rcases ih l hlt with h' | ⟨hp, ht⟩
    · exact .inl (.inr ⟨h, h'⟩)
    · exact .inr ⟨List.cons_prefix_cons.mpr ⟨h.symm, hp⟩, by simpa [pow_succ] using ht⟩

/-- The readings of a fixed length are in lexicographic order by starting rank. -/
theorem monotone_sortReading (i : Fin m → β) (k : ℕ) : Monotone (sortReading i k) := by
  refine monotone_iff_forall_lt.mpr fun x y h ↦ ?_
  rcases sortReading_lt_or_prefix i k k h with h' | ⟨hp, -⟩
  · exact h'.le
  · exact (hp.eq_of_length (by simp)).symm.le

/-- Dropping a prefix advances the starting rank by the same number of steps. -/
theorem drop_sortReading (i : Fin m → β) (k l : ℕ) (x : Fin m) :
    (sortReading i l x).drop k = sortReading i (l - k) ((sort i ^ k) x) := by
  rw [sortReading_def, ← Fin.ofFn_drop_eq_drop_ofFn, sortReading_def]
  apply congrArg List.ofFn
  funext j
  simp only [Nat.add_comm k j.val, pow_add, Equiv.Perm.mul_apply]

end Tuple

namespace TauCeti

/-- A family in a linear order indexed by a finite type with `n + 1` elements can be enumerated in
decreasing order starting at any index `e` at which it has its largest value. -/
theorem exists_equiv_antitone_apply_zero_eq {ι α : Type*} [Fintype ι] [LinearOrder α] {n : ℕ}
    (hn : Fintype.card ι = n + 1) (f : ι → α) {e : ι} (he : ∀ i, f i ≤ f e) :
    ∃ σ : Fin (n + 1) ≃ ι, Antitone (f ∘ σ) ∧ σ 0 = e := by
  classical
  let φ : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ : Fin (n + 1) ≃ ι := (Tuple.sortDesc (f ∘ φ)).trans φ
  have hσ : Antitone (f ∘ σ) := Tuple.antitone_sortDesc (f ∘ φ)
  have h0 : f (σ 0) = f e := (he _).antisymm (by simpa using hσ (Fin.zero_le (σ.symm e)))
  -- Exchanging the indices `σ 0` and `e`, at which `f` has the same value, does not change `f ∘ σ`.
  refine ⟨σ.trans (Equiv.swap (σ 0) e), ?_, by simp⟩
  convert hσ using 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h0]
  · rw [h2, h0]
  · rfl

end TauCeti
