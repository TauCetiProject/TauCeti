/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Update
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Set.Fin

/-!
# Evaluating a function updated on a finite set

Mathlib's `Function.updateFinset x s y` replaces the values of `x` on the finite set `s` by those
of `y`. This file evaluates it at a single index: inside `s` it takes the value of `y`
(`Function.updateFinset_apply_of_mem`), and outside `s` the value of `x`
(`Function.updateFinset_apply_of_notMem`). A function `z` agreeing with `x` off `s` is the update
of `x` on `s` by its own restriction to `s` (`Function.updateFinset_restrict_of_eqOn_compl`), and
two functions agreeing off `s` have the same updates on `s`
(`Function.updateFinset_eq_of_eqOn_compl`).
Updating commutes with pointwise suprema and infima and preserves pointwise inequalities
(`Function.updateFinset_sup`, `Function.updateFinset_inf`, `Function.updateFinset_mono`).
Updating a point of a pi-type closed interval by values in the coordinate intervals stays in the
interval (`Function.updateFinset_mem_Icc`). If the codomains over a finite set `s` are finite, the
dependent functions agreeing with a given one off `s` form a finite set, the range of the updates
(`Finset.finite_setOf_forall_notMem_eq`), which only depends on the given function off `s`
(`Finset.setOf_forall_notMem_eq_congr`), and sums over this set are sums over the values placed
in `s` (`Finset.sum_toFinset_setOf_forall_notMem_eq`). Such a sum over `insert i s` splits off a sum
over the value at `i` (`Finset.sum_toFinset_setOf_forall_notMem_eq_insert`), and the number of these
functions is the product of the sizes of the codomains over `s`
(`Finset.card_toFinset_setOf_forall_notMem_eq`). Without finiteness assumptions, the extended
cardinality in `ℕ∞` is the product over `s` of `ENat.card` of the codomains
(`Finset.encard_setOf_forall_notMem_eq`, and `Set.encard_setOf_fin_forall_notMem_eq` for
length-`n` tuples). Updating `s.piecewise f g`
at an index outside `s` by its own value changes nothing (`Finset.update_piecewise_self_of_notMem`).
Changing the value at `i` from `c` to `d` maps the functions with value `c` at `i` bijectively
onto those with value `d` at `i` (`Finset.prod_filter_apply_eq_update`).
Updating a function at `i` to a nonzero value removes `i` from its zeros in a finset `s` and leaves
the other zeros unchanged (`Finset.filter_update_eq_zero`), the finset form of Mathlib's
`Function.support_update_of_ne_zero`.
Updating `f` at a member `i` of `s` changes the multiset of its values on `s` by trading the old
value at `i` for the new one (`Finset.val_map_update_of_mem`).
Over a finite index type, a map on dependent functions that does not change under an update at
one index is constant (`Function.apply_eq_apply_of_forall_update_eq`). More generally, a map takes
the same value at `x` and `z` when, at each index `i`, updating any function there to `x i` or to
`z i` gives the same value (`Function.apply_eq_apply_of_forall_update_eq_update`).
-/

public section

namespace Function

section Apply

variable {ι : Type*} {π : ι → Sort*} [DecidableEq ι] {x : ∀ i, π i} {s : Finset ι}
  {y : ∀ i : s, π i} {i : ι}

/-- Inside `s`, a function updated on `s` takes the new value. -/
@[simp]
theorem updateFinset_apply_of_mem (hi : i ∈ s) : updateFinset x s y i = y ⟨i, hi⟩ :=
  by simp [updateFinset_def, hi]

/-- Outside `s`, a function updated on `s` keeps its old value. -/
@[simp]
theorem updateFinset_apply_of_notMem (hi : i ∉ s) : updateFinset x s y i = x i :=
  by simp [updateFinset_def, hi]

/-- Updating a function in a pi-type closed interval `Set.Icc lo hi` on a finite set `s` by values
lying in the corresponding coordinate intervals keeps it in `Set.Icc lo hi`. -/
theorem updateFinset_mem_Icc {π : ι → Type*} [∀ i, Preorder (π i)] {lo hi x : ∀ i, π i}
    {y : ∀ i : s, π i} (hx : x ∈ Set.Icc lo hi) (hy : ∀ i : s, y i ∈ Set.Icc (lo i) (hi i)) :
    updateFinset x s y ∈ Set.Icc lo hi := by
  have hcoord (i : ι) : updateFinset x s y i ∈ Set.Icc (lo i) (hi i) := by
    by_cases hi : i ∈ s
    · rw [updateFinset_apply_of_mem hi]
      exact hy ⟨i, hi⟩
    · rw [updateFinset_apply_of_notMem hi]
      exact ⟨hx.1 i, hx.2 i⟩
  exact ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩

end Apply

variable {I : Type*} {π : I → Type*} [DecidableEq I] (Λ : Finset I)

/-- Updating on a finite set commutes with pointwise suprema. -/
theorem updateFinset_sup [∀ i, SemilatticeSup (π i)]
    (ω η : ∀ i, π i) (a b : ∀ i : Λ, π i) :
    updateFinset (ω ⊔ η) Λ (a ⊔ b) = updateFinset ω Λ a ⊔ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set commutes with pointwise infima. -/
theorem updateFinset_inf [∀ i, SemilatticeInf (π i)]
    (ω η : ∀ i, π i) (a b : ∀ i : Λ, π i) :
    updateFinset (ω ⊓ η) Λ (a ⊓ b) = updateFinset ω Λ a ⊓ updateFinset η Λ b := by
  ext i
  by_cases hi : i ∈ Λ <;> simp [updateFinset, hi]

/-- Updating on a finite set is monotone in the function and in the new values. -/
theorem updateFinset_mono [∀ i, Preorder (π i)]
    {ω η : ∀ i, π i} {a b : ∀ i : Λ, π i} (hω : ω ≤ η) (hab : a ≤ b) :
    updateFinset ω Λ a ≤ updateFinset η Λ b := by
  intro i
  by_cases hi : i ∈ Λ
  · simpa [updateFinset, hi] using hab ⟨i, hi⟩
  · simpa [updateFinset, hi] using hω i

variable {ι : Type*} {π : ι → Type*} [DecidableEq ι] {x z : ∀ i, π i} {s : Finset ι}

/-- A function `z` agreeing with `x` off `s` is the update of `x` on `s` by the restriction of `z`
to `s`. Mathlib's `Function.updateFinset_restrict` is the case `z = x`. -/
theorem updateFinset_restrict_of_eqOn_compl (h : ∀ i ∉ s, z i = x i) :
    updateFinset x s (s.restrict z) = z := by
  ext i
  by_cases hi : i ∈ s
  · rw [updateFinset_apply_of_mem hi, Finset.restrict_def]
  · rw [updateFinset_apply_of_notMem hi, h i hi]

/-- The update of `x` on `s` does not see the values of `x` in `s`: two functions agreeing off `s`
have the same updates on `s`. -/
theorem updateFinset_eq_of_eqOn_compl (h : ∀ i ∉ s, x i = z i) :
    updateFinset x s = updateFinset z s := by
  ext y i
  by_cases hi : i ∈ s
  · rw [updateFinset_apply_of_mem hi, updateFinset_apply_of_mem hi]
  · rw [updateFinset_apply_of_notMem hi, updateFinset_apply_of_notMem hi, h i hi]

/-- On dependent functions with a finite domain, a map `F` takes the same value at `x` and `z` when,
at each point `i`, setting the value of any function at `i` to `x i` or to `z i` gives the same
value of `F`. -/
theorem apply_eq_apply_of_forall_update_eq_update [Finite ι] {γ : Sort*} {F : (∀ i, π i) → γ}
    (h : ∀ w i, F (update w i (x i)) = F (update w i (z i))) : F x = F z := by
  cases nonempty_fintype ι
  -- Change the coordinates of `x` to those of `z` one index at a time.
  have hs (s : Finset ι) : F (s.piecewise z x) = F x := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i s hi ih =>
      rw [Finset.piecewise_insert, ← h, Finset.update_piecewise_of_notMem _ _ _ hi, update_eq_self,
        ih]
  rw [← hs Finset.univ, Finset.piecewise_univ]

/-- On dependent functions with a finite domain, a map `F` whose value does not change under an
update at one point takes the same value at any two functions `x` and `z`. -/
theorem apply_eq_apply_of_forall_update_eq [Finite ι] {γ : Sort*} {F : (∀ i, π i) → γ}
    (h : ∀ x i y, F (update x i y) = F x) (x z : ∀ i, π i) : F x = F z :=
  apply_eq_apply_of_forall_update_eq_update fun w i ↦ by rw [h, h]

end Function

namespace Finset

variable {ι α : Type*} {π : ι → Type*}

/-- The set of functions agreeing with `ω` off `s` only depends on `ω` off `s`. -/
theorem setOf_forall_notMem_eq_congr {s : Finset ι} {ω η : ∀ i, π i}
    (h : ∀ i ∉ s, ω i = η i) :
    {x : ∀ i, π i | ∀ i ∉ s, x i = ω i} = {x | ∀ i ∉ s, x i = η i} := by
  ext x
  exact forall₂_congr fun i hi ↦ by rw [h i hi]

/-- Updating `s.piecewise f g` at an index `i ∉ s` by its own value `g i` changes nothing. -/
@[simp]
theorem update_piecewise_self_of_notMem {π : ι → Sort*} [DecidableEq ι] (s : Finset ι)
    [∀ j, Decidable (j ∈ s)] (f g : ∀ j, π j) {i : ι} (hi : i ∉ s) :
    Function.update (s.piecewise f g) i (g i) = s.piecewise f g := by
  rw [s.update_piecewise_of_notMem f g hi, Function.update_eq_self]

/-- Over a finite pi type, `∏ x with x i = c, f (update x i d) = ∏ x with x i = d, f x`: the map
`Function.update · i d` is a bijection from the functions with `x i = c` onto those with
`x i = d`. -/
@[to_additive /-- Over a finite pi type,
`∑ x with x i = c, f (update x i d) = ∑ x with x i = d, f x`: the map `Function.update · i d` is
a bijection from the functions with `x i = c` onto those with `x i = d`. -/]
theorem prod_filter_apply_eq_update {π : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (π j)] [∀ j, DecidableEq (π j)] {M : Type*} [CommMonoid M]
    (f : (∀ j, π j) → M) (i : ι) (c d : π i) :
    ∏ x with x i = c, f (Function.update x i d) = ∏ x with x i = d, f x := by
  refine prod_nbij' (Function.update · i d) (Function.update · i c) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    rw [mem_filter] at hx
    rw [Function.update_idem, ← hx.2, Function.update_eq_self]
  · intro x hx
    rw [mem_filter] at hx
    rw [Function.update_idem, ← hx.2, Function.update_eq_self]

/-- Updating a function `f` at `i` to a nonzero value removes `i` from its zeros in `s`. -/
theorem filter_update_eq_zero {M : Type*} [DecidableEq ι] [Zero M] [DecidableEq M] (s : Finset ι)
    (f : ι → M) (i : ι) {a : M} (ha : a ≠ 0) :
    {j ∈ s | Function.update f i a j = 0} = {j ∈ s | f j = 0}.erase i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [ha]
  · simp [hj]

/-- If `i ∈ s`, the multiset of values on `s` after updating `f` at `i` consists of the values
on `s.erase i` together with one copy of the new value. -/
theorem val_map_update_of_mem [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (f : ι → α) (a : α) :
    s.val.map (Function.update f i a) = (s.erase i).val.map f + {a} := by
  rw [Multiset.add_comm, Multiset.singleton_add]
  refine (Multiset.map_eq_cons _ _ _ _).mp ⟨i, mem_val.mpr hi, Function.update_self .., ?_⟩
  exact Multiset.map_congr (erase_val _ _).symm fun j hj ↦
    Function.update_of_ne (mem_erase.mp (mem_val.mp hj)).1 _ _

/-- If the codomains over a finite set `s` are finite, the dependent functions agreeing with `ω` off
`s` form a finite set: each of them is the update of `ω` on `s` by its own restriction to `s`. -/
theorem finite_setOf_forall_notMem_eq (s : Finset ι) [∀ i : s, Finite (π i)] (ω : ∀ i, π i) :
    {x : ∀ i, π i | ∀ i ∉ s, x i = ω i}.Finite := by
  classical
  exact (Set.finite_range (Function.updateFinset ω s)).subset fun x hx ↦
    ⟨s.restrict x, Function.updateFinset_restrict_of_eqOn_compl hx⟩

/-- A sum over the functions agreeing with `ω` off a finite set `s` is a sum over the values
`y : ∀ i : s, π i` placed in `s`, through the update `Function.updateFinset ω s y`. -/
theorem sum_toFinset_setOf_forall_notMem_eq [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (s : Finset ι) [∀ i : s, Fintype (π i)] (ω : ∀ i, π i) (f : (∀ i, π i) → M) :
    ∑ x ∈ (s.finite_setOf_forall_notMem_eq ω).toFinset, f x =
      ∑ y : ∀ i : s, π i, f (Function.updateFinset ω s y) := by
  symm
  refine sum_nbij' (fun y ↦ Function.updateFinset ω s y) (fun x ↦ s.restrict x) ?_ ?_ ?_ ?_
    fun _ _ ↦ rfl
  · exact fun y _ ↦ (Set.Finite.mem_toFinset _).2 fun i hi ↦
      Function.updateFinset_apply_of_notMem hi
  · exact fun _ _ ↦ mem_univ _
  · exact fun y _ ↦ Function.restrict_updateFinset ω y
  · exact fun x hx ↦
      Function.updateFinset_restrict_of_eqOn_compl ((Set.Finite.mem_toFinset _).1 hx)

/-- For `i ∉ s`, a sum over the functions agreeing with `ω` off `insert i s` is a sum over the
functions agreeing with `ω` off `s` and over the value placed at `i`. The functions agreeing with
`ω` off `s` are finite in number as they also agree with it off `insert i s`. -/
theorem sum_toFinset_setOf_forall_notMem_eq_insert [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    {s : Finset ι} {i : ι} [∀ j : (insert i s : Finset ι), Finite (π j)] [Fintype (π i)]
    (hi : i ∉ s) (ω : ∀ j, π j) (f : (∀ j, π j) → M) :
    ∑ x ∈ ((insert i s).finite_setOf_forall_notMem_eq ω).toFinset, f x =
      ∑ x ∈ (((insert i s).finite_setOf_forall_notMem_eq ω).subset
          fun _ hx j hj ↦ hx j (mt mem_insert_of_mem hj) :
          {x : ∀ j, π j | ∀ j ∉ s, x j = ω j}.Finite).toFinset,
        ∑ y : π i, f (Function.update x i y) := by
  rw [← sum_product']
  -- Reset the value at `i` to `ω i` and record it; the inverse map puts it back.
  refine sum_nbij' (fun x ↦ (Function.update x i (ω i), x i)) (fun p ↦ Function.update p.1 i p.2)
    (fun x hx ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ by simp) (fun p hp ↦ ?_) fun x _ ↦ by simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_insert, not_or, mem_product,
      mem_univ, and_true] at hx ⊢
    intro j hj
    obtain rfl | hne := eq_or_ne j i
    · simp
    · rw [Function.update_of_ne hne, hx j ⟨hne, hj⟩]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_insert, not_or, mem_product,
      mem_univ, and_true] at hp ⊢
    intro j hj
    rw [Function.update_of_ne hj.1, hp j hj.2]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_product, mem_univ, and_true] at hp
    ext1
    · simp [← hp i hi]
    · simp

/-- The number of functions agreeing with `ω` off a finite set `s` is the product over `s` of the
numbers of elements of the codomains. -/
theorem card_toFinset_setOf_forall_notMem_eq (s : Finset ι) [∀ i : s, Fintype (π i)]
    (ω : ∀ i, π i) :
    (s.finite_setOf_forall_notMem_eq ω).toFinset.card = ∏ i : s, Fintype.card (π i) := by
  classical
  rw [card_eq_sum_ones, sum_toFinset_setOf_forall_notMem_eq, ← card_eq_sum_ones, card_univ,
    Fintype.card_pi]

/-- The extended cardinality of the set of functions agreeing with `ω` off a finite set `s` is
the product over `s` of the extended cardinalities of the codomains. -/
theorem encard_setOf_forall_notMem_eq (s : Finset ι) (ω : ∀ i, π i) :
    ({x : ∀ i, π i | ∀ i ∉ s, x i = ω i}).encard = ∏ i ∈ s, ENat.card (π i) := by
  classical
  have hrange : Set.range (Function.updateFinset ω s) =
      {x : ∀ i, π i | ∀ i ∉ s, x i = ω i} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨s.restrict x, Function.updateFinset_restrict_of_eqOn_compl hx⟩⟩
    rintro ⟨y, rfl⟩ i hi
    exact Function.updateFinset_apply_of_notMem hi
  have hinj : Function.Injective (Function.updateFinset ω s) :=
    Function.LeftInverse.injective (Function.restrict_updateFinset ω)
  rw [← hrange, hinj.encard_range, ← Set.encard_univ, ← Set.pi_univ (Set.univ : Set s),
    Set.encard_pi_eq_prod_encard]
  simp only [Set.encard_univ]
  exact Finset.prod_coe_sort s fun i ↦ ENat.card (π i)

end Finset

namespace Set

/-- The extended cardinality of the set of length-`n` tuples in `α` agreeing with `ω` at all
indices outside `S : Set ℕ` is `ENat.card α ^ (S ∩ Set.Iio n).ncard`. -/
theorem encard_setOf_fin_forall_notMem_eq {α : Type*} (S : Set ℕ) (n : ℕ)
    (ω : Fin n → α) :
    ({p : Fin n → α | ∀ i : Fin n, (i : ℕ) ∉ S → p i = ω i}).encard =
      ENat.card α ^ (S ∩ Set.Iio n).ncard := by
  classical
  let s : Finset (Fin n) := (Fin.val ⁻¹' S : Set (Fin n)).toFinset
  have hset : {p : Fin n → α | ∀ i : Fin n, (i : ℕ) ∉ S → p i = ω i} =
      {p : Fin n → α | ∀ i ∉ s, p i = ω i} := by
    ext p
    simp [s]
  have hcard : s.card = (S ∩ Set.Iio n).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset,
      ← Set.ncard_image_of_injective _ Fin.val_injective,
      Set.image_preimage_eq_inter_range, Fin.range_val]
  rw [hset, s.encard_setOf_forall_notMem_eq ω, Finset.prod_const, hcard]

end Set
