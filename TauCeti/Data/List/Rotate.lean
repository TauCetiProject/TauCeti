/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.List.Flatten
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Transporting list rotations

This file records how list rotations act on their finite index types and interact with filtering,
with powers of words and with prefix products, and how the permutation formed by a list interacts
with mapping by an injective function.

These lemmas transport a cyclic order, and the successor permutation it induces, across a
renaming of indices. They are needed when comparing a combinatorial construction built from a
list with the same construction built from a cyclic rotation of that list: filtering both lists
by the same predicate gives cyclically rotated sublists, which therefore form the same
permutation, and renaming the entries by an equivalence conjugates that permutation. For
example, `TauCeti.KnotTheory.BraidWord.Cyclic` uses them to identify the closures of cyclically
rotated braid words. Separately, rotating a power of a word gives a power of the rotated word:
in the combinatorics of words of Lyndon and Schützenberger, a cyclic conjugate of a power is used
throughout as a power of a cyclic conjugate. Consequently a power of a cyclic conjugate of a word
is a factor of a power of the word, and a word is a power `uⁿ`, `n ≥ 2`, of a word exactly when
its cyclic conjugates are. Finally, the prefix sums (and products) of a rotated list are computed
from those of the original list, as needed when a construction indexed by the prefix sums of a
cycle of digits is compared with the same construction for a rotated cycle.

## Main results

* `List.rotateIndexEquiv`: identify the entries before and after rotating a list.
* `List.formPerm_map_equiv`: mapping a list by an equivalence conjugates its formed permutation.
* `List.formPerm_map_apply`: mapping a list by an injective function intertwines the formed
  permutations on the image.
* `List.formPerm_map_subtypeVal`: mapping a list of subtype elements by `Subtype.val` forms the
  extension by the identity of `List.formPerm`.
* `List.formPerm_append_apply_of_mem_right` and `List.formPerm_append_apply_getLast_left`: the
  permutation formed by `T ++ V` on the entries of `V`, and on the last entry of `T`.
* `List.formPerm_concat_apply_last`: the permutation formed by `l ++ [x]` sends `x` to the head
  of `l`, or to `x` itself if `l` is empty.
* `List.Nodup.isChain_iff_forall_formPerm_inv`: a list without repetitions is a chain exactly
  when the cyclic predecessor of each nonfirst entry is related to that entry.
* `List.IsRotated.filter`: filtering preserves cyclic rotation of lists.
* `List.IsRotated.apply_prod_eq`: a function `φ` with `φ (x * y) = φ (y * x)`, such as a trace,
  takes the same value on the products of cyclically rotated lists.
* `List.prod_take_mul_prod_take_rotate`: the prefix products of a rotated list, computed from
  the prefix products of the doubled list.
* `List.ofFn_comp_finRotate_pow`: precomposing with a power of `finRotate` rotates `List.ofFn`.
* `List.rotate_eq_getElem_cons_drop_append_take` and
  `List.rotate_add_one_eq_drop_append_take_append_getElem`: rotating by `k` brings the entry `l[k]`
  to the front, and rotating once more moves it to the end.
* `List.apply_rotate_of_append_singleton`: a function of lists that is unchanged by moving the
  first entry to the end is invariant under every rotation.
* `List.rotate_flatten_replicate`: rotating the power `wⁿ = (replicate n w).flatten` of a word
  gives the `n`-th power of the same rotation of `w`.
* `List.exists_isRotated_flatten_replicate_of_append_eq`: a cyclic conjugate of a power of a word
  is a power of a cyclic conjugate of that word.
* `List.IsRotated.flatten_replicate_infix`: a power of a cyclic conjugate of a word is a factor of
  a power of that word.
* `List.IsRotated.exists_eq_flatten_replicate_iff`: a word is a power `uⁿ`, `n ≥ 2`, exactly when
  its cyclic conjugates are.

## References

* R. C. Lyndon, M. P. Schützenberger, *The equation `a^M = b^N c^P` in a free group*, Michigan
  Math. J. 9 (1962), 289–298.
-/

public section

namespace List

/-- Two rotations of a list without repetitions agree if their first entries agree. -/
theorem IsRotated.eq_of_head?_eq {α : Type*} {l l' : List α} (h : IsRotated l l')
    (hd : l.Nodup) (he : l.head? = l'.head?) : l = l' := by
  obtain ⟨n, rfl⟩ := h
  rcases eq_or_ne l [] with rfl | hn
  · simp
  have h0 := length_pos_of_ne_nil hn
  have hm := Nat.mod_lt n h0
  rw [← rotate_mod l n] at he ⊢
  rw [head?_rotate hm, head?_eq_getElem?] at he
  have hidx : 0 = n % l.length := by simpa [h0, hm, hd.getElem_inj_iff] using he
  rw [← hidx, rotate_zero]

/-- The equivalence which sends the index of an entry in `l.rotate k` to its original index in
`l`. It is the cast along preservation of length followed by addition of `k` modulo the list
length. -/
def rotateIndexEquiv {α : Type*} (l : List α) (k : ℕ) :
    Fin (l.rotate k).length ≃ Fin l.length :=
  (finCongr (length_rotate l k)).trans (finRotate l.length ^ k)

/-- Looking up an entry after rotation and translating its index gives the same entry in the
original list. -/
theorem getElem_rotateIndexEquiv {α : Type*} (l : List α) (k : ℕ)
    (j : Fin (l.rotate k).length) :
    (l.rotate k)[j.val] = l[(l.rotateIndexEquiv k j).val] := by
  rw [getElem_rotate]
  congr 1
  simp [rotateIndexEquiv, Fin.coe_finRotate_pow]

/-- Translating every index of a rotated list gives the correspondingly rotated list of the
original indices. -/
theorem map_finRange_rotateIndexEquiv {α : Type*} (l : List α) (k : ℕ) :
    (finRange (l.rotate k).length).map (l.rotateIndexEquiv k) =
      (finRange l.length).rotate k := by
  apply ext_getElem
  · simp
  · intro i hi hi'
    simp only [length_map, length_finRange] at hi
    simp only [getElem_map, getElem_finRange, getElem_rotate]
    apply Fin.ext
    simp [rotateIndexEquiv, Fin.coe_finRotate_pow]

/-- Mapping a list by an equivalence conjugates the permutation formed by the list. -/
theorem formPerm_map_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (e : α ≃ β) :
    (l.map e).formPerm = e.permCongr l.formPerm := by
  induction l with
  | nil =>
    rw [map_nil, formPerm_nil, formPerm_nil, Equiv.Perm.one_def,
      Equiv.Perm.one_def, Equiv.permCongr_refl]
  | cons x l ih =>
    cases l with
    | nil =>
      rw [map_singleton, formPerm_singleton, formPerm_singleton,
        Equiv.Perm.one_def, Equiv.Perm.one_def, Equiv.permCongr_refl]
    | cons y l =>
      simp only [map_cons, formPerm_cons_cons, Equiv.permCongr_mul]
      rw [Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
      exact congrArg (Equiv.swap (e x) (e y) * ·) ih

/-- Mapping a list by an injective function intertwines the permutations formed by the two lists:
on the image of `f`, the permutation formed by `l.map f` is `l.formPerm` transported along `f`. -/
theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).formPerm (f x) = f (l.formPerm x) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases l with
    | nil => simp
    | cons z l =>
      rw [map_cons, map_cons, formPerm_cons_cons, formPerm_cons_cons,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← map_cons, ih, hf.swap_apply]

/-- Mapping a list of elements of a subtype by `Subtype.val` forms the permutation obtained by
extending `l.formPerm` by the identity outside the subtype. -/
theorem formPerm_map_subtypeVal {α : Type*} [DecidableEq α] {P : α → Prop} [DecidablePred P]
    (l : List (Subtype P)) :
    (l.map Subtype.val).formPerm = Equiv.Perm.ofSubtype l.formPerm := by
  ext x
  by_cases hx : P x
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    exact formPerm_map_apply Subtype.val_injective l ⟨x, hx⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
    apply formPerm_apply_of_notMem
    intro h
    obtain ⟨y, _, rfl⟩ := mem_map.mp h
    exact hx y.property

/-- On an entry `x` of `V`, the permutation formed by `T ++ V` agrees with the one formed by `V`,
except that the last entry of `V`, which `V.formPerm` sends back to the head of `V`, is sent to
the head of `T ++ V` instead. -/
theorem formPerm_append_apply_of_mem_right {α : Type*} [DecidableEq α] {T V : List α} {x : α}
    (h : (T ++ V).Nodup) (hx : x ∈ V) :
    (T ++ V).formPerm x =
      if V.formPerm x = V.head (ne_nil_of_mem hx) then (T ++ V).head (by simp [ne_nil_of_mem hx])
      else V.formPerm x := by
  induction T with
  | nil => split_ifs with hc <;> simp [hc]
  | cons t T ih =>
    rw [cons_append, nodup_cons] at h
    obtain ⟨u, us, hU⟩ : ∃ u us, T ++ V = u :: us :=
      exists_cons_of_ne_nil (by simp [ne_nil_of_mem hx])
    have hmem : V.formPerm x ∈ V := formPerm_apply_mem_of_mem hx
    have ht : V.formPerm x ≠ t := fun he ↦ h.1 (he ▸ mem_append_right T hmem)
    have ih' := ih h.2
    simp only [cons_append, head_cons]
    rw [hU, formPerm_cons_cons, Equiv.Perm.mul_apply, ← hU, ih']
    simp only [hU, head_cons] at ih' ⊢
    split_ifs with hc
    · exact Equiv.swap_apply_right t u
    · refine Equiv.swap_apply_of_ne_of_ne ht fun hu ↦ ?_
      rcases T with _ | ⟨t', T⟩
      · simp only [nil_append] at hU
        subst hU
        exact hc hu
      · simp only [cons_append, cons.injEq] at hU
        rw [← hU.1] at hu
        exact (nodup_append.1 h.2).2.2 t' mem_cons_self _ hmem hu.symm

/-- The permutation formed by `T ++ V` sends the last entry of `T` to the head of `V`, or to the
head of `T` if `V` is empty. -/
theorem formPerm_append_apply_getLast_left {α : Type*} [DecidableEq α] {T V : List α}
    (h : (T ++ V).Nodup) (hT : T ≠ []) :
    (T ++ V).formPerm (T.getLast hT) = (V ++ T).head (by simp [hT]) := by
  rw [formPerm_eq_of_isRotated h isRotated_append]
  obtain ⟨z, zs, hz⟩ : ∃ z zs, V ++ T = z :: zs := exists_cons_of_ne_nil (by simp [hT])
  have hl : T.getLast hT = (z :: zs).getLast (cons_ne_nil z zs) := by
    simp only [← hz]
    exact (getLast_append_of_ne_nil _ hT).symm
  simp only [hz, hl, formPerm_apply_getLast, head_cons]

/-- The permutation formed by `l ++ [x]` sends `x` to the head of `l`, or to `x` itself if `l` is
empty. -/
@[simp]
theorem formPerm_concat_apply_last {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (l ++ [x]).formPerm x = l.headD x := by
  cases l <;> simp

/-- In a list without repetitions, consecutive entries are related exactly when the
predecessor of each nonfirst entry in the associated cyclic permutation is related to that entry
by `r`. -/
theorem Nodup.isChain_iff_forall_formPerm_inv {α : Type*} [DecidableEq α]
    {r : α → α → Prop} {a : α} {l : List α} (hl : (a :: l).Nodup) :
    (a :: l).IsChain r ↔ ∀ x ∈ a :: l, x ≠ a → r ((a :: l).formPerm⁻¹ x) x := by
  rw [isChain_iff_getElem]
  constructor
  · intro h x hx hxa
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    cases i with
    | zero => simp at hxa
    | succ i =>
      simpa [← formPerm_apply_lt_getElem (a :: l) hl i hi] using h i hi
  · intro h i hi
    have hne : (a :: l)[i + 1] ≠ a := fun heq ↦ (nodup_cons.mp hl).1 (heq ▸ getElem_mem _)
    simpa [← formPerm_apply_lt_getElem (a :: l) hl i hi] using
      h (a :: l)[i + 1] (getElem_mem _) hne

/-- Filtering cyclically rotated lists by the same Boolean predicate preserves their cyclic
rotation. -/
theorem IsRotated.filter {α : Type*} {l l' : List α} (h : l ~r l') (p : α → Bool) :
    l.filter p ~r l'.filter p := by
  obtain ⟨k, rfl⟩ := h
  rw [rotate_eq_drop_append_take_mod, filter_append]
  have hrot := isRotated_append
    (l := (l.take (k % l.length)).filter p)
    (l' := (l.drop (k % l.length)).filter p)
  simpa only [← filter_append, take_append_drop] using hrot

/-- A function `φ` on a monoid with `φ (x * y) = φ (y * x)`, such as a trace, takes the same value
on the products of cyclically rotated lists. -/
theorem IsRotated.apply_prod_eq {M R : Type*} [Monoid M] {φ : M → R}
    (hφ : ∀ x y, φ (x * y) = φ (y * x)) {l l' : List M} (h : l ~r l') : φ l.prod = φ l'.prod := by
  obtain ⟨k, rfl⟩ := h
  rw [rotate_eq_drop_append_take_mod, prod_append, hφ, ← prod_append,
    take_append_drop]

/-- Prefix products of a rotated list, read off the doubled list `l ++ l`: for `r, j ≤ l.length`,
the product of the first `r` entries of `l` times the product of the first `j` entries of
`l.rotate r` is the product of the first `r + j` entries of `l ++ l`, that is, of the first `r + j`
entries of `l` times the first `r + j - l.length` entries of `l`. -/
@[to_additive /-- Prefix sums of a rotated list, read off the doubled list `l ++ l`: for
`r, j ≤ l.length`, the sum of the first `r` entries of `l` plus the sum of the first `j` entries
of `l.rotate r` is the sum of the first `r + j` entries of `l ++ l`, that is, of the first `r + j`
entries of `l` plus the first `r + j - l.length` entries of `l`. -/]
theorem prod_take_mul_prod_take_rotate {M : Type*} [Monoid M] {l : List M} {r j : ℕ}
    (hr : r ≤ l.length) (hj : j ≤ l.length) :
    (l.take r).prod * ((l.rotate r).take j).prod =
      (l.take (r + j)).prod * (l.take (r + j - l.length)).prod := by
  rw [rotate_eq_drop_append_take hr]
  simp only [take_append, take_take, take_add, prod_append, length_drop, ← mul_assoc]
  congr 3
  omega

/-- Precomposing a tuple with a power of the cyclic permutation `finRotate n` rotates the list of
its entries by the same amount. -/
theorem ofFn_comp_finRotate_pow {α : Type*} {n : ℕ} (f : Fin n → α) (k : ℕ) :
    ofFn (f ∘ ⇑(finRotate n ^ k)) = (ofFn f).rotate k := by
  apply ext_getElem
  · simp
  · intro i hi _
    simp only [length_ofFn] at hi
    simp only [List.getElem_ofFn, Function.comp_apply, getElem_rotate, length_ofFn]
    congr 1
    exact Fin.ext (Fin.coe_finRotate_pow k ⟨i, hi⟩)

/-- Rotating a list by `k < l.length` brings its entry `l[k]` to the front. -/
theorem rotate_eq_getElem_cons_drop_append_take {α : Type*} {l : List α} {k : ℕ}
    (hk : k < l.length) : l.rotate k = l[k] :: (l.drop (k + 1) ++ l.take k) := by
  rw [rotate_eq_drop_append_take hk.le, drop_eq_getElem_cons hk, cons_append]

/-- Rotating a list by `k + 1`, for `k < l.length`, moves its entry `l[k]` to the end. -/
theorem rotate_add_one_eq_drop_append_take_append_getElem {α : Type*} {l : List α} {k : ℕ}
    (hk : k < l.length) : l.rotate (k + 1) = l.drop (k + 1) ++ l.take k ++ [l[k]] := by
  rw [← rotate_rotate, rotate_eq_getElem_cons_drop_append_take hk]
  simp

/-- A function of lists that does not change when the first entry is moved to the end is invariant
under every rotation. -/
theorem apply_rotate_of_append_singleton {α β : Type*} (f : List α → β)
    (hf : ∀ x l, f (l ++ [x]) = f (x :: l)) (l : List α) (k : ℕ) : f (l.rotate k) = f l := by
  induction k with
  | zero => rw [rotate_zero]
  | succ k ih =>
    rw [← rotate_rotate]
    rcases h : l.rotate k with _ | ⟨y, u⟩
    · rw [h] at ih
      rw [rotate_nil, ih]
    · rw [h] at ih
      rw [rotate_cons_succ, rotate_zero, hf, ih]

/-- Rotating the power `wⁿ = (replicate n w).flatten` by `k` gives the `n`-th power of the rotation
of `w` by `k`. -/
@[simp]
theorem rotate_flatten_replicate {α : Type*} (w : List α) (n k : ℕ) :
    (replicate n w).flatten.rotate k = (replicate n (w.rotate k)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← rotate_rotate, ih, ← rotate_rotate]
    -- It remains to rotate a power of `v := w.rotate k` by one letter.
    rcases n with _ | n
    · simp
    obtain _ | ⟨c, v⟩ := w.rotate k
    · simp
    -- This is the identity `(c v)ⁿ c = c (v c)ⁿ`.
    simpa [replicate_succ] using (append_flatten_map_append (replicate n v) [c]).symm

/-- A cyclic rotation of a power is a power of a cyclic rotation: if `wⁿ = s ++ t`, then
`t ++ s = w'ⁿ` for a cyclic rotation `w'` of `w`. -/
theorem exists_isRotated_flatten_replicate_of_append_eq {α : Type*} {w s t : List α} {n : ℕ}
    (h : (replicate n w).flatten = s ++ t) : ∃ w' : List α, w' ~r w ∧
      t ++ s = (replicate n w').flatten :=
  ⟨w.rotate s.length, IsRotated.forall w _,
    by rw [← rotate_append_length_eq, ← h, rotate_flatten_replicate]⟩

/-- If `l` is a rotation of `l'`, the concatenation of `n` copies of `l` is a factor of the
concatenation of `n + 1` copies of `l'`. -/
theorem IsRotated.flatten_replicate_infix {α : Type*} {l l' : List α} (h : l ~r l') (n : ℕ) :
    (replicate n l).flatten <:+: (replicate (n + 1) l').flatten := by
  obtain ⟨k, hk, rfl⟩ := isRotated_iff_mod.1 h.symm
  rw [rotate_eq_drop_append_take hk]
  -- `x (y x)ⁿ y = (x y)ⁿ x y = (x y)ⁿ⁺¹` with `x = l'.take k` and `y = l'.drop k`
  refine ⟨l'.take k, l'.drop k, ?_⟩
  have hblock := append_flatten_map_append (replicate n (l'.drop k)) (l'.take k)
  simp only [map_replicate] at hblock
  rw [hblock]
  simp [replicate_succ']

/-- A cyclic rotation of a word is a power `uⁿ` of a word `u` with `n ≥ 2` exactly when the word
itself is such a power. -/
theorem IsRotated.exists_eq_flatten_replicate_iff {α : Type*} {l l' : List α} (h : l ~r l') :
    (∃ u n, 2 ≤ n ∧ l = (replicate n u).flatten) ↔ ∃ u n, 2 ≤ n ∧ l' = (replicate n u).flatten := by
  suffices ∀ {l l' : List α}, l ~r l' → (∃ u n, 2 ≤ n ∧ l = (replicate n u).flatten) →
      ∃ u n, 2 ≤ n ∧ l' = (replicate n u).flatten from ⟨this h, this h.symm⟩
  rintro l l' ⟨k, rfl⟩ ⟨u, n, hn, rfl⟩
  exact ⟨u.rotate k, n, hn, rotate_flatten_replicate u n k⟩

end List
