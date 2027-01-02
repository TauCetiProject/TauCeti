/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.List.SplitBy
public import Mathlib.Data.Set.Operations
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Function
import TauCeti.Data.List.Count

/-!
# Rotating the blocks of a list

Let `p` be a Boolean predicate. Cutting a list after every entry satisfying `p` writes it as a
concatenation of nonempty blocks. In every block except possibly the last one, the last entry
satisfies `p` and the other entries do not; the last block also has this form when the last entry of
the list satisfies `p`. The list `List.rotateBlocks p l` is obtained by moving the last entry of
each block to the front of its block. Foata's bijection on words applies this rearrangement at each
step.

## Main definitions

* `List.rotateBlocks p l`: the list `l` with the last entry of each block moved to the front.

## Main results

* `List.rotateBlocks_append_cons`, `List.rotateBlocks_append_singleton`: the value of `rotateBlocks`
  on a list whose first block is known.
* `List.rotateBlocks_append`: `rotateBlocks p (l ++ m) = rotateBlocks p l ++ rotateBlocks p m` if
  the last entry of `l` satisfies `p`.
* `List.rotateBlocks_perm`: `rotateBlocks p l` is a rearrangement of `l`.
* `List.filter_rotateBlocks`: if the last entry of `l` satisfies `p`, then `rotateBlocks p` keeps
  the order of any entries of `l` that all satisfy `p`, or all do not.
* `List.reverse_rotateBlocks_reverse_rotateBlocks`, `List.injOn_rotateBlocks`: on the lists whose
  last entry satisfies `p`, the map `rotateBlocks p` is undone by its conjugate by reversal, and so
  is injective.

## References

* D. Foata, *On the Netto inversion number of a sequence*, Proc. Amer. Math. Soc. 19 (1968),
  236–240.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4, pp. 41–44.
* The definition is the cyclic shift of compartments in `foataStep`
  (`EnumerativeCombinatorics/Definitions.lean`), and its description letter by letter follows
  `foataShift`, `foataShift_perm` and `exists_foataShift_eq_cons`, and `List.filter_rotateBlocks`
  combines `filter_foataShift_of_eq` and `filter_foataShift_of_eq_not`
  (`EnumerativeCombinatorics/Permutation/MajorIndex.lean`), of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa.
-/

public section

namespace List

variable {α : Type*} {p : α → Bool}

/-- Cut the list `l` after every entry satisfying `p`, and move the last entry of each of the
resulting blocks to the front of its block. -/
def rotateBlocks (p : α → Bool) (l : List α) : List α :=
  (l.splitBy fun x _ ↦ !p x).flatMap fun c ↦ c.rotate (c.length - 1)

/-- The defining equation of `rotateBlocks`. -/
theorem rotateBlocks_def (p : α → Bool) (l : List α) :
    rotateBlocks p l = (l.splitBy fun x _ ↦ !p x).flatMap fun c ↦ c.rotate (c.length - 1) :=
  (rfl)

@[simp]
theorem rotateBlocks_nil (p : α → Bool) : rotateBlocks p [] = [] := by
  simp [rotateBlocks]

/-- A list `u ++ [z]` with no entry of `u` satisfying `p` is a single block, so its last entry `z`
moves to the front. -/
theorem rotateBlocks_append_singleton {u : List α} (hu : ∀ x ∈ u, p x = false) (z : α) :
    rotateBlocks p (u ++ [z]) = z :: u := by
  have hchain : (u ++ [z]).IsChain fun x _ ↦ (!p x) = true := isChain_iff_getElem.2 fun i hi ↦ by
    simp only [length_append, length_singleton, Nat.add_lt_add_iff_right] at hi
    simp [getElem_append_left hi, hu _ (getElem_mem _)]
  rw [rotateBlocks, splitBy_of_isChain (by simp) hchain]
  simp [rotate_append_length_eq]

@[simp]
theorem rotateBlocks_singleton (p : α → Bool) (x : α) : rotateBlocks p [x] = [x] :=
  rotateBlocks_append_singleton (u := []) (by simp) x

/-- If the last entry of `l` satisfies `p`, then no block of `l ++ m` meets both `l` and `m`, so the
blocks of `l` and those of `m` are rotated separately. -/
theorem rotateBlocks_append {l : List α} (hl : ∀ z ∈ l.getLast?, p z = true) (m : List α) :
    rotateBlocks p (l ++ m) = rotateBlocks p l ++ rotateBlocks p m := by
  simp only [rotateBlocks]
  rw [splitBy_append fun x hx _ _ ↦ by simp [hl x hx], flatMap_append]

/-- If `z` is the first entry of `u ++ z :: v` satisfying `p`, then `u ++ [z]` is the first block,
so `z` moves in front of `u`, and the blocks of `v` are rotated. -/
theorem rotateBlocks_append_cons {u : List α} {z : α} (hu : ∀ x ∈ u, p x = false)
    (hz : p z = true) (v : List α) :
    rotateBlocks p (u ++ z :: v) = z :: u ++ rotateBlocks p v := by
  rw [append_cons, rotateBlocks_append (by simp [hz]), rotateBlocks_append_singleton hu]

/-- Rotating the blocks of a list rearranges it. -/
theorem rotateBlocks_perm (p : α → Bool) (l : List α) : (rotateBlocks p l).Perm l := by
  conv_rhs => rw [← flatten_splitBy (fun x _ ↦ !p x) l, ← flatMap_id]
  exact Perm.flatMap_left _ fun c _ ↦ rotate_perm c _

@[simp]
theorem length_rotateBlocks (p : α → Bool) (l : List α) :
    (rotateBlocks p l).length = l.length :=
  (rotateBlocks_perm p l).length_eq

@[simp]
theorem mem_rotateBlocks {p : α → Bool} {l : List α} {x : α} : x ∈ rotateBlocks p l ↔ x ∈ l :=
  (rotateBlocks_perm p l).mem_iff

@[simp]
theorem rotateBlocks_eq_nil_iff {p : α → Bool} {l : List α} : rotateBlocks p l = [] ↔ l = [] := by
  rw [← length_eq_zero_iff, length_rotateBlocks, length_eq_zero_iff]

/-- An entry satisfying `p` is a block by itself when it comes first. -/
@[simp]
theorem rotateBlocks_cons_of_pos {x : α} (hx : p x = true) (l : List α) :
    rotateBlocks p (x :: l) = x :: rotateBlocks p l := by
  simpa using rotateBlocks_append_cons (u := []) (by simp) hx l

/-- An entry `x` not satisfying `p` joins the block after it: if some entry of `l` satisfies `p`,
then the rotated blocks of `l` start with an entry `z` satisfying `p`, and those of `x :: l` start
with `z` followed by `x`. -/
theorem exists_rotateBlocks_cons_of_neg {x : α} (hx : p x = false) {l : List α}
    (hpos : 0 < l.countP p) :
    ∃ z t, p z = true ∧ rotateBlocks p l = z :: t ∧ rotateBlocks p (x :: l) = z :: x :: t := by
  obtain ⟨u, z, v, rfl, hz, hu⟩ := exists_split_of_countP_pos hpos
  have hu : ∀ y ∈ u, p y = false := by simpa using countP_eq_zero.1 hu
  refine ⟨z, u ++ rotateBlocks p v, hz, rotateBlocks_append_cons hu hz v, ?_⟩
  exact rotateBlocks_append_cons (u := x :: u) (by simpa [hx] using hu) hz v

/-- If `l` is empty or has an entry satisfying `p`, then the first entry of `rotateBlocks p l`, if
any, satisfies `p`. -/
theorem forall_mem_head?_rotateBlocks {l : List α} (hl : l ≠ [] → 0 < l.countP p) :
    ∀ z ∈ (rotateBlocks p l).head?, p z = true := by
  cases l with
  | nil => simp
  | cons x l =>
    cases hx : p x with
    | false =>
      obtain ⟨z, t, hz, -, h⟩ := exists_rotateBlocks_cons_of_neg hx
        (by simpa [countP_cons, hx] using hl (cons_ne_nil x l))
      simp [h, hz]
    | true => simp [hx]

/-- **Rotating the blocks keeps the order of the entries on one side of `p`**: if the last entry of
`l` satisfies `p`, and `p` takes the same value at all entries of `l` satisfying `q`, then the
entries satisfying `q` come in the same order in `rotateBlocks p l` as in `l`. -/
theorem filter_rotateBlocks {q : α → Bool} {l : List α} (hl : ∀ z ∈ l.getLast?, p z = true)
    (hq : ∀ x ∈ l, ∀ y ∈ l, q x = true → q y = true → p x = p y) :
    (rotateBlocks p l).filter q = l.filter q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih (fun _ hz ↦ hl _ (mem_getLast?_cons hz))
      fun y hy z hz ↦ hq y (mem_cons_of_mem _ hy) z (mem_cons_of_mem _ hz)
    cases hx : p x with
    | true => rw [rotateBlocks_cons_of_pos hx, filter_cons, filter_cons, ih]
    | false =>
      obtain ⟨z, t, hz, ht, ht'⟩ := exists_rotateBlocks_cons_of_neg hx
        (by simpa [countP_cons, hx] using countP_pos_of_forall_mem_getLast? hl (cons_ne_nil x l))
      -- `x` changes places with an entry `z` satisfying `p`, so not both satisfy `q`.
      have hzl : z ∈ l := mem_rotateBlocks.1 (ht ▸ mem_cons_self)
      have hxz := hq x mem_cons_self z (mem_cons_of_mem _ hzl)
      rw [ht', filter_cons (x := x) (xs := l), ← ih, ht]
      grind

/-- On a list whose last entry satisfies `p`, rotating the blocks is undone by reversing the list,
rotating its blocks and reversing again. -/
@[simp]
theorem reverse_rotateBlocks_reverse_rotateBlocks {l : List α}
    (hl : ∀ z ∈ l.getLast?, p z = true) :
    (rotateBlocks p (rotateBlocks p l).reverse).reverse = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases eq_or_ne l [] with rfl | hne
    · simp
    -- Split off the first block `u ++ [z]` of `l`.
    obtain ⟨u, z, v, rfl, hz, hu⟩ := exists_split_of_countP_pos
      (countP_pos_of_forall_mem_getLast? hl hne)
    have hu : ∀ y ∈ u, p y = false := by simpa using countP_eq_zero.1 hu
    have hv : ∀ y ∈ v.getLast?, p y = true := fun y hy ↦
      hl y (by simp [getLast?_cons, Option.mem_def.1 hy])
    have hv' : ∀ y ∈ (rotateBlocks p v).reverse.getLast?, p y = true := by
      simpa only [getLast?_reverse] using
        forall_mem_head?_rotateBlocks (countP_pos_of_forall_mem_getLast? hv)
    rw [rotateBlocks_append_cons hu hz, reverse_append, reverse_cons, rotateBlocks_append hv',
      rotateBlocks_append_singleton (by simpa using hu), reverse_append,
      ih v.length (by simp [← hn]; omega) hv rfl]
    simp

/-- On the lists whose last entry satisfies `p`, rotating the blocks is injective. -/
theorem injOn_rotateBlocks (p : α → Bool) :
    Set.InjOn (rotateBlocks p) {l | ∀ z ∈ l.getLast?, p z = true} :=
  Set.LeftInvOn.injOn (f₁' := fun m ↦ (rotateBlocks p m.reverse).reverse)
    fun _ hl ↦ reverse_rotateBlocks_reverse_rotateBlocks hl

end List
