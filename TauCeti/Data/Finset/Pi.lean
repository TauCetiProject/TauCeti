/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Pi

/-!
# Dependent functions on finite sets: restriction, extension by zero and gluing

For disjoint finite sets `s` and `t`, Mathlib's `Equiv.piFinsetUnion` identifies pairs of
dependent functions on `s` and on `t` with dependent functions on `s ∪ t`. This file describes it
through the restrictions `Finset.restrict₂` to the two pieces: a function on `s ∪ t` is determined
by its two restrictions (`Finset.restrict₂_union_ext`), restricting twice is restricting once
(`Finset.restrict₂_restrict₂`), the restrictions of
`Equiv.piFinsetUnion π h (f, g)` are `f` and `g`, and the inverse equivalence takes the two
restrictions (`Equiv.piFinsetUnion_symm_apply`).

The identification is associative: gluing `f`, `g` and `k` on pairwise disjoint `s`, `t` and `u`
as `f` with the gluing of `g` and `k`, or as the gluing of `f` and `g` with `k`, gives the same
function once `s ∪ (t ∪ u)` is identified with `(s ∪ t) ∪ u`
(`Equiv.restrict₂_piFinsetUnion_assoc`).

In the other direction, `Finset.extendByZero₂ t f` extends a function `f` on `s` by zero to a
function on `t`. For `s ⊆ t` it is a right inverse of `Finset.restrict₂`
(`Finset.restrict₂_extendByZero₂`), and a left inverse on the functions vanishing off `s`
(`Finset.extendByZero₂_restrict₂`). It preserves nonnegativity (`Finset.extendByZero₂_nonneg`),
positivity (`Finset.extendByZero₂_pos_iff`) and vanishing off a finite set
(`Finset.extendByZero₂_eq_zero_of_forall`).

## Main results

* `Finset.restrict₂_union_ext`: a function on `s ∪ t` is determined by its restrictions.
* `Finset.restrict₂_extendByZero₂` and `Finset.extendByZero₂_restrict₂`: extension by zero and
  restriction are inverse on the functions vanishing off `s`.
* `Equiv.restrict₂_piFinsetUnion_left` and `Equiv.restrict₂_piFinsetUnion_right`: the two
  restrictions of a glued function.
* `Equiv.piFinsetUnion_symm_apply`: the inverse of `Equiv.piFinsetUnion` takes restrictions.
* `Equiv.restrict₂_piFinsetUnion_assoc`: associativity of gluing.
* `TauCeti.sum_by_last_nonzero_coord`: summing a function of the last nonzero coordinate of vectors
  `c : ι → k` that are nonzero on a finset `I`.

## References

* `TauCeti.sum_by_last_nonzero_coord` is adapted from `New.sum_by_last_nonzero_coord` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Finset

variable {ι : Type*} {π : ι → Type*} {s t u : Finset ι}

/-- Restricting to a finite set itself is the identity. -/
@[simp]
theorem restrict₂_refl : restrict₂ (π := π) (subset_refl s) = id :=
  (rfl)

/-- Restricting from `u` to `t` and then to `s` is restricting from `u` to `s`. -/
@[simp]
theorem restrict₂_restrict₂ (hst : s ⊆ t) (htu : t ⊆ u) (f : ∀ i : u, π i) :
    restrict₂ hst (restrict₂ htu f) = restrict₂ (hst.trans htu) f :=
  (rfl)

/-- A dependent function on `s ∪ t` is determined by its restrictions to `s` and to `t`. -/
theorem restrict₂_union_ext [DecidableEq ι] {f g : ∀ i : (s ∪ t : Finset ι), π i}
    (hs : restrict₂ subset_union_left f = restrict₂ subset_union_left g)
    (ht : restrict₂ subset_union_right f = restrict₂ subset_union_right g) : f = g := by
  funext ⟨i, hi⟩
  rcases mem_union.1 hi with h | h
  · exact congr_fun hs ⟨i, h⟩
  · exact congr_fun ht ⟨i, h⟩

section ExtendByZero

variable [DecidableEq ι] [∀ i, Zero (π i)]

/-- Extension by zero of a dependent function on `s` to a dependent function on `t`: it agrees
with `f` at the indices in `s` and vanishes at the others. For `s ⊆ t` it is a right inverse of
`Finset.restrict₂` (`Finset.restrict₂_extendByZero₂`). -/
def extendByZero₂ (t : Finset ι) (f : ∀ i : s, π i) (i : t) : π i :=
  if h : i.val ∈ s then f ⟨i, h⟩ else 0

@[simp]
theorem extendByZero₂_of_mem (f : ∀ i : s, π i) (i : t) (h : i.val ∈ s) :
    extendByZero₂ t f i = f ⟨i, h⟩ :=
  dite_eq_left h

@[simp]
theorem extendByZero₂_of_notMem (f : ∀ i : s, π i) (i : t) (h : i.val ∉ s) :
    extendByZero₂ t f i = 0 :=
  dite_eq_right h

/-- Extending by zero from `s` to `t ⊇ s` and restricting back to `s` is the identity. -/
@[simp]
theorem restrict₂_extendByZero₂ (h : s ⊆ t) (f : ∀ i : s, π i) :
    restrict₂ h (extendByZero₂ t f) = f :=
  funext fun i ↦ extendByZero₂_of_mem f _ i.property

/-- A function on `t` vanishing off `s ⊆ t` is the extension by zero of its restriction to `s`. -/
theorem extendByZero₂_restrict₂ (h : s ⊆ t) {f : ∀ i : t, π i}
    (hf : ∀ i : t, i.val ∉ s → f i = 0) : extendByZero₂ t (restrict₂ h f) = f :=
  funext fun i ↦ by
    by_cases hi : i.val ∈ s
    · rw [extendByZero₂_of_mem _ _ hi, restrict₂]
    · rw [extendByZero₂_of_notMem _ _ hi, hf i hi]

/-- The extension by zero of a function vanishing off `u` vanishes off `u`. -/
theorem extendByZero₂_eq_zero_of_forall {u : Finset ι} {f : ∀ i : s, π i}
    (hf : ∀ i : s, i.val ∉ u → f i = 0) {i : t} (hi : i.val ∉ u) : extendByZero₂ t f i = 0 := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h, hf _ hi]
  · rw [extendByZero₂_of_notMem _ _ h]

end ExtendByZero

section ExtendByZeroPreorder

variable [DecidableEq ι] [∀ i, Zero (π i)] [∀ i, Preorder (π i)] {f : ∀ i : s, π i}

/-- The extension by zero of a nonnegative function is nonnegative. -/
theorem extendByZero₂_nonneg (hf : ∀ i, 0 ≤ f i) (i : t) : 0 ≤ extendByZero₂ t f i := by
  by_cases h : i.val ∈ s
  · rw [extendByZero₂_of_mem _ _ h]
    exact hf ⟨i, h⟩
  · rw [extendByZero₂_of_notMem _ _ h]

/-- The extension by zero of `f` is positive exactly at the indices of `s` where `f` is. -/
theorem extendByZero₂_pos_iff {i : t} :
    0 < extendByZero₂ t f i ↔ ∃ h : i.val ∈ s, 0 < f ⟨i, h⟩ := by
  by_cases h : i.val ∈ s
  · simp only [extendByZero₂_of_mem _ _ h, h, exists_true_left]
  · simp only [extendByZero₂_of_notMem _ _ h, lt_irrefl, h, IsEmpty.exists_iff]

end ExtendByZeroPreorder

end Finset

namespace Equiv

open _root_.Finset

variable {ι : Type*} [DecidableEq ι] (π : ι → Type*) {s t u : Finset ι}

/-- Restricting `Equiv.piFinsetUnion π h (f, g)` to `s` gives `f`. -/
@[simp]
theorem restrict₂_piFinsetUnion_left (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_left (piFinsetUnion π h x) = x.1 :=
  funext fun i ↦ piFinsetUnion_left π h i.property _

/-- Restricting `Equiv.piFinsetUnion π h (f, g)` to `t` gives `g`. -/
@[simp]
theorem restrict₂_piFinsetUnion_right (h : Disjoint s t) (x : (∀ i : s, π i) × ∀ i : t, π i) :
    restrict₂ subset_union_right (piFinsetUnion π h x) = x.2 :=
  funext fun i ↦ piFinsetUnion_right π h i.property _

/-- The inverse of `Equiv.piFinsetUnion` takes the restrictions to the two pieces. -/
@[simp]
theorem piFinsetUnion_symm_apply (h : Disjoint s t) (f : ∀ i : (s ∪ t : Finset ι), π i) :
    (piFinsetUnion π h).symm f = (restrict₂ subset_union_left f, restrict₂ subset_union_right f) :=
  (piFinsetUnion π h).symm_apply_eq.2 <| restrict₂_union_ext (by simp) (by simp)

/-- **Gluing is associative.** For pairwise disjoint `s`, `t` and `u`, gluing `f` with the gluing
of `g` and `k` and gluing the gluing of `f` and `g` with `k` give the same function, through the
identification of `s ∪ (t ∪ u)` with `(s ∪ t) ∪ u`. -/
theorem restrict₂_piFinsetUnion_assoc (hst : Disjoint s t) (hsu : Disjoint s u)
    (htu : Disjoint t u) (f : ∀ i : s, π i) (g : ∀ i : t, π i) (k : ∀ i : u, π i) :
    restrict₂ (union_assoc s t u).le
        (piFinsetUnion π (disjoint_union_right.2 ⟨hst, hsu⟩) (f, piFinsetUnion π htu (g, k))) =
      piFinsetUnion π (disjoint_union_left.2 ⟨hsu, htu⟩) (piFinsetUnion π hst (f, g), k) := by
  funext ⟨i, hi⟩
  rcases mem_union.1 hi with hi | hu
  · rcases mem_union.1 hi with hs | ht
    · simp only [restrict₂, piFinsetUnion_left π _ hs, piFinsetUnion_left π _ (mem_union_left t hs)]
    · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_left u ht),
        piFinsetUnion_left π _ ht, piFinsetUnion_left π _ (mem_union_right s ht),
        piFinsetUnion_right π _ ht]
  · simp only [restrict₂, piFinsetUnion_right π _ (mem_union_right t hu),
      piFinsetUnion_right π _ hu]

end Equiv

namespace TauCeti

open Finset

/-- Summing `a j` over the last nonzero coordinate `j ≥ m` of all vectors `c : ι → k` that are
nonzero on a finset `I`: each `j ≥ m` bounding `I` from above occurs
`(|k| - 1) ^ #(insert j I) * |k| ^ #{r : ι | r < j ∧ r ∉ I}` times. -/
theorem sum_by_last_nonzero_coord {k ι M : Type*} [Zero k] [Fintype k] [DecidableEq k]
    [Fintype ι] [LinearOrder ι] [AddCommMonoid M] (m : ι) (I : Finset ι) (a : ι → M) :
    ∑ c : ι → k with ∀ s ∈ I, c s ≠ 0,
      ∑ j : ι with m ≤ j ∧ c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : ι with m ≤ j ∧ ∀ s ∈ I, s ≤ j,
        ((Fintype.card k - 1) ^ #(insert j I) *
          Fintype.card k ^ #{r : ι | r < j ∧ r ∉ I}) • a j := by
  let allowed (j r : ι) : Finset k :=
    if r ∈ insert j I then univ.erase 0 else if j < r then {0} else univ
  refine (Finset.sum_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) fun c j ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]; grind
  · rw [sum_const, Fintype.card_piFinset]
    congr 1
    let below : Finset ι := univ.filter fun r ↦ r < j ∧ r ∉ I
    have hdisj : Disjoint (insert j I) below := by rw [disjoint_left]; grind
    calc ∏ r : ι, #(allowed j r)
        = ∏ r ∈ insert j I ∪ below, #(allowed j r) := by
          refine (Finset.prod_subset (subset_univ _) fun r _ hr ↦ ?_).symm
          have hr1 : r ∉ insert j I := fun h ↦ hr (mem_union_left _ h)
          have hjr : j < r := by grind
          simp only [allowed, ite_eq_right hr1, ite_eq_left hjr, card_singleton]
      _ = (∏ r ∈ insert j I, #(allowed j r)) * ∏ r ∈ below, #(allowed j r) := prod_union hdisj
      _ = (Fintype.card k - 1) ^ #(insert j I) * Fintype.card k ^ #below := by
          congr 1
          · rw [← prod_const]
            exact prod_congr rfl fun r hr ↦ by simp only [allowed, ite_eq_left hr,
              card_erase_of_mem (mem_univ (0 : k)), card_univ]
          · rw [← prod_const]
            exact prod_congr rfl fun r hr ↦ by
              have hlt : r < j := (mem_filter.mp hr).right.left
              have hr1 : r ∉ insert j I := by grind
              simp only [allowed, ite_eq_right hr1, ite_eq_right (not_lt.mpr hlt.le), card_univ]

end TauCeti
