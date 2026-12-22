/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Counting the values of a function in a lower set

For a function `u` on a finite type with values in a preorder, we compare the numbers of indices
`l` at which `u l` lies in a lower set, as `u` grows pointwise, and split the number of values at
most `i` into the numbers of values equal to each `j ≤ i`. Adding to a weakly decreasing integer
function on a finite linear order the number of indices above each index makes it strictly
decreasing.

## Main results

* `TauCeti.card_filter_le_card_filter_of_le`: a pointwise larger function has at most as many
  values in a lower set.
* `TauCeti.exists_card_filter_lt_card_filter`: if `u ≤ w` are distinct functions, then at some
  value `u j` of `u`, fewer values of `w` than of `u` are at most `u j`.
* `TauCeti.card_filter_le_eq_sum_card_filter_eq`: for a function with values in a finite set
  `σ`, the number of values at most `i` is the sum over `j ≤ i` in `σ` of the number of values
  equal to `j`.
* `TauCeti.strictAnti_add_card_filter_lt`: `i ↦ μ i + #{j | i < j}` is strictly decreasing for
  a weakly decreasing integer function `μ`.
* `TauCeti.card_subtype_lt_and_not`: for a downward-closed predicate `P` on a finite linear order,
  the strictly ordered pairs `(i, j)` with `P i` and `¬P j` are counted by
  `Fintype.card {i // P i} * Fintype.card {i // ¬P i}`.
* `Antitone.iff_val_lt_of_card_filter_eq`: a downward-closed predicate on `Fin N` that holds at
  exactly `k` indices holds exactly at the indices below `k`.
-/

public section

open Finset

namespace TauCeti

variable {α ι : Type*} [Fintype α]

/-- If `u ≤ w` pointwise, then `w` has at most as many values as `u` in the lower set `p`. -/
theorem card_filter_le_card_filter_of_le [Preorder ι] {u w : α → ι} (huw : u ≤ w)
    {p : ι → Prop} [DecidablePred p] (hp : Antitone p) : #{l | p (w l)} ≤ #{l | p (u l)} :=
  card_le_card (monotone_filter_right _ fun l _ hl => hp (huw l) hl)

/-- If `u ≤ w` are distinct functions, then at some value `u j` of `u`, fewer values of `w` than of
`u` are at most `u j`. -/
theorem exists_card_filter_lt_card_filter [PartialOrder ι] [DecidableLE ι]
    {u w : α → ι} (huw : u ≤ w) (hne : u ≠ w) :
    ∃ j, #{l | w l ≤ u j} < #{l | u l ≤ u j} := by
  obtain ⟨j, hlt⟩ := (Pi.lt_def.mp (lt_of_le_of_ne huw hne)).2
  exact ⟨j, card_lt_card <| (ssubset_iff_of_subset
    (monotone_filter_right _ fun l _ hl => (huw l).trans hl)).mpr
      ⟨j, by simp, by simpa using hlt.not_ge⟩⟩

/-- For a function with values in `σ`, the number of values at most `i` is the sum over the
elements `j ≤ i` of `σ` of the number of values equal to `j`. -/
theorem card_filter_le_eq_sum_card_filter_eq [Preorder ι] [DecidableEq ι] [DecidableLE ι]
    {σ : Finset ι} {u : α → ι} (hu : ∀ l, u l ∈ σ) (i : σ) :
    #{l | u l ≤ i.val} = ∑ j ∈ ({j | j ≤ i} : Finset σ), #{l | u l = j.val} := by
  rw [card_eq_sum_card_fiberwise (f := fun l => (⟨u l, hu l⟩ : σ)) (t := {j | j ≤ i})
    fun l hl => by simpa [← Subtype.coe_le_coe] using hl]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨fun h => congrArg Subtype.val h.2, fun h => ⟨h ▸ hj, Subtype.ext h⟩⟩

/-- Adding the number of larger indices to a weakly decreasing integer function makes it strictly
decreasing. -/
theorem strictAnti_add_card_filter_lt [LinearOrder α] {μ : α → ℤ} (hμ : Antitone μ) :
    StrictAnti fun i => μ i + (#{j | i < j} : ℤ) := by
  intro i i' hii'
  have hsub : filter (fun j => i' < j) univ ⊂ filter (fun j => i < j) univ :=
    (ssubset_iff_of_subset fun j hj => by simp_all [hii'.trans]).mpr
      ⟨i', by simp [hii'], by simp⟩
  have := card_lt_card hsub
  have := hμ hii'.le
  dsimp only
  omega

/-- For a downward-closed predicate `P` on a finite linear order `α`, the strictly ordered pairs
`(i, j)` with `P i` and `¬P j` are in bijection with `{i // P i} × {j // ¬P j}`. -/
theorem card_subtype_lt_and_not [LinearOrder α] {P : α → Prop} [DecidablePred P]
    (hP : Antitone P) :
    Fintype.card {p : {p : α × α // p.fst < p.snd} // P p.val.fst ∧ ¬P p.val.snd} =
      Fintype.card {i : α // P i} * Fintype.card {i : α // ¬P i} := by
  rw [← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun p ↦ (⟨p.val.val.fst, p.property.left⟩, ⟨p.val.val.snd, p.property.right⟩)
      invFun := fun q ↦ ⟨⟨(q.fst.val, q.snd.val),
        lt_of_not_ge fun h ↦ q.snd.property (hP h q.fst.property)⟩,
        q.fst.property, q.snd.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end TauCeti

/-- A downward-closed predicate on `Fin N` that holds at exactly `k` indices holds exactly at the
indices below `k`. For instance, if exactly `k` values of an antitone `f` are at least `c`, they
are the values at the indices below `k`. -/
theorem Antitone.iff_val_lt_of_card_filter_eq {N k : ℕ} {P : Fin N → Prop} [DecidablePred P]
    (hP : Antitone P) (h : #{j | P j} = k) (j : Fin N) : P j ↔ (j : ℕ) < k := by
  constructor
  · intro hj
    have hsub : Iic j ⊆ ({j | P j} : Finset (Fin N)) := fun i hi ↦ by
      simpa using hP (mem_Iic.1 hi) hj
    have := (card_le_card hsub).trans_eq h
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hPj
    have hsub : ({j | P j} : Finset (Fin N)) ⊆ Iio j := fun i hi ↦ by
      rw [mem_filter] at hi
      exact mem_Iio.2 (lt_of_not_ge fun hji ↦ hPj (hP hji hi.2))
    have := h.symm.trans_le (card_le_card hsub)
    rw [Fin.card_Iio] at this
    omega
