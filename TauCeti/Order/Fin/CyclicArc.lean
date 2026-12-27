/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Cyclic arcs between selected positions of a finite ordinal

An order embedding into `Fin m` selects positions in increasing order. Adjoin the endpoint
`m` to measure the last arc. When the first selected position is zero, advancing by the
length of the last arc wraps back to zero. A tuple of values along an arc can also be
extended by appending one value.
-/

public section

namespace OrderEmbedding

open Fin.NatCast

variable {m t : ℕ}

/-- The underlying value of the selected position at index `q`, or the final endpoint `m`
when `q` is past the selected positions. -/
def cyclicArcEnd (f : Fin t ↪o Fin m) (q : ℕ) : ℕ :=
  if hq : q < t then (f ⟨q, hq⟩).val else m

/-- Below `t`, the endpoint at index `q` is the underlying value of the selected position. -/
@[simp]
theorem cyclicArcEnd_of_lt (f : Fin t ↪o Fin m) {q : ℕ} (hq : q < t) :
    f.cyclicArcEnd q = (f ⟨q, hq⟩).val := by
  simp [cyclicArcEnd, hq]

/-- At or beyond `t`, the endpoint is `m`. -/
@[simp]
theorem cyclicArcEnd_of_le (f : Fin t ↪o Fin m) {q : ℕ} (hq : t ≤ q) :
    f.cyclicArcEnd q = m := by
  simp [cyclicArcEnd, Nat.not_lt.mpr hq]

/-- The distance from the selected position `f r` to the next endpoint. -/
def cyclicArcLength (f : Fin t ↪o Fin m) (r : Fin t) : ℕ :=
  f.cyclicArcEnd (r.val + 1) - (f r).val

/-- The length of an arc is its final endpoint minus its starting position. -/
theorem cyclicArcLength_def (f : Fin t ↪o Fin m) (r : Fin t) :
    f.cyclicArcLength r = f.cyclicArcEnd (r.val + 1) - (f r).val := (rfl)

/-- Every arc has length at least one. -/
theorem one_le_cyclicArcLength (f : Fin t ↪o Fin m) (r : Fin t) :
    1 ≤ f.cyclicArcLength r := by
  dsimp only [cyclicArcLength, cyclicArcEnd]
  split_ifs with h
  · have hlt : f r < f ⟨r.val + 1, h⟩ := f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
    omega
  · have := (f r).isLt
    omega

/-- If at least two positions are selected and the first is zero, each arc is shorter than
the entire cycle. -/
theorem cyclicArcLength_lt [NeZero m] [NeZero t] (f : Fin t ↪o Fin m) (ht : 2 ≤ t)
    (hf0 : f 0 = 0) (r : Fin t) : f.cyclicArcLength r < m := by
  dsimp only [cyclicArcLength, cyclicArcEnd]
  split_ifs with h
  · have := (f ⟨r.val + 1, h⟩).isLt
    omega
  · have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, Fin.val_zero] at h; omega
    have hlt : f 0 < f r := f.strictMono (Fin.pos_iff_ne_zero.mpr hr0)
    rw [hf0] at hlt
    have : 0 < (f r).val := hlt
    omega

/-- Adding the arc length to its starting position advances to the next selected position,
including the step back to zero. -/
theorem add_cyclicArcLength [NeZero m] [NeZero t] (f : Fin t ↪o Fin m)
    (hf0 : f 0 = 0) (r : Fin t) :
    f r + (f.cyclicArcLength r : Fin m) = f (r + 1) := by
  dsimp only [cyclicArcLength, cyclicArcEnd]
  split_ifs with hr
  · have hr_eq : (r + 1 : Fin t) = ⟨r.val + 1, hr⟩ := Fin.ext (Fin.val_add_one_of_lt' hr)
    have hle : (f r).val ≤ (f ⟨r.val + 1, hr⟩).val :=
      f.le_iff_le.mpr (Fin.le_def.mpr (Nat.le_succ _))
    rw [hr_eq]
    ext
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.add_sub_cancel' hle,
      Nat.mod_eq_of_lt (f ⟨r.val + 1, hr⟩).isLt]
  · rw [(Fin.add_one_eq_zero_iff r).mpr (by have := r.isLt; omega), hf0]
    ext
    rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.add_sub_cancel' (f r).isLt.le,
      Nat.mod_self, Fin.val_zero]

/-- Adding an offset smaller than the arc length does not wrap around `Fin m`. -/
theorem val_add_of_lt_cyclicArcLength [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {s : ℕ}
    (hs : s < f.cyclicArcLength r) :
    ((f r + (s : Fin m) : Fin m) : ℕ) = (f r).val + s := by
  have hbound : (f r).val + s < m := by
    dsimp only [cyclicArcLength, cyclicArcEnd] at hs
    split_ifs at hs with h
    · have := (f ⟨r.val + 1, h⟩).isLt
      omega
    · omega
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt hbound]

/-- A position strictly inside an arc is outside the range of the embedding. -/
theorem add_notMem_range_of_lt_cyclicArcLength [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t)
    {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < f.cyclicArcLength r) :
    f r + (s : Fin m) ∉ Set.range f := by
  rintro ⟨r', hr'⟩
  have hval := f.val_add_of_lt_cyclicArcLength r hs2
  rw [← hr'] at hval
  have hlt : f r < f r' := Fin.lt_def.mpr (by rw [hval]; omega)
  have hrlt : r < r' := f.lt_iff_lt.mp hlt
  dsimp only [cyclicArcLength, cyclicArcEnd] at hs2
  split_ifs at hs2 with h
  · have hle : (⟨r.val + 1, h⟩ : Fin t) ≤ r' := Fin.le_def.mpr hrlt
    have hfle : (f ⟨r.val + 1, h⟩).val ≤ (f r').val := f.le_iff_le.mpr hle
    omega
  · have := r'.isLt
    have := Fin.lt_def.mp hrlt
    omega

/-- In an arc of length at least two, at least one of two successive positions is unselected. -/
theorem notMem_range_or_notMem_range_of_succ_offsets [NeZero m] (f : Fin t ↪o Fin m)
    (r : Fin t) (hL : 2 ≤ f.cyclicArcLength r) (j : Fin (f.cyclicArcLength r)) :
    f r + (j.val : Fin m) ∉ Set.range f ∨ f r + ((j.val + 1 : ℕ) : Fin m) ∉ Set.range f := by
  by_cases hj : j.val = 0
  · exact Or.inr (f.add_notMem_range_of_lt_cyclicArcLength r (by omega) (by omega))
  · exact Or.inl (f.add_notMem_range_of_lt_cyclicArcLength r (by omega) j.isLt)

/-- Of two distinct offsets that are nonconsecutive in the cyclic order on an arc's offsets,
at least one gives an unselected position. -/
theorem notMem_range_or_notMem_range_of_nonconsecutive_offsets [NeZero m] (f : Fin t ↪o Fin m)
    (r : Fin t) {i j : Fin (f.cyclicArcLength r + 1)} (hne : i ≠ j)
    (hij : j ≠ i + 1) (hji : i ≠ j + 1) :
    f r + (i.val : Fin m) ∉ Set.range f ∨ f r + (j.val : Fin m) ∉ Set.range f := by
  by_contra! hmem
  have endpoint (a : Fin (f.cyclicArcLength r + 1)) (ha : f r + (a.val : Fin m) ∈ Set.range f) :
      a = 0 ∨ a = Fin.last (f.cyclicArcLength r) := by
    by_cases h0 : a.val = 0
    · exact Or.inl (Fin.ext h0)
    · refine Or.inr (by_contra fun hl ↦ ?_)
      exact f.add_notMem_range_of_lt_cyclicArcLength r (by omega) (Fin.val_lt_last hl) ha
  rcases endpoint i hmem.1 with rfl | rfl <;> rcases endpoint j hmem.2 with rfl | rfl
  · exact hne rfl
  · exact hji (Fin.last_add_one _).symm
  · exact hij (Fin.last_add_one _).symm
  · exact hne rfl

/-- The values of `v` along the arc at `r`, including both endpoints, followed by `x`. -/
def cyclicArcSnoc [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {α : Type*}
    (v : Fin m → α) (x : α) : Fin (f.cyclicArcLength r + 2) → α :=
  Fin.snoc (fun j ↦ v (f r + (j.val : Fin m))) x

/-- The extended arc tuple is `Fin.snoc` applied to the values along the arc. -/
theorem cyclicArcSnoc_def [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {α : Type*}
    (v : Fin m → α) (x : α) :
    f.cyclicArcSnoc r v x = Fin.snoc (fun j ↦ v (f r + (j.val : Fin m))) x := (rfl)

/-- Every original offset gives the corresponding value on the arc. -/
@[simp]
theorem cyclicArcSnoc_castSucc [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {α : Type*}
    (v : Fin m → α) (x : α) (j : Fin (f.cyclicArcLength r + 1)) :
    f.cyclicArcSnoc r v x j.castSucc = v (f r + (j.val : Fin m)) := by
  simp [cyclicArcSnoc]

/-- The first value in the extended tuple is the starting value on the arc. -/
@[simp]
theorem cyclicArcSnoc_zero [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {α : Type*}
    (v : Fin m → α) (x : α) : f.cyclicArcSnoc r v x 0 = v (f r) := by
  simp [cyclicArcSnoc]

/-- The last value in the extended tuple is the appended value. -/
@[simp]
theorem cyclicArcSnoc_last [NeZero m] (f : Fin t ↪o Fin m) (r : Fin t) {α : Type*}
    (v : Fin m → α) (x : α) : f.cyclicArcSnoc r v x (Fin.last (f.cyclicArcLength r + 1)) = x := by
  simp [cyclicArcSnoc]

/-- When the first selected position is zero, the value before the appended one is the
value at the next selected position. -/
theorem cyclicArcSnoc_castSucc_last [NeZero m] [NeZero t] (f : Fin t ↪o Fin m) (hf0 : f 0 = 0)
    (r : Fin t) {α : Type*} (v : Fin m → α) (x : α) :
    f.cyclicArcSnoc r v x (Fin.last (f.cyclicArcLength r)).castSucc = v (f (r + 1)) := by
  rw [cyclicArcSnoc_castSucc, Fin.val_last, f.add_cyclicArcLength hf0 r]

/-- If the arc is shorter than the entire cycle, its offsets, including the final endpoint,
give distinct positions. -/
theorem injective_add_natCast_le_cyclicArcLength [NeZero m] [NeZero t] (f : Fin t ↪o Fin m)
    (ht : 2 ≤ t) (hf0 : f 0 = 0) (r : Fin t) :
    Function.Injective (fun j : Fin (f.cyclicArcLength r + 1) ↦ f r + (j.val : Fin m)) := by
  intro i j hij
  have hm := f.cyclicArcLength_lt ht hf0 r
  have hval := congrArg Fin.val (add_left_cancel hij)
  apply Fin.ext
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hm),
    Nat.mod_eq_of_lt (j.isLt.trans_le hm)] using hval

/-- Two offsets from the same arc that are consecutive modulo the entire cycle are also
consecutive modulo the number of offsets. -/
theorem eq_add_one_of_natCast_eq_add_one [NeZero m] [NeZero t] (f : Fin t ↪o Fin m)
    (ht : 2 ≤ t) (hf0 : f 0 = 0) (r : Fin t) {i j : Fin (f.cyclicArcLength r + 1)}
    (h : (j.val : Fin m) = (i.val : Fin m) + 1) : j = i + 1 := by
  have hm := f.cyclicArcLength_lt ht hf0 r
  rw [← finRotate_apply] at h ⊢
  simp only [Fin.ext_iff, Fin.coe_finRotate_eq_ite, Fin.val_natCast,
    Nat.mod_eq_of_lt (i.isLt.trans_le hm), Nat.mod_eq_of_lt (j.isLt.trans_le hm)] at h ⊢
  split_ifs at h ⊢ <;> omega

end OrderEmbedding
