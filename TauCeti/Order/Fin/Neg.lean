/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Fin.Basic

import Mathlib.Order.WellFounded
import TauCeti.Data.Fin.Rev

/-!
# Negation in `Fin n` and the order

Negation in the cyclic group `Fin n` fixes `0` and reverses the order of the nonzero elements. So if
the set of values of a strictly increasing `b : Fin r → Fin h` is stable under negation, negation
permutes the values by a reflection of `Fin r`: it is `j ↦ -j` if `0` is the first value, and the
order reversal `j ↦ -j - 1` otherwise.

## Main results

* `Fin.neg_lt_neg_of_val_ne_zero`: negation reverses the order of the nonzero elements.
* `StrictMono.neg_apply_neg_sub`: for strictly increasing `b`, the map `j ↦ -b (-j - δ)` is strictly
  increasing, where `δ = 0` if `b 0 = 0` and `δ = 1` otherwise.
* `StrictMono.apply_neg_sub_eq_neg`: if moreover the values of `b` are stable under negation, then
  `b (-i - δ) = -b i`.
-/

public section

/-- Negation in the cyclic group `Fin n` reverses the order of the nonzero elements. -/
theorem Fin.neg_lt_neg_of_val_ne_zero {n : ℕ} {x y : Fin n} (hx : x.val ≠ 0) (hxy : x < y) :
    -y < -x := by
  have := y.neZero
  simp only [Fin.lt_def, Fin.val_neg, Fin.ext_iff, Fin.val_zero] at *
  split_ifs <;> omega

variable {r h : ℕ} [NeZero r] {b : Fin r → Fin h}

/-- For a strictly increasing `b`, the map `j ↦ -b (-j - δ)` is strictly increasing, where `δ = 0`
if `b 0 = 0` and `δ = 1` otherwise. -/
theorem StrictMono.neg_apply_neg_sub (hb : StrictMono b) : StrictMono fun j ↦
    -b (-j - Fin.ofNat r (if (b 0).val = 0 then 0 else 1)) := by
  intro j j' hj
  have : NeZero h := (b 0).neZero
  by_cases h0 : (b 0).val = 0
  · have hpos {i : Fin r} (hi : i ≠ 0) : (b i).val ≠ 0 := by
      have := Fin.lt_def.1 (hb (Fin.pos_iff_ne_zero.2 hi))
      omega
    have hj' : -j' ≠ 0 := neg_ne_zero.2 (Fin.pos_iff_ne_zero.1 ((Fin.zero_le j).trans_lt hj))
    simp only [h0, ite_true, Fin.ofNat_zero, sub_zero]
    by_cases hj0 : j = 0
    · have hb0 : b 0 = 0 := Fin.ext (by simpa using h0)
      rw [hj0, neg_zero, hb0, neg_zero, Fin.pos_iff_ne_zero, neg_ne_zero]
      exact fun h ↦ hpos hj' (by simp [h])
    · exact Fin.neg_lt_neg_of_val_ne_zero (hpos hj')
        (hb (Fin.neg_lt_neg_of_val_ne_zero (fun h ↦ hj0 (Fin.ext (by simpa using h))) hj))
  · simp only [h0, ite_false, Fin.neg_sub_ofNat_one]
    have := Fin.le_def.1 (hb.monotone (Fin.zero_le j'.rev))
    exact Fin.neg_lt_neg_of_val_ne_zero (by omega) (hb (Fin.rev_lt_rev.2 hj))

/-- If the values of a strictly increasing `b : Fin r → Fin h` are stable under negation, then
`-b i` is the value of `b` at `-i` if `b 0 = 0`, and at `-i - 1` otherwise. -/
theorem StrictMono.apply_neg_sub_eq_neg (hb : StrictMono b) (hdual : ∀ i, ∃ j, b j = -b i)
    (i : Fin r) : b (-i - Fin.ofNat r (if (b 0).val = 0 then 0 else 1)) = -b i := by
  have : NeZero h := (b 0).neZero
  -- `j ↦ -b (-j - c)` is another strictly increasing enumeration of the values of `b`
  have hf := hb.neg_apply_neg_sub
  set c := Fin.ofNat r (if (b 0).val = 0 then 0 else 1)
  have hrange : Set.range (fun j ↦ -b (-j - c)) = Set.range b := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun j ↦ hdual _)
      (Set.range_subset_iff.2 fun j ↦ ?_)
    obtain ⟨j', hj'⟩ := hdual j
    exact ⟨-j' - c, by simp [hj']⟩
  rw [← neg_eq_iff_eq_neg]
  exact congrFun ((hf.range_inj_of_wellFoundedLT hb).1 hrange) i
