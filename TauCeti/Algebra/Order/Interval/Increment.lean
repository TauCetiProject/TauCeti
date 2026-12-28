/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.Group.Basic
import Mathlib.Order.Lattice

/-!
# Increments of a function over an intersection of intervals

For a function `f` on a linear order with values in an additive group, the increment of `f` over
`(a, b]` clipped at `d`, minus the same increment clipped at `c`, is the increment of `f` over the
intersection `(max a c, min b d]` of the intervals `(a, b]` and `(c, d]`. This is the identity
behind the associativity of elementary integrals. A single clipped increment is an increment that
starts at `a`.

## Main results

* `TauCeti.apply_min_sub_apply_min`: the increment over an interval clipped at a point.
* `TauCeti.apply_min_sub_apply_min_sub_apply_min_sub_apply_min`: the increment over an
  intersection of two intervals.
-/

public section

namespace TauCeti

/-- For `a ≤ b`, the increment of `f` over `(a, b]` clipped at `c` is the increment of `f` from `a`
to `max a (min b c)`. It is `0` when `c ≤ a`. -/
theorem apply_min_sub_apply_min {ι M : Type*} [LinearOrder ι] [AddGroup M] (f : ι → M) {a b : ι}
    (hab : a ≤ b) (c : ι) : f (min b c) - f (min a c) = f (max a (min b c)) - f a := by
  rcases le_total a c with h | h
  · rw [max_eq_right (le_min hab h), min_eq_left h]
  · rw [min_eq_right (h.trans hab), min_eq_right h, max_eq_left h, sub_self, sub_self]

/-- The increment of `f` over `(a, b]` clipped at `d`, minus its increment over `(a, b]` clipped at
`c`, is the increment of `f` over the intersection `(max a c, min b d]` of `(a, b]` and `(c, d]`,
and `0` when `max a c ≤ min b d` fails. -/
theorem apply_min_sub_apply_min_sub_apply_min_sub_apply_min {ι M : Type*} [LinearOrder ι]
    [AddGroup M] (f : ι → M) {a b c d : ι} (hab : a ≤ b) (hcd : c ≤ d) :
    f (min b d) - f (min a d) - (f (min b c) - f (min a c)) =
      if max a c ≤ min b d then f (min b d) - f (max a c) else 0 := by
  split_ifs with h
  · obtain ⟨had, hcb⟩ : a ≤ d ∧ c ≤ b :=
      ⟨(le_max_left a c).trans (h.trans (min_le_right b d)),
        (le_max_right a c).trans (h.trans (min_le_left b d))⟩
    rw [min_eq_left had, min_eq_right hcb]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, max_eq_right hac, sub_sub_sub_cancel_right]
    · rw [min_eq_right hca, max_eq_left hca, sub_self, sub_zero]
  · rcases le_total d a with hda | had
    · rw [min_eq_right (hda.trans hab), min_eq_right hda, min_eq_right (hcd.trans (hda.trans hab)),
        min_eq_right (hcd.trans hda), sub_self, sub_self, sub_self]
    · have hbc : b ≤ c := le_of_not_ge fun hcb ↦
        h (max_le (le_min hab had) (le_min hcb hcd))
      rw [min_eq_left (hbc.trans hcd), min_eq_left had, min_eq_left hbc,
        min_eq_left (hab.trans hbc), sub_self]

end TauCeti
