/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic

/-!
# Order and the real part of extended reals

`EReal.abs_le_abs_toReal_add_abs` bounds a real number squeezed between an extended real `a ≠ ⊥`
and a real `M`: it satisfies `|b| ≤ |a.toReal| + |M|`. This is the domination used to pass
integrals of approximations from above of a function with values in `[-∞, ∞)` to the limit.

`EReal.image_coe_preimage_Ioo` says that every open interval of `EReal` is the image of the set of
real numbers in it, whatever its ends are; Mathlib's `EReal.image_coe_Ioo` and its variants treat
real and infinite ends one at a time.
-/

public section

namespace EReal

open Set

/-- A real `b` between an extended real `a ≠ ⊥` and a real `M` satisfies
`|b| ≤ |a.toReal| + |M|`. -/
theorem abs_le_abs_toReal_add_abs {a : EReal} {b M : ℝ} (ha : a ≠ ⊥) (hab : a ≤ b)
    (hbM : b ≤ M) : |b| ≤ |a.toReal| + |M| := by
  rw [← coe_toReal (ne_top_of_le_ne_top (coe_ne_top b) hab) ha, EReal.coe_le_coe_iff] at hab
  exact (abs_le_max_abs_abs hab hbM).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

/-- An open interval of `EReal` contains neither `⊥` nor `⊤`, so it is the image of the set of real
numbers in it. -/
theorem image_coe_preimage_Ioo (a b : EReal) :
    Real.toEReal '' (Real.toEReal ⁻¹' Ioo a b) = Ioo a b :=
  image_preimage_eq_of_subset <| range_coe_eq_Ioo ▸ Ioo_subset_Ioo bot_le le_top

end EReal
