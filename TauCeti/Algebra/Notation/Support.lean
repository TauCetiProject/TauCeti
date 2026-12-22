/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Functions whose support lies in a set

For a set `s ⊆ ι`, the functions `f : ι → M` whose multiplicative support lies in `s` are those
equal to `1` off `s`, and those whose support lies strictly in `s` are moreover equal to `1` at
some point of `s`. The additive versions read `0` for `1`.

## Main results

* `Function.preimage_mulSupport_Iic`, `Function.preimage_support_Iic`: the functions whose
  support lies in `s`.
* `Function.preimage_mulSupport_Iio`, `Function.preimage_support_Iio`: the functions whose
  support lies strictly in `s`.
-/

public section

open Set

variable {ι M : Type*} [One M]

namespace Function

/-- If the multiplicative support of `f` lies in `[a, b]`, then either `f = 1` or `a ≤ b`. -/
@[to_additive /-- If the support of `f` lies in `[a, b]`, then either `f = 0` or `a ≤ b`. -/]
theorem eq_one_or_le_of_mulSupport_subset_Icc [Preorder ι] {a b : ι} {f : ι → M}
    (hs : mulSupport f ⊆ Icc a b) : f = 1 ∨ a ≤ b :=
  or_iff_not_imp_left.mpr fun hne ↦ nonempty_Icc.mp ((mulSupport_nonempty_iff.mpr hne).mono hs)

/-- The functions whose multiplicative support lies in `s` are those equal to `1` off `s`. -/
@[to_additive /-- The functions whose support lies in `s` are those vanishing off `s`. -/]
theorem preimage_mulSupport_Iic (s : Set ι) :
    (mulSupport : (ι → M) → Set ι) ⁻¹' Iic s = {f | ∀ i ∉ s, f i = 1} := by
  ext f
  exact mulSupport_subset_iff'

/-- The functions whose multiplicative support lies strictly in `s` are those equal to `1` off `s`
and at some point of `s`. -/
@[to_additive /-- The functions whose support lies strictly in `s` are those vanishing off `s` and
at some point of `s`. -/]
theorem preimage_mulSupport_Iio (s : Set ι) :
    (mulSupport : (ι → M) → Set ι) ⁻¹' Iio s = {f | (∀ i ∉ s, f i = 1) ∧ ∃ i ∈ s, f i = 1} := by
  ext f
  simp [lt_iff_le_not_ge, subset_def, not_imp_comm]

end Function
