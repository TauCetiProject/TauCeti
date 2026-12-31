/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.UpperLower.Basic

/-!
# Bounds and monotonicity of indicators

In an ordered type with `0 ≤ 1`, the indicator `s.indicator 1` of a set `s` takes values between
`0` and `1`. This is how a set indicator becomes a function with values in `[0, 1]`, for example
a probability of membership. For `0 ≤ y ≤ 1`, the deviation `|𝟙_s x - y|` of such an indicator
from `y` is `1 - y` on `s` and `y` off `s`.

The indicator of an upper set `s` is monotone when the function is monotone and nonnegative on `s`.
Dually, the indicator of a lower set `s` is antitone when the function is antitone and nonnegative
on `s`.

## Main results

* `Set.indicator_one_nonneg`: `0 ≤ s.indicator 1 a`.
* `Set.indicator_one_le_one`: `s.indicator 1 a ≤ 1`.
* `Set.indicator_one_mem_Icc`: `s.indicator 1 a ∈ [0, 1]`.
* `Set.abs_indicator_one_le_one`: `|s.indicator 1 a| ≤ 1`.
* `Set.abs_indicator_one_sub_of_mem_Icc`: `|s.indicator 1 x - y| = if x ∈ s then 1 - y else y`
  for `y ∈ [0, 1]`.
* `IsUpperSet.monotone_indicator`: the indicator of an upper set `s` of a function which is monotone
  and nonnegative on `s` is monotone.
* `IsLowerSet.antitone_indicator`: the indicator of a lower set `s` of a function which is antitone
  and nonnegative on `s` is antitone.
-/

public section

namespace Set

section ZeroLEOne

variable {α M : Type*} [Zero M] [One M] [Preorder M] [ZeroLEOneClass M]

/-- The indicator of a set with value one is nonnegative. -/
theorem indicator_one_nonneg (s : Set α) (a : α) : 0 ≤ s.indicator (1 : α → M) a :=
  indicator_nonneg (fun _ _ => zero_le_one) a

/-- The indicator of a set with value one is at most one. -/
theorem indicator_one_le_one (s : Set α) (a : α) : s.indicator (1 : α → M) a ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) a

/-- The indicator of a set with value one takes values in `[0, 1]`. -/
theorem indicator_one_mem_Icc (s : Set α) (a : α) : s.indicator (1 : α → M) a ∈ Icc 0 1 :=
  ⟨indicator_one_nonneg s a, indicator_one_le_one s a⟩

end ZeroLEOne

/-- The indicator of a set with value one has absolute value at most one. -/
theorem abs_indicator_one_le_one {α R : Type*} [AddGroup R] [Lattice R] [AddLeftMono R] [One R]
    [ZeroLEOneClass R] (s : Set α) (a : α) : |s.indicator (1 : α → R) a| ≤ 1 :=
  (abs_of_nonneg (indicator_one_nonneg s a)).trans_le (indicator_one_le_one s a)

section Abs

variable {α R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] [One R]

/-- For `0 ≤ y ≤ 1`, `|𝟙_s x - y|` is `1 - y` on `s` and `y` off `s`. -/
theorem abs_indicator_one_sub_of_mem_Icc (s : Set α) (x : α) [Decidable (x ∈ s)] {y : R}
    (hy : y ∈ Icc 0 1) :
    |s.indicator 1 x - y| = if x ∈ s then 1 - y else y := by
  by_cases hx : x ∈ s
  · simp [hx, abs_of_nonneg (sub_nonneg.2 hy.2)]
  · simp [hx, abs_of_nonneg hy.1]

end Abs

end Set

/-- If `f` is monotone and nonnegative on an upper set `s`, then `s.indicator f` is monotone. -/
theorem IsUpperSet.monotone_indicator {α M : Type*} [Preorder α] [Preorder M] [Zero M] {s : Set α}
    (hs : IsUpperSet s) {f : α → M} (hf : MonotoneOn f s) (hf_nonneg : ∀ a ∈ s, 0 ≤ f a) :
    Monotone (s.indicator f) := by
  intro a b hab
  by_cases ha : a ∈ s
  · simpa [ha, hs hab ha] using hf ha (hs hab ha) hab
  · simpa [ha] using Set.indicator_nonneg hf_nonneg b

/-- If `f` is antitone and nonnegative on a lower set `s`, then `s.indicator f` is antitone. -/
theorem IsLowerSet.antitone_indicator {α M : Type*} [Preorder α] [Preorder M] [Zero M] {s : Set α}
    (hs : IsLowerSet s) {f : α → M} (hf : AntitoneOn f s) (hf_nonneg : ∀ a ∈ s, 0 ≤ f a) :
    Antitone (s.indicator f) :=
  (hs.toDual.monotone_indicator hf.dual_left hf_nonneg).dual_left
