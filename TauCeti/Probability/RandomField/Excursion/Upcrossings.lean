/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.LinearOrder

/-!
# Upcrossings of a level by a real function

An *upcrossing* of the level `u` by a function `g : ℝ → ℝ` is a point `t` with `g t = u` such that
`g < u` just before `t` and `u < g` just after `t`. The upcrossings in `[0, T]` are the points
which Rice's formula counts for the paths of a random process, and they mark the left ends of the
components of the excursion set `{t | u ≤ g t}`.

The definition is by the signs of `g - u` on the two sides of `t`, not by the sign of a
derivative: `t = 1` is an upcrossing of `u` by `u + (t - 1) ^ 3`, where the derivative vanishes,
and the tangency point `t = 1` of `u - (t - 1) ^ 2` is not an upcrossing. Adler and Taylor ask for
`g t = u` and `0 < g' t`; the two definitions agree on paths which have no point with `g t = u`
and `g' t = 0`.

The declarations are in the namespace `TauCeti.LevelCrossing`, to keep them apart from Mathlib's
`MeasureTheory.upcrossings`, the number of upcrossings of an interval by a discrete-time process.

## Main declarations

* `TauCeti.LevelCrossing.upcrossings g u T`: the set of upcrossings of the level `u` by `g` in
  `[0, T]`.

## Main results

* `TauCeti.LevelCrossing.mem_upcrossings`: the defining property.
* `TauCeti.LevelCrossing.upcrossings_subset_Icc`,
  `TauCeti.LevelCrossing.apply_eq_of_mem_upcrossings`: upcrossings lie in `[0, T]` and on the
  level `u`.
* `TauCeti.LevelCrossing.upcrossings_mono`, `TauCeti.LevelCrossing.upcrossings_of_neg`: the set
  grows with `T` and is empty for `T < 0`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in
  Mathematics, Springer, 2007, Section 11.1, p. 263.
-/

public section

open Set

namespace TauCeti

namespace LevelCrossing

/-- The **upcrossings** of the level `u` by `g` in `[0, T]`: the points `t` of `[0, T]` with
`g t = u` such that `g < u` on an interval just before `t` and `u < g` on an interval just after
`t`. The two intervals need not lie in `[0, T]`. -/
def upcrossings (g : ℝ → ℝ) (u T : ℝ) : Set ℝ :=
  {t ∈ Icc 0 T | g t = u ∧ ∃ ε > 0, (∀ s ∈ Ioo (t - ε) t, g s < u) ∧ ∀ s ∈ Ioo t (t + ε), u < g s}

variable {g : ℝ → ℝ} {u T T' t : ℝ}

/-- The defining property of an upcrossing. -/
@[simp]
theorem mem_upcrossings :
    t ∈ upcrossings g u T ↔ t ∈ Icc 0 T ∧ g t = u ∧
      ∃ ε > 0, (∀ s ∈ Ioo (t - ε) t, g s < u) ∧ ∀ s ∈ Ioo t (t + ε), u < g s :=
  Iff.rfl

/-- The upcrossings in `[0, T]` lie in `[0, T]`. -/
theorem upcrossings_subset_Icc (g : ℝ → ℝ) (u T : ℝ) : upcrossings g u T ⊆ Icc 0 T :=
  fun _ ht ↦ (mem_upcrossings.1 ht).1

/-- The function takes the value `u` at an upcrossing of the level `u`. -/
theorem apply_eq_of_mem_upcrossings (ht : t ∈ upcrossings g u T) : g t = u :=
  (mem_upcrossings.1 ht).2.1

/-- The set of upcrossings in `[0, T]` grows with `T`. -/
theorem upcrossings_mono (g : ℝ → ℝ) (u : ℝ) (hT : T ≤ T') :
    upcrossings g u T ⊆ upcrossings g u T' :=
  fun _ ht ↦ mem_upcrossings.2
    ⟨Icc_subset_Icc_right hT (mem_upcrossings.1 ht).1, (mem_upcrossings.1 ht).2⟩

/-- There are no upcrossings in `[0, T]` for `T < 0`. -/
@[simp]
theorem upcrossings_of_neg (g : ℝ → ℝ) (u : ℝ) (hT : T < 0) : upcrossings g u T = ∅ :=
  subset_empty_iff.1 fun _ ht ↦ (Icc_eq_empty hT.not_ge).subset (mem_upcrossings.1 ht).1

end LevelCrossing

end TauCeti
