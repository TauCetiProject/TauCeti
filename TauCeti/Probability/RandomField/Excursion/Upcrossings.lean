/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Upcrossings of a level by a real function

An *upcrossing* of the level `u` by a function `g : ℝ → ℝ` is a point `t` with `g t = u` such that
`g < u` just before `t` and `u < g` just after `t`. The upcrossings in `[0, T]` are the points
which Rice's formula counts for the paths of a random process, and they mark the left ends of the
components of the excursion set `{t | u ≤ g t}`.

The definition is by the signs of `g - u` on the two sides of `t`, not by the sign of a
derivative: `t = 1` is an upcrossing of `u` by `u + (t - 1) ^ 3`, where the derivative vanishes,
and the tangency point `t = 1` of `u - (t - 1) ^ 2` is not an upcrossing. Adler and Taylor ask for
`g t = u` and `0 < g' t`; the two definitions agree on differentiable paths which have no point
with `g t = u` and `g' t = 0`: a point of the level with positive derivative is an upcrossing
(`mem_upcrossings_of_hasDerivAt`), and the derivative at an upcrossing is nonnegative
(`nonneg_of_hasDerivAt_of_mem_upcrossings`).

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
* `TauCeti.LevelCrossing.mem_upcrossings_of_hasDerivAt`,
  `TauCeti.LevelCrossing.nonneg_of_hasDerivAt_of_mem_upcrossings`: comparison with the
  derivative.
* `TauCeti.LevelCrossing.upcrossings_mono`, `TauCeti.LevelCrossing.upcrossings_of_neg`: the set
  grows with `T` and is empty for `T < 0`.
* `TauCeti.LevelCrossing.upcrossings_const`: a constant function has no upcrossings.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in
  Mathematics, Springer, 2007, Section 11.1, p. 263.
-/

public section

open Filter Set Topology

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

/-- A constant function has no upcrossings. -/
@[simp]
theorem upcrossings_const (c u T : ℝ) : upcrossings (fun _ ↦ c) u T = ∅ := by
  refine subset_empty_iff.1 fun t ht ↦ ?_
  obtain ⟨-, hc, ε, hε, hleft, -⟩ := mem_upcrossings.1 ht
  obtain ⟨s, hs⟩ := exists_between (sub_lt_self t hε)
  exact (hleft s hs).ne hc

/-- A point of `[0, T]` on the level `u` at which `g` has a positive derivative is an upcrossing
of `u`. -/
theorem mem_upcrossings_of_hasDerivAt {g' : ℝ} (ht : t ∈ Icc 0 T) (hgt : g t = u)
    (hd : HasDerivAt g g' t) (hpos : 0 < g') : t ∈ upcrossings g u T := by
  obtain ⟨a, ha, hleft⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (hd.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos hpos)
  obtain ⟨b, hb, hright⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hd.hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hpos)
  refine mem_upcrossings.2
    ⟨ht, hgt, min (t - a) (b - t), lt_min (sub_pos.2 ha) (sub_pos.2 hb),
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← hgt]
    exact hleft ⟨by linarith [min_le_left (t - a) (b - t), hs.1], hs.2⟩
  · rw [← hgt]
    exact hright ⟨hs.1, by linarith [min_le_right (t - a) (b - t), hs.2]⟩

/-- The derivative of `g` at an upcrossing is nonnegative. -/
theorem nonneg_of_hasDerivAt_of_mem_upcrossings {g' : ℝ} (hd : HasDerivAt g g' t)
    (ht : t ∈ upcrossings g u T) : 0 ≤ g' := by
  obtain ⟨-, hgt, ε, hε, -, hright⟩ := mem_upcrossings.1 ht
  refine le_of_not_gt fun hneg ↦ ?_
  obtain ⟨s, hs, hst⟩ := (hd.hasDerivWithinAt.eventually_lt_of_neg hneg |>.and
    (Ioo_mem_nhdsGT (show t < t + ε by linarith))).exists
  exact (hright s hst).not_gt (hgt ▸ hs)

end LevelCrossing

end TauCeti
