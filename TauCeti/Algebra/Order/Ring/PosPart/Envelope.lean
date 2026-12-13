/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Tactic.LinearCombination

/-!
# Affine envelopes of `z ↦ max 0 z` on an interval

The function `z ↦ max 0 z` (the positive part, or ReLU) has simple affine upper and lower bounds
on an interval `[l, u]`. This file proves them. The facts about the upper chord hold over any
linearly ordered field. The lower line bound `TauCeti.mul_le_max_zero` needs only a linear order
with a monotone multiplication, a zero and a one, and its converse holds over any linearly ordered
ring.

For `l < 0 < u` the *upper chord* `z ↦ u / (u - l) * (z - l)` is the line through `(l, 0)` and
`(u, u)`. It lies above `max 0 z` on `[l, u]`, and it meets `max 0 z` exactly at the two
endpoints. At each point of `[l, u]` it lies below every affine function that lies above
`max 0 z` on `[l, u]`. The *lower lines* `z ↦ α * z` with `α ∈ [0, 1]` lie below `max 0 z`
everywhere, and they are the only lines through the origin that lie below `max 0 z` on `[l, u]`.

## Main declarations

* `TauCeti.max_zero_le_chord`: the upper chord lies above `max 0 z` on `[l, u]`.
* `TauCeti.chord_eq_max_zero_iff`: for `l < 0 < u`, the upper chord meets `max 0 z` exactly at
  `l` and at `u`.
* `TauCeti.chord_le_of_nonneg_of_le`: at each point of `[l, u]`, the upper chord lies below
  every affine function `z ↦ c * z + d` with `0 ≤ c * l + d` and `u ≤ c * u + d`, thus below
  every affine upper bound of `max 0 z` on `[l, u]`.
* `TauCeti.mul_le_max_zero`: `α * z ≤ max 0 z` for `α ∈ [0, 1]`.
* `TauCeti.forall_mul_le_max_zero_iff`: for `l < 0 < u`, the line `z ↦ α * z` lies below
  `max 0 z` on `[l, u]` if and only if `α ∈ [0, 1]`.

## References

* E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer
  adversarial polytope*, ICML 2018, arXiv:1711.00851, eq. (3), for the upper chord.
* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866,
  Section 3.2 and Table 3, for the lower lines.
-/

public section

open Set AffineMap

namespace TauCeti

section LowerLine

variable {R : Type*} [LinearOrder R] {l u α : R}

/-! ### The lower lines -/

/-- The line `z ↦ α * z` lies below `max 0 z` for every slope `α ∈ [0, 1]`. -/
theorem mul_le_max_zero [MulZeroOneClass R] [MulPosMono R] [PosMulMono R] (hα : α ∈ Icc 0 1)
    (z : R) : α * z ≤ max 0 z := by
  rcases le_total 0 z with hz | hz
  · exact (mul_le_of_le_one_left hz hα.2).trans (le_max_right 0 z)
  · exact (mul_nonpos_of_nonneg_of_nonpos hα.1 hz).trans (le_max_left 0 z)

/-- For `l < 0 < u`, the line `z ↦ α * z` lies below `max 0 z` on `[l, u]` if and only if
`α ∈ [0, 1]`. -/
theorem forall_mul_le_max_zero_iff [Ring R] [IsStrictOrderedRing R] (hl : l < 0) (hu : 0 < u) :
    (∀ z ∈ Icc l u, α * z ≤ max 0 z) ↔ α ∈ Icc 0 1 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun hα z _ => mul_le_max_zero hα z⟩
  · have h' := h l ⟨le_rfl, (hl.trans hu).le⟩
    rw [max_eq_left hl.le] at h'
    exact nonneg_of_mul_nonpos_left h' hl
  · have h' := h u ⟨(hl.trans hu).le, le_rfl⟩
    rw [max_eq_right hu.le] at h'
    exact (mul_le_iff_le_one_left hu).mp h'

end LowerLine

/-! ### The upper chord -/

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {l u z c d : 𝕜}

/-- A point `z ∈ [l, u]` is `lineMap l u t` for some `t ∈ [0, 1]`, and the upper chord takes the
value `lineMap 0 u t` at `z`. -/
private theorem exists_lineMap_eq_and_chord_eq [IsStrictOrderedRing 𝕜] (hz : z ∈ Icc l u) :
    ∃ t ∈ Icc (0 : 𝕜) 1, lineMap l u t = z ∧ u / (u - l) * (z - l) = lineMap 0 u t := by
  rcases (hz.1.trans hz.2).eq_or_lt with rfl | hlu
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hz.2 hz.1], by simp⟩
  rw [← segment_eq_Icc hlu.le, segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ht, rfl, ?_⟩
  rw [lineMap_apply_ring', lineMap_apply_ring', add_sub_cancel_right, sub_zero, add_zero,
    mul_left_comm, div_mul_cancel₀ _ (sub_pos.2 hlu).ne']

/-- The upper chord `z ↦ u / (u - l) * (z - l)` lies above `max 0 z` on `[l, u]` when
`l ≤ 0 ≤ u`. -/
theorem max_zero_le_chord [IsStrictOrderedRing 𝕜] (hl : l ≤ 0) (hu : 0 ≤ u) (hz : z ∈ Icc l u) :
    max 0 z ≤ u / (u - l) * (z - l) := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl, h⟩ := exists_lineMap_eq_and_chord_eq hz
  rw [h]
  exact max_le (by simpa using lineMap_mono_endpoints (a := (0 : 𝕜)) le_rfl hu ht0 ht1)
    (lineMap_mono_endpoints hl le_rfl ht0 ht1)

/-- For `l < 0 < u`, the upper chord `z ↦ u / (u - l) * (z - l)` meets `max 0 z` exactly at the
endpoints `l` and `u`. -/
theorem chord_eq_max_zero_iff (hl : l < 0) (hu : 0 < u) :
    u / (u - l) * (z - l) = max 0 z ↔ z = l ∨ z = u := by
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 (hl.trans hu).ne')]
  constructor
  · intro h
    rcases le_total z 0 with hz | hz
    · rw [max_eq_left hz, zero_mul] at h
      exact .inl (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hu.ne'))
    · rw [max_eq_right hz] at h
      have h' : (u - z) * l = 0 := by linear_combination -h
      exact .inr (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hl.ne)).symm
  · rintro (rfl | rfl)
    · rw [max_eq_left hl.le]
      ring
    · rw [max_eq_right hu.le]

/-- At each point of `[l, u]`, the upper chord `z ↦ u / (u - l) * (z - l)` lies below every
affine function `z ↦ c * z + d` with `0 ≤ c * l + d` and `u ≤ c * u + d`. Each affine function
that lies above `max 0 z` at `l` and at `u` has these two properties. With `max_zero_le_chord`,
for `l ≤ 0 ≤ u` the upper chord is thus the least affine upper bound of `max 0 z` on `[l, u]`. -/
theorem chord_le_of_nonneg_of_le [IsStrictOrderedRing 𝕜] (hl : 0 ≤ c * l + d)
    (hu : u ≤ c * u + d) (hz : z ∈ Icc l u) : u / (u - l) * (z - l) ≤ c * z + d := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl, h⟩ := exists_lineMap_eq_and_chord_eq hz
  rw [h]
  calc lineMap 0 u t ≤ lineMap (c * l + d) (c * u + d) t := lineMap_mono_endpoints hl hu ht0 ht1
    _ = c * lineMap l u t + d := by
      simpa using ((c • AffineMap.id 𝕜 𝕜 + AffineMap.const 𝕜 𝕜 d).apply_lineMap l u t).symm

end TauCeti
