/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Monoid.MulUnit

/-!
# Vanishing criteria from scaling the norm

Let `a` be an element of a normed ring such that left multiplication by `a` multiplies every norm by
at least `c`. This file gives two criteria for an element `d` to vanish, by the decay of `aⁿ d`, and
a third one for families in normed groups:

* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le`: `d = 0` if `aⁿ d` decays faster than `cⁿ`.
* `TauCeti.NormedRing.eq_zero_of_norm_pow_mul_le_sq`: `d = 0` if `0 < c < 1` and `aⁿ d` is of second
  order, that is, bounded by a multiple of `(cⁿ)²`.
* `TauCeti.eq_zero_of_forall_exists_norm_le_mul`: for `c < 1`, a bounded family in normed groups
  vanishes if the norm of each member is at most `c` times that of another one.
-/

public section

namespace TauCeti

namespace NormedRing

/-- Let `c * ‖x‖ ≤ ‖a * x‖` for all `x`. If `a ^ (M + j) * d` is bounded by a multiple of `δ ^ j`
for some `δ` with `|δ| < c`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le {R : Type*} [NormedRing R] {a : R} {c δ C : ℝ} (hδ : |δ| < c)
    (ha : ∀ x : R, c * ‖x‖ ≤ ‖a * x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * δ ^ j) : d = 0 := by
  have hc : 0 < c := (abs_nonneg δ).trans_lt hδ
  have hle (j : ℕ) : c ^ M * ‖d‖ ≤ C * (δ / c) ^ j := by
    have hj := (pow_mul_norm_le_norm_pow_mul hc.le ha (M + j) d).trans (h j)
    rw [pow_add] at hj
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc j)]
    linarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := δ / c) (by
    rwa [abs_div, abs_of_pos hc, div_lt_one hc])).const_mul C
  rw [mul_zero] at hlim
  exact norm_le_zero_iff.1 <|
    nonpos_of_mul_nonpos_right (ge_of_tendsto' hlim hle) (pow_pos hc M)

/-- **Second-order vanishing.** Let `c * ‖x‖ ≤ ‖a * x‖` for all `x`, with `0 < c < 1`. If
`a ^ (M + j) * d` is bounded by a multiple of `(c ^ j) ^ 2`, then `d = 0`. -/
theorem eq_zero_of_norm_pow_mul_le_sq {R : Type*} [NormedRing R] {a : R} {c C : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (ha : ∀ x : R, c * ‖x‖ ≤ ‖a * x‖) {d : R} {M : ℕ}
    (h : ∀ j, ‖a ^ (M + j) * d‖ ≤ C * (c ^ j) ^ 2) : d = 0 := by
  refine eq_zero_of_norm_pow_mul_le (δ := c ^ 2) ?_ ha fun j ↦
    (h j).trans_eq (by rw [pow_right_comm])
  rw [abs_of_pos (pow_pos hc.1 2)]
  exact pow_lt_self_of_lt_one₀ hc.1 hc.2 one_lt_two

end NormedRing

/-- Let `d` be a bounded family of elements of normed groups, which may depend on the index, and let
`c < 1`. If the norm of each member of the family is at most `c` times the norm of another one, then
`d` vanishes. -/
theorem eq_zero_of_forall_exists_norm_le_mul {X : Type*} {E : X → Type*}
    [∀ x, NormedAddGroup (E x)] {d : ∀ x, E x} {c C : ℝ} (hc : c < 1) (hd : ∀ x, ‖d x‖ ≤ C)
    (h : ∀ x, ∃ y, ‖d x‖ ≤ c * ‖d y‖) (x : X) : d x = 0 := by
  -- The supremum `s` of the norms satisfies `s ≤ max c 0 * s`, so it is zero.
  have : Nonempty X := ⟨x⟩
  have hbdd : BddAbove (Set.range fun x ↦ ‖d x‖) := ⟨C, Set.forall_mem_range.2 hd⟩
  have hs : ⨆ x, ‖d x‖ ≤ max c 0 * ⨆ x, ‖d x‖ := ciSup_le fun z ↦ by
    obtain ⟨y, hy⟩ := h z
    exact hy.trans <| mul_le_mul (le_max_left c 0) (le_ciSup hbdd y) (norm_nonneg _)
      (le_max_right c 0)
  exact norm_le_zero_iff.1 <| (le_ciSup hbdd x).trans <| not_lt.1 fun hpos ↦
    hs.not_gt (mul_lt_of_lt_one_left hpos (max_lt hc one_pos))

end TauCeti
