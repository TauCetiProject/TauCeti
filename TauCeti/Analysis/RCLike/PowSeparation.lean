/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Separation in fibers of powers

For `n > 0`, distinct points of `ℝ` or `ℂ` (more generally of an `RCLike` field) with the same
`n`-th power are separated by at least their norm divided by `n`. In particular the power
equation has at most one solution near a given nonzero solution on this scale.

The argument uses that a nontrivial `n`-th root of unity `u` has powers summing to zero while
each `u ^ j` is within `j * ‖u - 1‖` of one, so that `n = ‖(n : 𝕜)‖ ≤ n ^ 2 * ‖u - 1‖`. The
identity `‖(n : 𝕜)‖ = n` is where the archimedean `RCLike` structure is used; it fails for
non-archimedean normed fields such as `ℚ_[p]`.
-/

public section

open Finset

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Two elements of an `RCLike` field with the same `n`-th power coincide if their distance is
less than `‖w‖ / n`. -/
theorem eq_of_pow_eq_pow_of_norm_sub_lt {z w : 𝕜} {n : ℕ} (hpow : z ^ n = w ^ n)
    (hclose : ‖z - w‖ < ‖w‖ / n) : z = w := by
  have hpos := (norm_nonneg _).trans_lt hclose
  have hn : n ≠ 0 := by rintro rfl; simp at hpos
  have hw : w ≠ 0 := by rintro rfl; simp at hpos
  set u := z / w with hu
  have hpowu : u ^ n = 1 := by rw [hu, div_pow, hpow, div_self (pow_ne_zero _ hw)]
  have hnorm : ‖u‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).1 (by rw [← norm_pow, hpowu, norm_one, one_pow])
  by_contra hne
  have hu₁ : u ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hw).mp h)
  have hsum : ∑ j ∈ range n, u ^ j = 0 := by
    have he := geom_sum_mul u n
    rw [hpowu, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hu₁)
  have hterm (j : ℕ) : ‖u ^ j - 1‖ ≤ j * ‖u - 1‖ := by
    rw [← geom_sum_mul, norm_mul]
    gcongr
    calc
      ‖∑ i ∈ range j, u ^ i‖ ≤ ∑ i ∈ range j, ‖u ^ i‖ := norm_sum_le _ _
      _ = j := by simp [norm_pow, hnorm]
  -- The powers have mean zero, yet each is within `n * ‖u - 1‖` of one.
  have hlarge : (n : ℝ) ≤ (n : ℝ) * (n * ‖u - 1‖) := calc
    (n : ℝ) = ‖∑ j ∈ range n, (u ^ j - 1)‖ := by simp [sum_sub_distrib, hsum]
    _ ≤ ∑ j ∈ range n, ‖u ^ j - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range n, (n : ℝ) * ‖u - 1‖ := by
      refine sum_le_sum fun j hj ↦ (hterm j).trans ?_
      gcongr
      exact (mem_range.mp hj).le
    _ = _ := by simp
  have hsmall : (n : ℝ) * ‖u - 1‖ < 1 := by
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [hu, div_sub_one hw, norm_div, ← mul_div_assoc, div_lt_one hwpos]
    rw [lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)] at hclose
    simpa only [mul_comm] using hclose
  have hn₀ : (0 : ℝ) < n := by positivity
  exact (not_lt_of_ge hlarge) (by nlinarith only [hsmall, hn₀])

end RCLike
