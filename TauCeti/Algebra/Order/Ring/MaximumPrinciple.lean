/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

/-!
# A discrete maximum principle

Let `d` be a finite family in a linearly ordered ring. If every entry satisfies
`|2 d i + w i| ≤ B`, where `w i` is a convex combination of two entries of `d`, then every entry
satisfies `|d i| ≤ B`: at an entry of largest absolute value, `|w i| ≤ |d i|`, so
`2 |d i| ≤ B + |d i|`. Such inequalities are the rows of a diagonally dominant tridiagonal system
with diagonal `2` and off-diagonal weights summing to `1`, as in the moment equations of cubic
spline interpolation.

## Main results

* `TauCeti.abs_le_of_forall_exists_abs_two_mul_add_le`: the maximum principle above.

The statement and proof are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/SplinesAndKernels/CubicSplines.lean`.
-/

public section

namespace TauCeti

/-- **A discrete maximum principle.** If every entry of a finite family `d` satisfies
`|2 d i + w| ≤ B` for a convex combination `w` of two entries of `d`, then `|d i| ≤ B` for all
`i`. -/
theorem abs_le_of_forall_exists_abs_two_mul_add_le {ι α : Type*} [Finite ι]
    [Ring α] [LinearOrder α] [IsStrictOrderedRing α] {d : ι → α} {B : α}
    (h : ∀ i, ∃ j k : ι, ∃ μ : α, 0 ≤ μ ∧ μ ≤ 1 ∧ |2 * d i + (μ * d j + (1 - μ) * d k)| ≤ B)
    (i : ι) : |d i| ≤ B := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ |d i|) ⟨i, Finset.mem_univ i⟩
  obtain ⟨j, k, μ, hμ₀, hμ₁, hrow⟩ := h i₀
  have hw : |μ * d j + (1 - μ) * d k| ≤ |d i₀| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hμ₀, abs_of_nonneg (sub_nonneg.2 hμ₁)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ _)) hμ₀)
      (mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (sub_nonneg.2 hμ₁))).trans_eq ?_
    rw [← add_mul, add_sub_cancel, one_mul]
  have h₂ : |2 * d i₀| ≤ B + |d i₀| := by
    calc |2 * d i₀| = |(2 * d i₀ + (μ * d j + (1 - μ) * d k)) - (μ * d j + (1 - μ) * d k)| := by
          abel_nf
      _ ≤ B + |d i₀| := (abs_sub _ _).trans (add_le_add hrow hw)
  rw [abs_mul, abs_two, two_mul] at h₂
  exact (hmax i (Finset.mem_univ _)).trans (le_of_add_le_add_right h₂)

end TauCeti
