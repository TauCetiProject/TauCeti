/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The unit ball of `Lip 1` on `[0, 1]`

Membership in `TauCeti.lipBall` bounds both the absolute value and the Lipschitz constant
on the unit interval by one.
-/

public section

open Set

namespace TauCeti

/-- The unit ball of `Lip 1` on `[0, 1]` for the norm `‖f‖_C + |f|_Lip`: the functions `f : ℝ → ℝ`
that are bounded on `[0, 1]` by some `M` and have there some Lipschitz constant `L`, with
`M + L ≤ 1`. Nothing is asked of `f` off `[0, 1]`. -/
def lipBall : Set (ℝ → ℝ) :=
  {f | ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ M + L ≤ 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|}

/-- Membership in the unit ball of `Lip 1` on `[0, 1]`: a bound `M` and a Lipschitz constant `L` on
`[0, 1]` with `M + L ≤ 1`. -/
theorem mem_lipBall_iff {f : ℝ → ℝ} :
    f ∈ lipBall ↔ ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ M + L ≤ 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| :=
  Iff.rfl

/-- A function in the unit ball of `Lip 1` is bounded by `1` on `[0, 1]`. -/
theorem abs_le_one_of_mem_lipBall {f : ℝ → ℝ} (hf : f ∈ lipBall) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x| ≤ 1 := by
  obtain ⟨M, L, -, hL, hML, hM, -⟩ := mem_lipBall_iff.1 hf
  linarith [hM x hx]

/-- A function in the unit ball of `Lip 1` is `1`-Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_one_of_mem_lipBall {f : ℝ → ℝ} (hf : f ∈ lipBall) :
    LipschitzOnWith 1 f (Icc 0 1) := by
  obtain ⟨M, L, hM, -, hML, -, hL⟩ := mem_lipBall_iff.1 hf
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one]
  exact (hL x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- The constant `c` is in the unit ball of `Lip 1` if and only if `|c| ≤ 1`. -/
@[simp]
theorem const_mem_lipBall_iff {c : ℝ} : (fun _ ↦ c) ∈ lipBall ↔ |c| ≤ 1 :=
  ⟨fun h ↦ abs_le_one_of_mem_lipBall h (left_mem_Icc.2 zero_le_one), fun h ↦
    mem_lipBall_iff.2 ⟨|c|, 0, abs_nonneg c, le_rfl, by rwa [add_zero], fun _ _ ↦ le_rfl,
      fun _ _ _ _ ↦ by rw [sub_self, abs_zero, zero_mul]⟩⟩

end TauCeti
