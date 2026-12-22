/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equally spaced points of `[-1, 1]`

The equally spaced points of `[-1, 1]` are `equispacedNode n j = -1 + 2 j / n`. For `n ≥ 1` the
points with `j ≤ n` are the `n + 1` points of step `2 / n` from `-1` to `1`. They are the nodes of
Runge's example of divergent polynomial interpolation and of the exponentially growing Lebesgue
constants of equally spaced interpolation.

## Main results

* `TauCeti.equispacedNode`: the equally spaced points `-1 + 2 j / n` of `[-1, 1]`.
* `TauCeti.equispacedNode_zero`, `TauCeti.equispacedNode_self`: the end points `-1` and `1`.
* `TauCeti.equispacedNode_sub_equispacedNode`: the spacing `xⱼ - xᵢ = 2 (j - i) / n`.
* `TauCeti.equispacedNode_strictMono`, `TauCeti.equispacedNode_injective`: for `n ≥ 1` the points
  increase strictly with `j`.
* `TauCeti.equispacedNode_mem_Icc`: for `n ≥ 1` the points with `j ≤ n` lie in `[-1, 1]`.
* `TauCeti.equispacedNode_symm`: for `n ≥ 1` the points are symmetric about `0`,
  `x_{n - j} = -xⱼ`.
-/

public section

namespace TauCeti

/-- The equally spaced points `-1 + 2 j / n` of `[-1, 1]`. For `n ≥ 1` the points with `j ≤ n`
are the `n + 1` points of step `2 / n` from `-1` to `1`; for `n = 0` every point is `-1`, since
`2 j / 0 = 0` in Lean. -/
noncomputable def equispacedNode (n j : ℕ) : ℝ :=
  -1 + 2 * j / n

/-- The defining formula of `equispacedNode`. -/
theorem equispacedNode_def (n j : ℕ) : equispacedNode n j = -1 + 2 * j / n :=
  (rfl)

/-- The first equally spaced point is `-1`. -/
@[simp]
theorem equispacedNode_zero (n : ℕ) : equispacedNode n 0 = -1 := by
  simp [equispacedNode_def]

/-- For `n ≥ 1` the last of the `n + 1` equally spaced points is `1`. -/
@[simp]
theorem equispacedNode_self {n : ℕ} (hn : n ≠ 0) : equispacedNode n n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [equispacedNode_def, mul_div_assoc, div_self hn']
  norm_num

/-- The equally spaced points have spacing `2 / n`: `xⱼ - xᵢ = 2 (j - i) / n`. -/
theorem equispacedNode_sub_equispacedNode (n i j : ℕ) :
    equispacedNode n j - equispacedNode n i = 2 * ((j : ℝ) - i) / n := by
  rw [equispacedNode_def, equispacedNode_def]
  ring

/-- For `n ≥ 1` the equally spaced points increase strictly with the index. -/
theorem equispacedNode_strictMono {n : ℕ} (hn : n ≠ 0) : StrictMono (equispacedNode n) := by
  intro i j hij
  have hn' : (0 : ℝ) < n := by positivity
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  rw [← sub_pos, equispacedNode_sub_equispacedNode]
  exact div_pos (by linarith) hn'

/-- For `n ≥ 1` the equally spaced points are pairwise distinct. -/
theorem equispacedNode_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (equispacedNode n) :=
  (equispacedNode_strictMono hn).injective

/-- For `n ≥ 1` the points with `j ≤ n` lie in `[-1, 1]`. -/
theorem equispacedNode_mem_Icc {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    equispacedNode n j ∈ Set.Icc (-1) 1 := by
  rw [← equispacedNode_zero n, ← equispacedNode_self hn]
  exact ⟨(equispacedNode_strictMono hn).monotone (Nat.zero_le j),
    (equispacedNode_strictMono hn).monotone hj⟩

/-- For `n ≥ 1` the equally spaced points are symmetric about `0`: reflecting the index `j ≤ n`
to `n - j` negates the point. -/
theorem equispacedNode_symm {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    equispacedNode n (n - j) = -equispacedNode n j := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [equispacedNode_def, equispacedNode_def, Nat.cast_sub hj]
  field_simp
  ring

end TauCeti
