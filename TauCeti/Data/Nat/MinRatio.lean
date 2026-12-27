/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Rat.Cast.Order

/-!
# A coordinate of least ratio between two natural vectors

For vectors `a b : ι → ℕ` over a finite index type with `b ≠ 0`,
`TauCeti.exists_apply_ne_zero_smul_le_smul` picks a coordinate `j` in the support of `b` at which
the ratio `a i / b i` is least over the support of `b`, so that `a j • b ≤ b j • a`. Then
`b j • a - a j • b` is a vector with natural entries that vanishes at `j`: this is the pivot step of
an elimination that removes a coordinate from the support of `a` by subtracting a multiple of `b`.
-/

public section

namespace TauCeti

/-- For `b ≠ 0`, there is a coordinate `j` in the support of `b` at which the ratio `a i / b i` is
least over the support of `b`, so that `a j • b ≤ b j • a`. -/
theorem exists_apply_ne_zero_smul_le_smul {ι : Type*} [Finite ι] (a b : ι → ℕ)
    (hb : b ≠ 0) : ∃ j, b j ≠ 0 ∧ a j • b ≤ b j • a := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun i => b i ≠ 0).exists_min_image
    (fun i => (a i : ℚ) / b i) ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
  refine ⟨j, hj, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (b i) 0 with hi | hi
  · simp [hi]
  · have h := hmin i hi
    rw [div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi))] at h
    rw [mul_comm (b j)]
    exact_mod_cast h

end TauCeti
