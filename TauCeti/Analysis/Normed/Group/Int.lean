/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The norm of an integer and the sup norm of an integer vector

The norm of an integer is its absolute value, here as the cast of a natural number
(`Int.norm_eq_natAbs`).

In a seminormed ring `α` with `‖n • a‖ = ‖n‖ * ‖a‖` for `n : ℤ`, the norm of an integer cast is
`‖(n : α)‖ = |n| * ‖1‖` (`norm_intCast_eq_abs_mul_norm_one`). Coordinatewise, the sup norm of the
cast of an integer vector `z : ι → ℤ` to a vector over `α` is `‖z‖ * ‖1‖`
(`TauCeti.pi_norm_intCast_eq_mul_norm_one`), hence `‖z‖` when `‖1‖ = 1`, as over `ℝ` or `ℂ`
(`TauCeti.pi_norm_intCast`). An integer vector has sup norm at least `1` exactly when it is
nonzero (`TauCeti.one_le_pi_norm_iff_ne_zero`).

A nontrivial normed ring with `‖n • a‖ = ‖n‖ * ‖a‖` for `n : ℤ` has characteristic zero
(`TauCeti.charZero_of_normSMulClass_int`).

In every seminormed ring with `‖1‖ = 1`, the cast of a sign `ε : ℤˣ` has extended norm `1`
(`TauCeti.eNorm_intCast_units`).
-/

public section

/-- The norm of an integer is the cast of its absolute value as a natural number. -/
theorem Int.norm_eq_natAbs (n : ℤ) : ‖n‖ = n.natAbs := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, Nat.cast_natAbs]

namespace TauCeti

/-- A nontrivial normed ring in which integer scalars multiply norms has characteristic zero. -/
theorem charZero_of_normSMulClass_int (α : Type*) [NormedRing α] [NormSMulClass ℤ α]
    [Nontrivial α] : CharZero α :=
  charZero_of_inj_zero fun n hn ↦ by
    simpa [hn] using (norm_natCast_eq_mul_norm_one α n).symm

/-- The cast of a sign to a seminormed ring with `‖1‖ = 1` has extended norm `1`. -/
@[simp]
theorem eNorm_intCast_units {α : Type*} [SeminormedRing α] [NormOneClass α] (ε : ℤˣ) :
    ‖((ε : ℤ) : α)‖ₑ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The sup norm of the cast of an integer vector to a vector over a seminormed ring `α` in which
integer scalars multiply norms is its own sup norm times `‖1‖`. -/
@[simp]
theorem pi_norm_intCast_eq_mul_norm_one {ι α : Type*} [Fintype ι] [SeminormedRing α]
    [NormSMulClass ℤ α] (z : ι → ℤ) : ‖fun i ↦ (z i : α)‖ = ‖z‖ * ‖(1 : α)‖ := by
  have h (n : ℤ) : ‖(n : α)‖₊ = ‖n‖₊ * ‖(1 : α)‖₊ := by
    ext
    simp [norm_intCast_eq_abs_mul_norm_one, Int.norm_eq_abs]
  simp only [Pi.norm_def, h, ← NNReal.finset_sup_mul, NNReal.coe_mul, coe_nnNorm]

/-- The sup norm of an integer vector is the sup norm of its cast to a vector over any seminormed
ring in which the norm of an integer cast is its absolute value, such as `ℝ`, `ℂ`, or `ℤ` itself. -/
theorem pi_norm_intCast {ι α : Type*} [Fintype ι] [SeminormedRing α] [NormOneClass α]
    [NormSMulClass ℤ α] (z : ι → ℤ) : ‖fun i ↦ (z i : α)‖ = ‖z‖ := by
  simp

/-- An integer vector has sup norm at least `1` if and only if it is nonzero. -/
@[simp]
theorem one_le_pi_norm_iff_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℤ} :
    1 ≤ ‖z‖ ↔ z ≠ 0 := by
  refine ⟨fun h hz ↦ by norm_num [hz] at h, fun hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  refine le_trans ?_ (norm_le_pi_norm z i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

end TauCeti
