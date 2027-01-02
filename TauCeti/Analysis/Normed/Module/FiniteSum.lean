/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Normed.Group.FiniteSum
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Bounds for norms of finite sums in normed spaces

If `n` vectors are within `C` of a vector `x`, then their sum is within `n C` of `n x`, so its norm
is at least `n (‖x‖ - C)` (`TauCeti.card_mul_norm_sub_le_norm_sum`).
-/

public section

namespace TauCeti

/-- If `‖v i - x‖ ≤ C` for every `i ∈ s`, then `#s (‖x‖ - C) ≤ ‖∑ i ∈ s, v i‖`. -/
theorem card_mul_norm_sub_le_norm_sum {ι E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {v : ι → E} {x : E} {C : ℝ} (h : ∀ i ∈ s, ‖v i - x‖ ≤ C) :
    s.card * (‖x‖ - C) ≤ ‖∑ i ∈ s, v i‖ := by
  have hsum := norm_sum_le_norm_sum_add_card_mul (Q := AddMonoidHom.id E) (fun _ ↦ le_rfl)
    (f := fun _ ↦ x) fun i hi ↦ (norm_sub_rev _ _).trans_le (h i hi)
  simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hsum
  linarith

open Finset in
/-- A uniform bound for the norm of a weight on `(x, y]` controls the norm of the
weighted sum between the natural floors. Only positive integer arguments matter. -/
theorem norm_sum_Ioc_floor_smul_le {A E : Type*} [SeminormedAddGroup A] [SeminormedAddCommGroup E]
    [SMulZeroClass A E] [IsBoundedSMul A E] (a : ℕ → A) {x y M : ℝ}
    (w : ℝ → E) (hw : ∀ p ∈ Set.Ioc x y, 0 < p → ‖w p‖ ≤ M) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, a n • w n‖ ≤ M * ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ‖a n‖ := by
  rw [mul_comm]
  refine norm_sum_smul_le_sum_norm_mul (a := a) (u := fun n : ℕ ↦ w n) ?_
  intro n hn
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
  have hn₀ := (Nat.zero_le _).trans_lt hl
  exact hw n ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff' hn₀.ne').mp hu⟩ (Nat.cast_pos.mpr hn₀)

end TauCeti
