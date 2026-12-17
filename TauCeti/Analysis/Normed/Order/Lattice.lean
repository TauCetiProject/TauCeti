/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Algebra.Order.Group.Lattice

/-!
# Norm inequalities in normed lattices

A solid norm is monotone on the nonnegative cone. A monotone functional can be
tested on nonnegative unit vectors, and domination on that cone bounds its operator norm.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- A solid norm is monotone on the nonnegative cone. -/
theorem norm_le_norm_of_le_of_nonneg {x y : E} (hxy : x ≤ y) (hx : 0 ≤ x) :
    ‖x‖ ≤ ‖y‖ :=
  norm_le_norm_of_abs_le_abs (by rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)])

/-- Taking the positive part is norm nonincreasing. -/
theorem norm_posPart_le (x : E) : ‖x⁺‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (by
    rw [← posPart_add_negPart]
    exact le_add_of_nonneg_right (negPart_nonneg x)) (posPart_nonneg x)

/-- Taking the negative part is norm nonincreasing. -/
theorem norm_negPart_le (x : E) : ‖x⁻‖ ≤ ‖x‖ := by
  rw [← norm_abs_eq_norm x]
  exact norm_le_norm_of_le_of_nonneg (by
    rw [← posPart_add_negPart]
    exact le_add_of_nonneg_left (posPart_nonneg x)) (negPart_nonneg x)

end TauCeti

/-- A monotone functional exceeds any number below its norm at some nonnegative vector
of the unit ball. -/
theorem ContinuousLinearMap.exists_nonneg_lt_apply_of_lt_opNorm_of_monotone
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) (hf : Monotone f) {ε : ℝ} (hε : ε < ‖f‖) :
    ∃ x : E, 0 ≤ x ∧ ‖x‖ ≤ 1 ∧ ε < f x := by
  obtain ⟨z, hz, hzf⟩ := f.exists_lt_apply_of_lt_opNorm hε
  rw [Real.norm_eq_abs] at hzf
  exact ⟨|z|, abs_nonneg _, (norm_abs_eq_norm z).le.trans hz.le,
    hzf.trans_le (TauCeti.abs_apply_le_apply_abs f hf z)⟩

/-- Domination on the positive cone by a continuous functional gives a norm bound on
a monotone additive map. -/
theorem TauCeti.norm_apply_le_of_monotone_of_le_of_nonneg
    {E F : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [FunLike F E ℝ] [AddMonoidHomClass F E ℝ]
    (f : F) {g : StrongDual ℝ E} (hf : Monotone f)
    (hfg : ∀ x, 0 ≤ x → f x ≤ g x) (x : E) : ‖f x‖ ≤ ‖g‖ * ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact ((TauCeti.abs_apply_le_apply_abs f hf x).trans
    ((hfg _ (abs_nonneg x)).trans (le_abs_self _))).trans
      (by simpa only [norm_abs_eq_norm, Real.norm_eq_abs] using g.le_opNorm |x|)

/-- Domination on the positive cone bounds the operator norm of a monotone functional. -/
theorem ContinuousLinearMap.opNorm_le_opNorm_of_monotone_of_le_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [Lattice E] [NormedSpace ℝ E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] (f : StrongDual ℝ E) {g : StrongDual ℝ E}
    (hf : Monotone f)
    (hfg : ∀ x, 0 ≤ x → f x ≤ g x) : ‖f‖ ≤ ‖g‖ :=
  f.opNorm_le_bound (norm_nonneg g) (TauCeti.norm_apply_le_of_monotone_of_le_of_nonneg f hf hfg)
