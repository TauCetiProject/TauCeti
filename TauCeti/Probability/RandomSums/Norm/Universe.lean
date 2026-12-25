/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Universe transport for real and complex random norms

A relation between real- and complex-coefficient random norms that holds in all complex
normed spaces of a larger universe also holds in smaller universes. Allowing an arbitrary
relation covers comparisons with a multiplier on either side.
-/

public section

open MeasureTheory
open scoped ENNReal

universe u v

namespace MeasureTheory.Measure

/-- A relation between the random norms for real and complex laws, valid in every complex
normed space in a larger universe, holds for finite tuples in a smaller universe. -/
theorem lawNorm_rel_of_forall (μ : Measure ℝ) (ν : Measure ℂ) {p : ℝ≥0∞}
    {R : ℝ≥0∞ → ℝ≥0∞ → Prop}
    (h : ∀ (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (n : ℕ) (x : Fin n → E), R (μ.lawNorm p x) (ν.lawNorm p x))
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (x : Fin n → E) :
    R (μ.lawNorm p x) (ν.lawNorm p x) := by
  rw [← LinearIsometry.lawNorm_comp
      (LinearIsometryEquiv.ulift.{_, _, u} ℝ E).symm.toLinearIsometry,
    ← LinearIsometry.lawNorm_comp
      (LinearIsometryEquiv.ulift.{_, _, u} ℂ E).symm.toLinearIsometry]
  -- The real module structure lifted from E is definitionally equal to the restriction
  -- of the lifted complex module structure, so h applies to both transported norms.
  exact h _ n _

end MeasureTheory.Measure
