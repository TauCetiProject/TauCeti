/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Inverse square root bounds for products

`TauCeti.norm_mul_le_of_norm_le_div_sqrt` combines decay bounds with different parameters
into a bound in terms of their sum.
-/

public section

open scoped Real

namespace TauCeti

/-- Decay of a product at a point where both factors decay. -/
theorem norm_mul_le_of_norm_le_div_sqrt {R : Type*} [NonUnitalSeminormedRing R]
    {u v : R} {x y B B' : ℝ} (hB : 1 ≤ B) (hB' : 1 ≤ B') (hu : ‖u‖ ≤ x / √B)
    (hv : ‖v‖ ≤ y / √B') : ‖u * v‖ ≤ x * (2 * y) / √(B + B') := by
  have hx : 0 ≤ x / √B := (norm_nonneg u).trans hu
  have hy : 0 ≤ y / √B' := (norm_nonneg v).trans hv
  have hs : √(B + B') ≤ 2 * (√B * √B') := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    nlinarith
  refine (norm_mul_le _ _).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc ‖u‖ * ‖v‖ * √(B + B') ≤ x / √B * (y / √B') * (2 * (√B * √B')) := by gcongr
    _ = x * (2 * y) := by field_simp

end TauCeti
