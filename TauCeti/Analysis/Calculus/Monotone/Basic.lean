/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Monotone

/-!
# Almost everywhere differentiability of monotone functions

On the interior of a set, differentiability within the set gives ordinary differentiability.
-/

public section

open MeasureTheory Set

/-- A function monotone on a set `s` is differentiable at almost every interior point of `s`. -/
theorem MonotoneOn.ae_differentiableAt_of_mem_interior {g : ℝ → ℝ} {s : Set ℝ}
    (hg : MonotoneOn g s) : ∀ᵐ x, x ∈ interior s → DifferentiableAt ℝ g x := by
  filter_upwards [hg.ae_differentiableWithinAt_of_mem] with x hx hxs
  exact (hx (interior_subset hxs)).differentiableAt (mem_interior_iff_mem_nhds.1 hxs)
