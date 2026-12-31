/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Unique differentiability of coordinate boxes

## Main results

* `TauCeti.uniqueDiffOn_pi_Icc`: a closed coordinate box `[a, b]` with `a i < b i` for all `i` is
  a set of unique differentiability.
-/

public section

open Set

/-- A closed coordinate box `{x | ∀ i, a i ≤ x i ≤ b i}` with `a i < b i` for all `i` has unique
derivatives, including on its faces. -/
theorem TauCeti.uniqueDiffOn_pi_Icc {ι : Type*} {a b : ι → ℝ} (h : ∀ i, a i < b i) :
    UniqueDiffOn ℝ (Icc a b) := by
  rw [← pi_univ_Icc]
  exact UniqueDiffOn.univ_pi fun i ↦ uniqueDiffOn_Icc (h i)
