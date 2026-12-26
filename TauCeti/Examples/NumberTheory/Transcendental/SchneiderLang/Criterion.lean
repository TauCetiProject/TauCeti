/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Criterion

/-!
# The Schneider–Lang criterion in one variable

With `n = d₀ = d₁ = 1` and `x₁ = y₁ = 1`, the coordinate `y₁ = 1` is algebraic, so the criterion
says that `exp 1 = e` is transcendental.
-/

open TauCeti.SchneiderLang

/-- The criterion with `n = d₀ = d₁ = 1` and `x₁ = y₁ = 1` gives the transcendence of `e`. -/
example : Transcendental ℚ (Complex.exp 1) := by
  have h1 : (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  rcases exists_transcendental_of_linearIndependent (d₀ := 1) (d₁ := 1) le_rfl (by norm_num)
    (fun _ _ ↦ 1) (fun _ _ ↦ isAlgebraic_one) (linearIndependent_unique_iff.2 h1)
    (fun _ _ ↦ 1) (linearIndependent_unique_iff.2 h1) with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact absurd isAlgebraic_one h
  · simpa using h
