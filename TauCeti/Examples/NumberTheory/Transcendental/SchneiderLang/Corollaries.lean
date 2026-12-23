/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Corollaries

/-!
# The homogeneous corollaries of the Schneider–Lang criterion in one variable

With `n = 1`, the case `d₀ = 1` of the criterion applied to `x₁ = 1` and `y₁ = l` gives
Hermite–Lindemann: a nonzero `l` with `exp l` algebraic is transcendental. The case `d₀ = 0`
applied to `x = (1, b)` and `y₁ = l` gives Gelfond–Schneider: for such an `l` and an algebraic
irrational `b`, `exp (b l)` is transcendental.
-/

open TauCeti.SchneiderLang

/-- The case `d₀ = 1` with `n = 1`, `x₁ = 1` and `y₁ = l` gives Hermite–Lindemann. -/
example {l : ℂ} (hl : l ≠ 0) (h : IsAlgebraic ℚ (Complex.exp l)) : Transcendental ℚ l := by
  intro hla
  have h1 : (fun _ : Fin 1 ↦ (1 : ℂ)) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hyli : LinearIndependent ℂ (fun _ _ ↦ l : Fin 1 → Fin 1 → ℂ) :=
    linearIndependent_unique_iff.2 fun h0 ↦ hl (by simpa using congrFun h0 0)
  obtain ⟨_, _, hij⟩ := exists_transcendental_exp_of_isAlgebraic_coord (ι := Fin 1) (by simp)
    (fun _ _ ↦ 1) (fun _ _ ↦ isAlgebraic_one) (linearIndependent_unique_iff.2 h1)
    (fun _ _ ↦ l) (hyli.span_eq_top_of_card_eq_finrank (by simp)) fun _ ↦ hla
  exact hij (by simpa using h)

/-- The case `d₀ = 0` with `n = 1`, `x = (1, b)` and `y₁ = l` gives Gelfond–Schneider. -/
example {l b : ℂ} (hl : l ≠ 0) (h : IsAlgebraic ℚ (Complex.exp l)) (hb : IsAlgebraic ℚ b)
    (hirr : ∀ q : ℚ, b ≠ q) : Transcendental ℚ (Complex.exp (b * l)) := by
  have hxli : LinearIndependent ℚ ![fun _ : Fin 1 ↦ (1 : ℂ), fun _ ↦ b] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have hst : (s : ℂ) + t * b = 0 := by simpa [Rat.smul_def] using congrFun hst 0
    obtain rfl : t = 0 := by
      by_contra ht
      exact hirr (-s / t) (by push_cast; field_simp; linear_combination hst)
    exact ⟨by simpa using hst, rfl⟩
  have hyli : LinearIndependent ℂ (fun _ _ ↦ l : Fin 1 → Fin 1 → ℂ) :=
    linearIndependent_unique_iff.2 fun h0 ↦ hl (by simpa using congrFun h0 0)
  obtain ⟨i, _, hij⟩ := exists_transcendental_exp_of_span_eq_top (by simp) _
    (fun i _ ↦ by fin_cases i <;> simp [isAlgebraic_one, hb]) hxli (fun _ _ ↦ l)
    (hyli.span_eq_top_of_card_eq_finrank (by simp))
  fin_cases i
  · exact absurd (by simpa using h) hij
  · simpa using hij
