/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Schur functions on the unit disc

`IsSchurFunction` describes holomorphic functions from the open unit disc to the closed unit disc,
the basic objects of the Schur algorithm and Nevanlinna–Pick interpolation.
A Schur function with `‖f 0‖ = 1` is constant on the disc
(`IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one`), and the norm of its `n`-th derivative
at zero is at most `n.factorial` (`IsSchurFunction.norm_iteratedDeriv_zero_le_factorial`).
-/

public section

open Metric Set

namespace TauCeti

/-- A complex function is a Schur function if it is holomorphic on `ball 0 1` and maps that disc
into `closedBall 0 1`; see Simon, *OPUC on one foot*, (2.5). -/
structure IsSchurFunction (f : ℂ → ℂ) : Prop where
  /-- A Schur function is holomorphic on the open unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- A Schur function maps the open unit disc into `closedBall 0 1`. -/
  mapsTo : MapsTo f (ball 0 1) (closedBall 0 1)

/-- A function that agrees with a Schur function on `ball 0 1` is also a Schur function. -/
theorem IsSchurFunction.congr {f g : ℂ → ℂ} (hf : IsSchurFunction f)
    (h : EqOn f g (ball 0 1)) : IsSchurFunction g :=
  ⟨hf.differentiableOn.congr h.symm, hf.mapsTo.congr h⟩

/-- A Schur function has norm at most one on the open unit disc. -/
theorem IsSchurFunction.norm_apply_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp (hf.mapsTo hz)

/-- A Schur function with `‖f 0‖ = 1` is constant on the open unit disc. -/
theorem IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ = 1) :
    EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := by
    refine isMaxOn_iff.mpr fun z hz ↦ ?_
    simpa only [Function.comp_apply, h₀] using hf.norm_apply_le_one hz
  exact Complex.eq_const_of_exists_max hf.differentiableOn hmem hmax

/-- The norm of the `n`-th derivative of a Schur function at zero is at most `n.factorial`. -/
theorem IsSchurFunction.norm_iteratedDeriv_zero_le_factorial {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  simpa only [one_pow, div_one, mul_one] using
    hf.differentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le zero_lt_one
      (fun _ hz ↦ hf.norm_apply_le_one hz) n

end TauCeti
