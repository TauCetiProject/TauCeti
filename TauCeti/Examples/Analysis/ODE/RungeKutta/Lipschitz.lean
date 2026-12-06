/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Embedded
public import TauCeti.Analysis.ODE.RungeKutta.ExplicitEuler
public import TauCeti.Analysis.ODE.RungeKutta.Lipschitz
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Checks for the Lipschitz constant of explicit Runge–Kutta methods

These examples evaluate `TauCeti.ButcherTableau.explicitLipschitzConst` on named tableaux.

* A tableau with no stages has constant `0`, as its increment is `0`.
* The explicit Euler tableau has constant `L`, the Lipschitz constant of the field itself.
* Heun's tableau `A = (0, 0; 1, 0)`, `b = (1/2, 1/2)` has constant `L (1 + h L / 2)`. Its absolute
  row sums are at most `1`, and the coarser bound of
  `TauCeti.ButcherTableau.explicitLipschitzConst_le_of_sum_abs_le` with `α = 1` is `L (1 + h L)`.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau Finset

/-- A tableau with no stages has Lipschitz constant `0`. -/
theorem explicitLipschitzConst_of_zero (T : ButcherTableau 0) (L h : ℝ) :
    T.explicitLipschitzConst L h = 0 := by
  simp [explicitLipschitzConst_def]

/-- The explicit Euler method has Lipschitz constant `L`. -/
theorem explicitLipschitzConst_explicitEuler (L h : ℝ) :
    explicitEuler.explicitLipschitzConst L h = L := by
  simp [explicitLipschitzConst_eq_sum]

/-- Heun's method has Lipschitz constant `L (1 + h L / 2)`. -/
theorem explicitLipschitzConst_heun (L h : ℝ) :
    heun.explicitLipschitzConst L h = L * (1 + h * L / 2) := by
  rw [explicitLipschitzConst_eq_sum]
  congr 1
  simp only [sum_range_succ, sum_range_zero, Fin.sum_univ_two, heun_A, heun_b, Matrix.mulVec,
    dotProduct, pow_zero, pow_one, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply,
    Pi.one_apply]
  norm_num
  ring

/-- For Heun's method the row-sum bound with `α = 1` gives the coarser constant `L (1 + h L)`. -/
example (L h : ℝ) (hL : 0 ≤ L) (hh : 0 ≤ h) :
    heun.explicitLipschitzConst L h ≤ L * (1 + h * L) := by
  have := explicitLipschitzConst_le_of_sum_abs_le (T := heun) hL hh (α := 1) fun i ↦ by
    fin_cases i <;> simp [heun_A, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two, sum_range_succ, heun_b] at this
  exact this

end TauCeti.Examples.ButcherTableau
