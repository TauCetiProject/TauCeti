/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Optimization.NonlinearProgramming.MangasarianFromovitz

/-!
# Examples of tangent cones under the Mangasarian–Fromovitz condition

Two feasible sets in `ℝ × ℝ` whose tangent cone at `0` is computed as the linearized cone, by
`TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_eq_linearizedCone`.

* The disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` together with the half-plane `-x.1 ≤ 0`, of Andréasson,
  Evgrafov and Patriksson (*An Introduction to Optimization*, Example 5.4, p. 120): the gradients
  `(-1, 0)` and `(-2, 0)` of the two active constraints are linearly dependent, but the direction
  `(1, 0)` decreases both, and the tangent cone is the half-plane `{d | 0 ≤ d.1}`.
* The upper half of the circle `(x.1 - 1) ^ 2 + x.2 ^ 2 = 1`, cut out by `-x.2 ≤ 0`, of the same
  book (Example 5.7, p. 120): the gradient `(-2, 0)` of the equality constraint is nonzero, and the
  direction `(0, 1)` decreases the inequality constraint while keeping the equality constraint
  stationary, so the tangent cone is the half-line `{d | d.1 = 0 ∧ 0 ≤ d.2}`.
-/

open Set TauCeti.NonlinearProgramming

/-! ### The disc and the half-plane -/

/-- The tangent cone at `0` of the disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` intersected with the
half-plane `-x.1 ≤ 0` is the half-plane `{d | 0 ≤ d.1}`. -/
example (g : Fin 2 → ℝ × ℝ → ℝ)
    (hg : g = ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]) :
    posTangentConeAt (feasibleSet g (Empty.elim : Empty → ℝ × ℝ → ℝ)) 0 = {d | 0 ≤ d.1} := by
  subst hg
  -- The gradients of the two constraints at `0` are `(-1, 0)` and `(-2, 0)`.
  have hd₀ : fderiv ℝ (fun x : ℝ × ℝ ↦ -x.1) 0 = -ContinuousLinearMap.fst ℝ ℝ ℝ := by
    simp [fderiv_fst]
  have hd₁ : fderiv ℝ (fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1) 0 =
      (-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    ext <;>
    simp (disch := first | fun_prop | simp) [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_pow,
      fderiv_fst, fderiv_snd]
  have hact (i : Fin 2) : (![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1] :
      Fin 2 → ℝ × ℝ → ℝ) i 0 = 0 := by
    fin_cases i <;> simp
  rw [posTangentConeAt_feasibleSet_eq_linearizedCone (by simp [Fin.forall_fin_two])
    (fun i hi ↦ (hi (hact i)).elim) (fun j ↦ j.elim) linearIndependent_empty_type
    ⟨(1, 0), fun i _ ↦ by fin_cases i <;> simp [hd₀, hd₁], fun j ↦ j.elim⟩]
  ext d
  simp [Fin.forall_fin_two, hd₀, hd₁]

/-! ### The upper half-circle -/

/-- The tangent cone at `0` of the upper half `-x.2 ≤ 0` of the circle
`(x.1 - 1) ^ 2 + x.2 ^ 2 = 1` is the half-line `{d | d.1 = 0 ∧ 0 ≤ d.2}`. -/
example :
    posTangentConeAt (feasibleSet (fun _ : Unit ↦ fun x : ℝ × ℝ ↦ -x.2)
      (fun _ : Unit ↦ fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1)) 0 =
        {d | d.1 = 0 ∧ 0 ≤ d.2} := by
  -- The gradients of the two constraints at `0` are `(0, -1)` and `(-2, 0)`.
  have hdg : fderiv ℝ (fun x : ℝ × ℝ ↦ -x.2) 0 = -ContinuousLinearMap.snd ℝ ℝ ℝ := by
    simp [fderiv_snd]
  have hdh : fderiv ℝ (fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1) 0 =
      (-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    ext <;>
    simp (disch := first | fun_prop | simp) [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_pow,
      fderiv_fst, fderiv_snd]
  have hsmooth : ContDiff ℝ 1 fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1 := by fun_prop
  have hli : LinearIndependent ℝ fun _ : Unit ↦
      fderiv ℝ (fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1) 0 := by
    refine linearIndependent_unique_iff.2 fun h0 ↦ ?_
    simpa [hdh] using DFunLike.congr_fun h0 (1, 0)
  rw [posTangentConeAt_feasibleSet_eq_linearizedCone (by simp) (fun _ hi ↦ (hi (by simp)).elim)
    (fun _ ↦ hsmooth.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero) hli
    ⟨(0, 1), fun _ _ ↦ by simp [hdg], fun _ ↦ by simp [hdh]⟩]
  ext d
  simp [hdg, hdh, and_comm]
