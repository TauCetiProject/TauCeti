/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification

/-!
# Examples of constraint qualifications

Two feasible sets in `ℝ × ℝ` that separate the constraint qualifications at `0`.

* The disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` together with the half-plane `-x.1 ≤ 0`, of Andréasson,
  Evgrafov and Patriksson (*An Introduction to Optimization*, Example 5.4, p. 120): the gradients
  `(-1, 0)` and `(-2, 0)` of the two active constraints are linearly dependent, so LICQ fails, but
  the direction `(1, 0)` decreases both, so MFCQ holds.
* The redundant equality constraints `x.2 = 0` and `2 * x.2 = 0`: they are affine, so Abadie's
  condition holds, but their gradients `(0, 1)` and `(0, 2)` are linearly dependent, so MFCQ fails.
-/

open TauCeti.NonlinearProgramming

/-! ### The disc and the half-plane -/

/-- On the disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` intersected with the half-plane `-x.1 ≤ 0`, MFCQ
holds at `0` but LICQ does not. -/
example (g : Fin 2 → ℝ × ℝ → ℝ)
    (hg : g = ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]) :
    MFCQ g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 ∧ ¬LICQ g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 := by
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
  refine ⟨⟨linearIndependent_empty_type, (1, 0), fun i _ ↦ ?_, fun j ↦ j.elim⟩, fun hl ↦ ?_⟩
  · fin_cases i <;> simp [hd₀, hd₁]
  · -- Twice the first gradient equals the second.
    have := (LinearIndepOn.pair_iff _ (i := Sum.inl ⟨0, hact 0⟩) (j := Sum.inl ⟨1, hact 1⟩)
      (by simp)).1 ((licq_iff.1 hl).linearIndepOn _) 2 (-1) (by ext <;> simp [hd₀, hd₁])
    norm_num at this

/-! ### Redundant equality constraints -/

/-- The equality constraints `x.2 = 0` and `2 * x.2 = 0` satisfy Abadie's condition at `0`, since
they are affine, but not MFCQ, since their gradients are linearly dependent. -/
example (h : Fin 2 → ℝ × ℝ → ℝ) (hh : h = ![fun x ↦ x.2, fun x ↦ 2 * x.2]) :
    AbadieCQ (Empty.elim : Empty → ℝ × ℝ → ℝ) h 0 ∧
      ¬MFCQ (Empty.elim : Empty → ℝ × ℝ → ℝ) h 0 := by
  subst hh
  refine ⟨?_, fun hm ↦ ?_⟩
  · -- The two constraints are the continuous affine maps `x ↦ x.2` and `x ↦ 2 * x.2`.
    have hA := abadieCQ_of_continuousAffineMap (x := (0 : ℝ × ℝ)) (fun i : Empty ↦ i.elim)
      ![(ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap,
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap]
      (by simp [Fin.forall_fin_two])
    convert hA using 1
    funext j x
    fin_cases j <;> simp
  · -- Twice the first gradient equals the second.
    have hd₀ : fderiv ℝ (fun x : ℝ × ℝ ↦ x.2) 0 = ContinuousLinearMap.snd ℝ ℝ ℝ := fderiv_snd
    have hd₁ : fderiv ℝ (fun x : ℝ × ℝ ↦ 2 * x.2) 0 = (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp (disch := first | fun_prop | simp) [fderiv_const_mul, fderiv_snd]
    have := (LinearIndepOn.pair_iff _ (i := (0 : Fin 2)) (j := 1) (by simp)).1
      (hm.linearIndependent.linearIndepOn _) 2 (-1) (by ext <;> simp [hd₀, hd₁])
    norm_num at this
