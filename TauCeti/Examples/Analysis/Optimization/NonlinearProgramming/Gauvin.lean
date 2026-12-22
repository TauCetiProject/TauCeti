/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Optimization.NonlinearProgramming.Gauvin

/-!
# Examples of Gauvin's theorem and of uniqueness of the multiplier under LICQ

* The disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` together with the half-plane `-x.1 ≤ 0`, of Andréasson,
  Evgrafov and Patriksson (*An Introduction to Optimization*, Example 5.4, p. 120), with the
  objective `x.1`, minimized at `0`. The Mangasarian–Fromovitz condition holds, so the multiplier
  set is compact. It contains `(1, 0)` and `(0, 1 / 2)`, so it is not a single point, and LICQ
  fails.
* The redundant equality constraints `x.2 = 0` and `2 * x.2 = 0`, with the objective
  `x.1 ^ 2 + x.2`. The multiplier `ν = (-1, 0)` exists, but the gradients of the constraints are
  linearly dependent, so the Mangasarian–Fromovitz condition fails and the multiplier set is
  unbounded.
-/

open Set TauCeti.NonlinearProgramming

/-! ### The disc and the half-plane -/

/-- On the disc `(x.1 - 1) ^ 2 + x.2 ^ 2 ≤ 1` intersected with the half-plane `-x.1 ≤ 0`, the
objective `x.1` has a compact multiplier set at `0` with more than one point, so LICQ fails. -/
example (g : Fin 2 → ℝ × ℝ → ℝ)
    (hg : g = ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]) :
    IsCompact (kktMultipliers (fun x : ℝ × ℝ ↦ x.1) g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0) ∧
    ¬(kktMultipliers (fun x : ℝ × ℝ ↦ x.1) g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0).Subsingleton ∧
    ¬LICQ g (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 := by
  subst hg
  -- The gradients of the two constraints at `0` are `(-1, 0)` and `(-2, 0)`.
  have hd₀ : fderiv ℝ (fun x : ℝ × ℝ ↦ -x.1) 0 = -ContinuousLinearMap.fst ℝ ℝ ℝ := by
    simp [fderiv_fst]
  have hd₁ : fderiv ℝ (fun x : ℝ × ℝ ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1) 0 =
      (-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    ext <;>
    simp (disch := first | fun_prop | simp) [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_pow,
      fderiv_fst, fderiv_snd]
  have hm : MFCQ ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]
      (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 :=
    ⟨linearIndependent_empty_type, (1, 0), fun i _ ↦ by fin_cases i <;> simp [hd₀, hd₁],
      fun j ↦ j.elim⟩
  -- `(1, 0)` and `(0, 1 / 2)` are two distinct multipliers.
  have hmem (μ : Fin 2 → ℝ) (hμ : 0 ≤ μ) (hμ1 : μ 0 + 2 * μ 1 = 1) :
      (μ, (Empty.elim : Empty → ℝ)) ∈ kktMultipliers (fun x : ℝ × ℝ ↦ x.1)
        ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]
        (Empty.elim : Empty → ℝ × ℝ → ℝ) 0 := by
    refine mem_kktMultipliers.2 ⟨hμ, fun i ↦ by fin_cases i <;> simp, ?_⟩
    ext
    · simp [fderiv_fst, hd₀, hd₁]
      linear_combination -hμ1
    · simp [fderiv_fst, hd₀, hd₁]
  have hns : ¬(kktMultipliers (fun x : ℝ × ℝ ↦ x.1)
      ![fun x ↦ -x.1, fun x ↦ (x.1 - 1) ^ 2 + x.2 ^ 2 - 1]
      (Empty.elim : Empty → ℝ × ℝ → ℝ) 0).Subsingleton := fun hs ↦ by
    have := congrArg (fun p ↦ p.1 0)
      (hs (hmem ![1, 0] (fun i ↦ by fin_cases i <;> simp) (by simp))
        (hmem ![0, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num) (by norm_num)))
    norm_num at this
  exact ⟨hm.isCompact_kktMultipliers, hns, fun hl ↦ hns hl.subsingleton_kktMultipliers⟩

/-! ### Redundant equality constraints -/

/-- For the equality constraints `x.2 = 0` and `2 * x.2 = 0` and the objective `x.1 ^ 2 + x.2`,
the multiplier set at `0` is nonempty and unbounded. -/
example (h : Fin 2 → ℝ × ℝ → ℝ) (hh : h = ![fun x ↦ x.2, fun x ↦ 2 * x.2]) :
    (kktMultipliers (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2) (Empty.elim : Empty → ℝ × ℝ → ℝ) h 0).Nonempty ∧
    ¬Bornology.IsBounded
      (kktMultipliers (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2) (Empty.elim : Empty → ℝ × ℝ → ℝ) h 0) := by
  subst hh
  -- The gradients of the constraints at `0` are `(0, 1)` and `(0, 2)`, that of the objective is
  -- `(0, 1)`.
  have hd₀ : fderiv ℝ (fun x : ℝ × ℝ ↦ x.2) 0 = ContinuousLinearMap.snd ℝ ℝ ℝ := fderiv_snd
  have hd₁ : fderiv ℝ (fun x : ℝ × ℝ ↦ 2 * x.2) 0 = (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp (disch := first | fun_prop | simp) [fderiv_const_mul, fderiv_snd]
  have hdf : fderiv ℝ (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2) 0 = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;>
    simp (disch := first | fun_prop | simp) [fderiv_fun_add, fderiv_fun_pow, fderiv_fst,
      fderiv_snd]
  -- The gradients of the constraints are linearly dependent, so MFCQ fails.
  have hnm : ¬MFCQ (Empty.elim : Empty → ℝ × ℝ → ℝ) ![fun x ↦ x.2, fun x ↦ 2 * x.2] 0 := by
    intro hm
    have := (LinearIndepOn.pair_iff _ (i := (0 : Fin 2)) (j := 1) (by simp)).1
      (hm.linearIndependent.linearIndepOn _) 2 (-1) (by ext <;> simp [hd₀, hd₁])
    norm_num at this
  have hne : (kktMultipliers (fun x : ℝ × ℝ ↦ x.1 ^ 2 + x.2) (Empty.elim : Empty → ℝ × ℝ → ℝ)
      ![fun x ↦ x.2, fun x ↦ 2 * x.2] 0).Nonempty := by
    refine ⟨(Empty.elim, ![-1, 0]), mem_kktMultipliers.2 ⟨fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩⟩
    ext <;> simp [hd₀, hd₁, hdf]
  exact ⟨hne, fun hb ↦ hnm (mfcq_of_kktMultipliers_nonempty_of_isBounded hne hb)⟩
