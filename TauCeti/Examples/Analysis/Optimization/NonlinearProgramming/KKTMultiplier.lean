/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Optimization.NonlinearProgramming.KKTMultiplier

/-!
# Examples of Karush–Kuhn–Tucker multipliers

* Without constraints, a multiplier exists exactly when the derivative of the objective vanishes:
  Fermat's rule.
* On the complementarity set `{x : ℝ × ℝ | -x.1 ≤ 0, -x.2 ≤ 0, x.1 * x.2 ≤ 0}` of Andréasson,
  Evgrafov and Patriksson (*An Introduction to Optimization*, Example 5.30, p. 131), the objective
  `x.1 + x.2` has the multiplier `μ = (1, 1, 0)` at `0`.
* On the one-point set `{x : ℝ | x ^ 2 ≤ 0} = {0}`, the objective `x` has a minimum at `0` but no
  multiplier, since `1 + μ * 0 = 0` has no solution. By the Gould–Tolle theorem, Guignard's
  condition fails there.
-/

open Set TauCeti.NonlinearProgramming

/-! ### No constraints -/

/-- Without constraints, a Karush–Kuhn–Tucker multiplier exists exactly when the derivative of
the objective vanishes. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) :
    (kktMultipliers f (Empty.elim : Empty → E → ℝ) (Empty.elim : Empty → E → ℝ) x).Nonempty ↔
      fderiv ℝ f x = 0 := by
  rw [kktMultipliers_nonempty_iff, linearizedCone_of_isEmpty]
  refine ⟨fun hf ↦ ContinuousLinearMap.ext fun d ↦ ?_, fun hf d _ ↦ by simp [hf]⟩
  have h₁ := hf d (mem_univ d)
  have h₂ := hf (-d) (mem_univ _)
  simp only [map_neg, neg_nonneg] at h₂
  simpa using le_antisymm h₂ h₁

/-! ### The complementarity set -/

/-- On the complementarity set cut out by `-x.1 ≤ 0`, `-x.2 ≤ 0` and `x.1 * x.2 ≤ 0`, the
objective `x.1 + x.2` has the multiplier `μ = (1, 1, 0)` at `0`. -/
example :
    IsKKTMultiplier (fun x : ℝ × ℝ ↦ x.1 + x.2)
      ![fun x ↦ -x.1, fun x ↦ -x.2, fun x ↦ x.1 * x.2] (Empty.elim : Empty → ℝ × ℝ → ℝ) 0
      ![1, 1, 0] (Empty.elim : Empty → ℝ) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, ?_⟩
  have h₁ : fderiv ℝ (fun x : ℝ × ℝ ↦ x.1 + x.2) 0 =
      ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hasFDerivAt_fst.add hasFDerivAt_snd).fderiv
  have h₂ : fderiv ℝ (fun x : ℝ × ℝ ↦ -x.1) 0 = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
    hasFDerivAt_fst.neg.fderiv
  have h₃ : fderiv ℝ (fun x : ℝ × ℝ ↦ -x.2) 0 = -ContinuousLinearMap.snd ℝ ℝ ℝ :=
    hasFDerivAt_snd.neg.fderiv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [h₁, h₂, h₃]
  simp only [one_smul, zero_smul, add_zero, Finset.univ_eq_empty, Finset.sum_empty]
  abel

/-! ### The one-point set `{x ^ 2 ≤ 0}` -/

/-- On `{x : ℝ | x ^ 2 ≤ 0}`, the objective `x` has no Karush–Kuhn–Tucker multiplier at `0`. -/
example :
    kktMultipliers id (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ) 0 = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  have h := fderiv_add_sum_add_sum_eq_zero_iff_forall.1
    (mem_kktMultipliers.1 hp).fderiv_add_sum_add_sum_eq_zero 1
  simp at h

/-- Guignard's condition fails on `{x : ℝ | x ^ 2 ≤ 0}` at `0`: some continuous linear
functional is nonpositive on the tangent cone but not on the linearized cone. -/
example : ¬ ∀ φ : StrongDual ℝ ℝ,
    (∀ d ∈ posTangentConeAt (feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2)
      (Empty.elim : Empty → ℝ → ℝ)) 0, φ d ≤ 0) →
    ∀ d ∈ linearizedCone (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2) (Empty.elim : Empty → ℝ → ℝ) 0,
      φ d ≤ 0 := by
  intro hG
  -- The objective `x` has a minimum at `0` on the feasible set `{0}`, but no multiplier.
  have hmin : IsLocalMinOn id (feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2)
      (Empty.elim : Empty → ℝ → ℝ)) 0 :=
    (isMinOn_iff.2 fun y hy ↦ by
      have hy0 : y = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm ((mem_feasibleSet.1 hy).1 ()) (sq_nonneg y)
      simp [hy0]).isLocalMinOn
  obtain ⟨p, hp⟩ := hmin.kktMultipliers_nonempty differentiableAt_id hG
  have h := fderiv_add_sum_add_sum_eq_zero_iff_forall.1
    (mem_kktMultipliers.1 hp).fderiv_add_sum_add_sum_eq_zero 1
  simp at h
