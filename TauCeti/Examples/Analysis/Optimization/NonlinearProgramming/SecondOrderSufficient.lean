/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Optimization.NonlinearProgramming.SecondOrderSufficient

/-!
# Examples of the second-order sufficient condition

On the half-line `{y : ℝ | -y ≤ 0}`, the objective `f y = y - y ^ 2` at `0` has the multiplier
`μ = 1` of the constraint `-y ≤ 0`, with Lagrangian `L y = f y - y = -y ^ 2`. The Hessian of `L`
is negative, but the critical cone at `0` is `{0}`: the linearized cone is `{d | 0 ≤ d}` and
`f` increases to first order along every positive direction. So the second-order condition holds
vacuously, and `f` grows at least quadratically on the half-line near `0`.

The second-order sufficient condition needs no constraint qualification. On
`{y : ℝ | y ^ 2 ≤ 0} = {0}`, where LICQ and MFCQ fail at `0` since the derivative of the constraint
vanishes there, the objective `-y ^ 2` has the multiplier `μ = 2`, whose Lagrangian `y ^ 2` has
positive Hessian. So the condition of
`TauCeti.NonlinearProgramming.exists_quadratic_growth_of_lagrangianHessian_pos` holds, although
`0` is a strict local maximizer of `-y ^ 2` on `ℝ`.
-/

open Set Filter Topology TauCeti.NonlinearProgramming

/-- On the half-line `{y : ℝ | -y ≤ 0}`, the critical cone of `y - y ^ 2` at `0` is `⊥`, and
`y - y ^ 2` grows at least quadratically there, by the second-order sufficient condition for the
Lagrangian `-y ^ 2`. -/
example : criticalCone (fun y : ℝ ↦ y - y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ -y)
      (Empty.elim : Empty → ℝ → ℝ) 0 = ⊥ ∧
    ∃ σ > 0, ∀ᶠ y in 𝓝[feasibleSet (fun _ : Unit ↦ fun y : ℝ ↦ -y)
      (Empty.elim : Empty → ℝ → ℝ)] 0, σ * |y| ^ 2 ≤ y - y ^ 2 := by
  have hf (d : ℝ) : fderiv ℝ (fun y : ℝ ↦ y - y ^ 2) 0 d = d := by
    rw [((hasDerivAt_id' (0 : ℝ)).fun_sub (hasDerivAt_pow 2 (0 : ℝ))).hasFDerivAt.fderiv]
    simp
  have hg (d : ℝ) : fderiv ℝ (fun y : ℝ ↦ -y) 0 d = -d := by
    rw [(hasDerivAt_neg (0 : ℝ)).hasFDerivAt.fderiv]
    simp
  have hC : criticalCone (fun y : ℝ ↦ y - y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ -y)
      (Empty.elim : Empty → ℝ → ℝ) 0 = ⊥ := by
    ext d
    simp only [mem_criticalCone, mem_linearizedCone, hf, hg, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      linarith [h1 () (by simp)]
    · rintro rfl
      simp
  refine ⟨hC, ?_⟩
  have hL : ContDiff ℝ 2 fun y : ℝ ↦ -y ^ 2 := by fun_prop
  have hLx : fderiv ℝ (fun y : ℝ ↦ -y ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).fun_neg.hasFDerivAt.fderiv]
    ext
    simp
  have hLf : ∀ y ∈ feasibleSet (fun _ : Unit ↦ fun y : ℝ ↦ -y) (Empty.elim : Empty → ℝ → ℝ),
      -y ^ 2 - -0 ^ 2 ≤ (y - y ^ 2) - (0 - 0 ^ 2) := fun y hy ↦ by
    have hy0 : 0 ≤ y := by simpa using (mem_feasibleSet.1 hy).1 ()
    nlinarith
  obtain ⟨σ, hσ, h⟩ := exists_quadratic_growth_of_fderiv_fderiv_pos_on_criticalCone
    (f := fun y ↦ y - y ^ 2) (L := fun y ↦ -y ^ 2)
    hL.contDiffAt hLx
    (eventually_nhdsWithin_of_forall hLf) fun d hd hd0 ↦ by
      rw [hC, Submodule.mem_bot] at hd
      exact absurd hd hd0
  exact ⟨σ, hσ, h.mono fun y hy ↦ by simpa using hy⟩

/-- On `{y : ℝ | y ^ 2 ≤ 0}`, the objective `-y ^ 2` has the multiplier `μ = 2` at `0`, the Hessian
of its Lagrangian `y ^ 2` is positive, and so `-y ^ 2` grows at least quadratically on the feasible
set near `0`. -/
example : ∃ σ > 0, ∀ᶠ y in 𝓝[feasibleSet (fun _ : Unit ↦ fun y : ℝ ↦ y ^ 2)
    (Empty.elim : Empty → ℝ → ℝ)] 0, -(0 : ℝ) ^ 2 + σ * ‖y - 0‖ ^ 2 ≤ -y ^ 2 := by
  have hsq : fderiv ℝ (fun y : ℝ ↦ y ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv]
    ext
    simp
  have hnsq : fderiv ℝ (fun y : ℝ ↦ -y ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).fun_neg.hasFDerivAt.fderiv]
    ext
    simp
  have hkkt : IsKKTMultiplier (fun y : ℝ ↦ -y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ y ^ 2)
      (Empty.elim : Empty → ℝ → ℝ) 0 (fun _ ↦ 2) Empty.elim :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by simp, by simp [hsq, hnsq]⟩
  -- The Lagrangian is `y ↦ y ^ 2`.
  have hL : lagrangian (fun y : ℝ ↦ -y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ y ^ 2)
      (Empty.elim : Empty → ℝ → ℝ) (fun _ ↦ 2) Empty.elim = fun y ↦ y ^ 2 := by
    ext y
    simp only [lagrangian_def, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty]
    ring
  refine exists_quadratic_growth_of_lagrangianHessian_pos hkkt (by fun_prop)
    (fun _ _ ↦ by fun_prop) (fun j ↦ j.elim) fun d _ hd ↦ ?_
  rw [← fderiv_fderiv_lagrangian_apply (by fun_prop) (fun _ _ ↦ by fun_prop) (fun j ↦ j.elim),
    hL, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, iteratedDeriv_pow]
  norm_num
  positivity
