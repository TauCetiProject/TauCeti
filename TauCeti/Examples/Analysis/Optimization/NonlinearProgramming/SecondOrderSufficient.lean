/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Optimization.NonlinearProgramming.SecondOrderSufficient

/-!
# An example of the second-order sufficient condition

On the half-line `{y : ℝ | -y ≤ 0}`, the objective `f y = y - y ^ 2` at `0` has the multiplier
`μ = 1` of the constraint `-y ≤ 0`, with Lagrangian `L y = f y - y = -y ^ 2`. The Hessian of `L`
is negative, but the critical cone at `0` is `{0}`: the linearized cone is `{d | 0 ≤ d}` and
`f` increases to first order along every positive direction. So the second-order condition holds
vacuously, and `f` grows at least quadratically on the half-line near `0`.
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
