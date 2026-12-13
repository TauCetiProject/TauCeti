/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Optimization.NonlinearProgramming.FritzJohn

/-!
# Examples of Fritz John multipliers

* On the one-point set `{x : ℝ | x ^ 2 ≤ 0} = {0}`, the minimizer `0` of `f x = x` has a Fritz John
  multiplier, by `IsLocalMinOn.exists_fritzJohn`, but every Fritz John multiplier there has
  `μ₀ = 0`: the Karush–Kuhn–Tucker conditions fail.
* The continuity of the inactive constraints cannot be dropped. On `ℝ`, the constraint `g` with
  `g 0 = -1` and `g y = 1` for `y ≠ 0` cuts out `{0}`, so `f y = y` has a minimum there, but
  complementary slackness forces `μ = 0` and then `μ₀ = 0`: there is no Fritz John multiplier.
-/

open Set TauCeti.NonlinearProgramming

/-! ### The one-point set `{x ^ 2 ≤ 0}` -/

/-- On `{x : ℝ | x ^ 2 ≤ 0}`, the objective `x` has a Fritz John multiplier at `0`, and every
Fritz John multiplier there has `μ₀ = 0`. -/
example (g : Unit → ℝ → ℝ) (hg : g = fun _ x ↦ x ^ 2) :
    (∃ (μ₀ : ℝ) (μ : Unit → ℝ) (ν : Empty → ℝ), 0 ≤ μ₀ ∧ 0 ≤ μ ∧ (μ₀, μ, ν) ≠ 0 ∧
      (∀ i, μ i * g i 0 = 0) ∧
      μ₀ • fderiv ℝ id 0 + ∑ i, μ i • fderiv ℝ (g i) 0 +
        ∑ j, ν j • fderiv ℝ ((Empty.elim : Empty → ℝ → ℝ) j) 0 = 0) ∧
    ∀ (μ₀ : ℝ) (μ : Unit → ℝ) (ν : Empty → ℝ),
      μ₀ • fderiv ℝ id 0 + ∑ i, μ i • fderiv ℝ (g i) 0 +
        ∑ j, ν j • fderiv ℝ ((Empty.elim : Empty → ℝ → ℝ) j) 0 = 0 → μ₀ = 0 := by
  subst hg
  refine ⟨?_, fun μ₀ μ ν hsum ↦ ?_⟩
  · -- The objective `x` has a minimum at `0` on the feasible set `{0}`.
    have hmin : IsLocalMinOn id (feasibleSet (fun _ : Unit ↦ fun x : ℝ ↦ x ^ 2)
        (Empty.elim : Empty → ℝ → ℝ)) 0 :=
      (isMinOn_iff.2 fun y hy ↦ by
        have hy0 : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 <|
          le_antisymm ((mem_feasibleSet.1 hy).1 ()) (sq_nonneg y)
        simp [hy0]).isLocalMinOn
    exact hmin.exists_fritzJohn (by simp) (fun _ hi ↦ (hi (by simp)).elim) fun j ↦ j.elim
  · -- The derivative of `x ^ 2` vanishes at `0`, so evaluating at `1` leaves `μ₀ = 0`.
    simpa using DFunLike.congr_fun hsum 1

/-! ### A discontinuous inactive constraint -/

/-- With the discontinuous constraint `g 0 = -1`, `g y = 1` for `y ≠ 0`, the objective `y` has a
minimum at `0` on the feasible set `{0}`, but no Fritz John multiplier there. -/
example (g : Unit → ℝ → ℝ) (hg : g = fun _ y ↦ if y = 0 then -1 else 1) :
    IsLocalMinOn id (feasibleSet g (Empty.elim : Empty → ℝ → ℝ)) 0 ∧
    ¬∃ (μ₀ : ℝ) (μ : Unit → ℝ) (ν : Empty → ℝ), 0 ≤ μ₀ ∧ 0 ≤ μ ∧ (μ₀, μ, ν) ≠ 0 ∧
      (∀ i, μ i * g i 0 = 0) ∧
      μ₀ • fderiv ℝ id 0 + ∑ i, μ i • fderiv ℝ (g i) 0 +
        ∑ j, ν j • fderiv ℝ ((Empty.elim : Empty → ℝ → ℝ) j) 0 = 0 := by
  subst hg
  refine ⟨(isMinOn_iff.2 fun y hy ↦ ?_).isLocalMinOn, ?_⟩
  · have hy0 : y = 0 := by
      by_contra hy0
      have := (mem_feasibleSet.1 hy).1 ()
      simp only [hy0, ite_false] at this
      norm_num at this
    simp [hy0]
  · rintro ⟨μ₀, μ, ν, -, -, hne, hμg, hsum⟩
    -- The constraint is inactive at `0`, so complementary slackness forces `μ = 0`.
    have hμ : μ = 0 := funext fun i ↦ by simpa using hμg i
    -- Evaluating the relation at `1` then leaves `μ₀ = 0`.
    have hμ₀ : μ₀ = 0 := by simpa [hμ] using DFunLike.congr_fun hsum 1
    exact hne (by simp [hμ₀, hμ, Subsingleton.elim ν 0])
