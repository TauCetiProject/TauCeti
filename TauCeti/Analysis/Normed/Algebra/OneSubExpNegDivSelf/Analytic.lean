/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analyticity of `(1 - exp (-a)) / a`

Let `𝕂` be a nontrivially normed field of characteristic zero on which `ℚ`, with its usual topology,
acts continuously, such as `ℝ` or `ℂ`; this excludes `p`-adic fields. In every complete normed
algebra over `𝕂`, the series `oneSubExpNegDivSelf 𝕂 a = ∑ n, (n + 1)!⁻¹ • (-a)ⁿ` has infinite radius
of convergence, so it is analytic, and in particular smooth, in `a`.

## Main results

* `analyticAt_oneSubExpNegDivSelf`, `contDiff_oneSubExpNegDivSelf`: analyticity and smoothness.
-/

public section

open Filter NormedSpace
open scoped Topology ContDiff

noncomputable section

section Analytic

variable {𝕂 A : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
  [NormedRing A] [NormedAlgebra 𝕂 A]

/-- The series defining `oneSubExpNegDivSelf` has infinite radius of convergence. -/
private theorem radius_ofScalars_inv_factorial_succ :
    (FormalMultilinearSeries.ofScalars A fun n ↦ ((n + 1).factorial⁻¹ : 𝕂)).radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A _
    (.of_forall fun n ↦ inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))) ?_
  have h : Tendsto (fun n : ℕ ↦ ‖((n + 2 : ℕ) : 𝕂)⁻¹‖) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp (tendsto_add_atTop_nat 2)).norm
  refine h.congr fun n ↦ ?_
  have h0 : ((n + 1).factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← norm_div, Nat.succ_eq_add_one, Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
    mul_div_cancel_right₀ _ (inv_ne_zero h0)]

variable [CompleteSpace A]

/-- The function `(1 - exp (-a)) / a` is analytic at every point of a complete normed algebra
over a field `𝕂` as above, on which `ℚ` acts continuously. -/
theorem analyticAt_oneSubExpNegDivSelf (a : A) :
    AnalyticAt 𝕂 (oneSubExpNegDivSelf 𝕂 : A → A) a := by
  have h := (FormalMultilinearSeries.ofScalars A fun n ↦ ((n + 1).factorial⁻¹ : 𝕂))
    |>.hasFPowerSeriesOnBall (by simp [radius_ofScalars_inv_factorial_succ])
  rw [radius_ofScalars_inv_factorial_succ] at h
  refine ((h.analyticAt_of_mem (y := -a) (by simp)).comp analyticAt_id.neg).congr
    (.of_forall fun b ↦ ?_)
  rw [oneSubExpNegDivSelf_eq_tsum]
  exact FormalMultilinearSeries.ofScalars_sum_eq _ _

/-- The function `(1 - exp (-a)) / a` is smooth on a complete normed algebra over a field `𝕂` as
above, on which `ℚ` acts continuously. -/
@[fun_prop]
theorem contDiff_oneSubExpNegDivSelf {n : ℕ∞ω} :
    ContDiff 𝕂 n (oneSubExpNegDivSelf 𝕂 : A → A) :=
  contDiff_iff_contDiffAt.2 fun a ↦ (analyticAt_oneSubExpNegDivSelf a).contDiffAt

end Analytic
