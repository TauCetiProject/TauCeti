/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The Taylor series of the logarithm of a function without zeros on a disc

Let `f` be holomorphic and without zeros on the disc `ball c r`. Then `f = f(c) exp g` there, with
`g` holomorphic and `g(c) = 0`. Since `g' = f' / f`, the Taylor series of `g` at `c` is
`∑ₙ (f'/f)⁽ⁿ⁾(c) / (n + 1)! (z - c)ⁿ⁺¹`, and it converges in the whole disc.

## Main results

* `DifferentiableOn.exists_hasSum_iteratedDeriv_logDeriv_and_eq_mul_exp`: `f(z)` is `f(c)` times the
  exponential of the sum of this series, for every `z` in the disc.
-/

public section

open Metric Set
open scoped Nat

/-- **The Taylor series of `log f`.** If `f` is holomorphic and has no zero on `ball c r`, then for
`z` in this disc the series `∑ₙ (f'/f)⁽ⁿ⁾(c) / (n + 1)! (z - c)ⁿ⁺¹` converges, and `f(z)` is
`f(c)` times the exponential of its sum. -/
theorem DifferentiableOn.exists_hasSum_iteratedDeriv_logDeriv_and_eq_mul_exp
    {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (h0 : ∀ w ∈ ball c r, f w ≠ 0) (hz : z ∈ ball c r) :
    ∃ S : ℂ, HasSum (fun n : ℕ ↦
        iteratedDeriv n (logDeriv f) c / ((n + 1)! : ℕ) * (z - c) ^ (n + 1)) S ∧
      f z = f c * Complex.exp S := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hc : c ∈ ball c r := mem_ball_self hr
  obtain ⟨L, hL, _, hLf⟩ := (hf.analyticOnNhd isOpen_ball).exists_eqOn_exp_comp_ball h0
    (Complex.exp_log (h0 c hc))
  have hexp : ∀ w ∈ ball c r, Complex.exp (L w) = f w := fun w hw ↦ hLf hw
  have hev : _root_.deriv L =ᶠ[nhds c] _root_.logDeriv f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) fun _ hw ↦
      TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hL.differentiableOn hLf hw
  refine ⟨L z - L c, ?_, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_on_ball hL.differentiableOn hz)
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
      iteratedDeriv_zero] at h
    refine h.congr_fun fun n ↦ ?_
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, smul_eq_mul, smul_eq_mul]
    ring
  · rw [← hexp z hz, ← hexp c hc, ← Complex.exp_add, add_sub_cancel]
