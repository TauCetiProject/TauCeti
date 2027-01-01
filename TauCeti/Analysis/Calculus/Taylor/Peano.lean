/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Taylor's theorem with Peano remainder at a point of differentiability

Mathlib's `taylor_isLittleO` gives the remainder `o((x - x₀)ⁿ)` of the Taylor polynomial of order
`n` for a function of class `C^n` on a convex set. The remainder of order `n + 1` needs less than
class `C^(n+1)`: it is enough that the derivatives of `f` of order less than `n` are differentiable
near `x₀` and that the `n`-th derivative is differentiable at the single point `x₀`. This is the
hypothesis of pointwise results such as the convergence of the derivatives of Bernstein polynomials
at a point.

## Main statements

* `TauCeti.taylor_isLittleO_succ`: the Taylor polynomial of order `n + 1` has remainder
  `o((x - x₀)^(n+1))` when the `(n + 1)`-st derivative exists at `x₀`.

## Implementation notes

The proof adapts the induction in the proof of Mathlib's `taylor_isLittleO`
(`Mathlib/Analysis/Calculus/Taylor.lean`), with the differentiability of the `n`-th derivative at
`x₀` as the base case in place of continuity.
-/

public section

open Asymptotics Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x₀ : ℝ} {n : ℕ}
  {s : Set ℝ}

/-- Taylor's theorem with Peano remainder, for a function that is `n` times differentiable on the
whole set. The induction is that of Mathlib's `taylor_isLittleO`, with another base case. -/
private theorem taylor_isLittleO_succ_of_differentiableOn (hs : Convex ℝ s) (hx₀s : x₀ ∈ s)
    (hf : ∀ j < n, DifferentiableOn ℝ (iteratedDerivWithin j f s) s)
    (hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n f s) s x₀) :
    (fun x ↦ f x - taylorWithinEval f (n + 1) s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (n + 1) := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDerivWithin_zero] at hd
    simpa [sub_sub] using hd.hasDerivWithinAt.isLittleO
  | succ n ih =>
    have hf₀ : DifferentiableOn ℝ f s := by simpa using hf 0 n.succ_pos
    rw [iteratedDerivWithin_succ'] at hd
    convert Convex.isLittleO_pow_succ_real hs hx₀s ?_
      (ih (fun j hj ↦ iteratedDerivWithin_succ' (f := f) ▸ hf (j + 1) (Nat.succ_lt_succ hj)) hd)
      (f := fun x ↦ f x - taylorWithinEval f (n + 1 + 1) s x₀ x) using 1
    · simp
    · exact fun x hx ↦ (hf₀ x hx).hasDerivWithinAt.sub
        (hasDerivAt_taylorWithinEval_succ f (n + 1)).hasDerivWithinAt

/-- **Taylor's theorem with Peano remainder.** Let `s` be a convex set and `x₀ ∈ s`. If `f` is `n`
times differentiable within `s` near `x₀`, and its `n`-th derivative is differentiable at `x₀`
within `s`, then `f x - taylorWithinEval f (n + 1) s x₀ x = o((x - x₀)^(n+1))` as `x → x₀` within
`s`. At points other than `x₀` the `n`-th derivative need not be continuous, and the `(n + 1)`-st
derivative need not exist. -/
theorem taylor_isLittleO_succ (hs : Convex ℝ s) (hx₀s : x₀ ∈ s)
    (hf : ∀ᶠ y in 𝓝[s] x₀, ∀ j < n, DifferentiableWithinAt ℝ (iteratedDerivWithin j f s) s y)
    (hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n f s) s x₀) :
    (fun x ↦ f x - taylorWithinEval f (n + 1) s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (n + 1) := by
  -- `f` is `n` times differentiable on the convex neighbourhood `s ∩ ball x₀ r` of `x₀` in `s`
  obtain ⟨r, hr, hfr⟩ := Metric.mem_nhdsWithin_iff.1 hf
  have hball : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr
  have hx₀r : x₀ ∈ s ∩ Metric.ball x₀ r := ⟨hx₀s, Metric.mem_ball_self hr⟩
  -- the derivatives within `s ∩ ball x₀ r` are those within `s`
  have hderiv (j : ℕ) : EqOn (iteratedDerivWithin j f (s ∩ Metric.ball x₀ r))
      (iteratedDerivWithin j f s) (s ∩ Metric.ball x₀ r) := fun x hx ↦ by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_inter (Metric.isOpen_ball.mem_nhds hx.2)]
  have h := taylor_isLittleO_succ_of_differentiableOn (hs.inter (convex_ball x₀ r)) hx₀r
    (fun j hj x hx ↦
      ((hfr ⟨hx.2, hx.1⟩ j hj).mono inter_subset_left).congr (hderiv j) (hderiv j hx))
    ((hd.mono inter_subset_left).congr (hderiv n) (hderiv n hx₀r))
  have hset : (s ∩ Metric.ball x₀ r : Set ℝ) =ᶠ[𝓝[≠] x₀] s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball] with y hy
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩
  simpa only [taylorWithinEval_congr_set hset,
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hball)] using h

end TauCeti
