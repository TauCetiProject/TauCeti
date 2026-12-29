/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedDeriv.Polynomial

/-!
# Taylor's theorem with Peano remainder at a point of differentiability

Mathlib's `taylor_isLittleO` gives the remainder `o((x - x₀)ⁿ)` of the Taylor polynomial of order
`n` for a function of class `C^n` on a convex set. The remainder of order `n + 1` needs less than
class `C^(n+1)`: it is enough that `f` is of class `C^n` near `x₀` and that its `n`-th derivative is
differentiable at the single point `x₀`. This is the hypothesis of pointwise results such as the
convergence of the derivatives of Bernstein polynomials at a point.

## Main statements

* `taylor_isLittleO_succ`: the Taylor polynomial of order `n + 1` has remainder
  `o((x - x₀)^(n+1))` when the `(n + 1)`-st derivative exists at `x₀`.
* `contDiff_taylorWithinEval`: the Taylor polynomial is a smooth function.
* `iteratedDerivWithin_taylorWithinEval_self`: the Taylor polynomial of order `n` has the same
  derivatives of order at most `n` at `x₀` as the function.
-/

public section

open Asymptotics Filter Set Topology
open scoped ContDiff Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x₀ : ℝ} {n : ℕ}
  {s : Set ℝ}

/-- Taylor's theorem with Peano remainder, for a function of class `C^n` on the whole set. -/
private theorem taylor_isLittleO_succ_of_contDiffOn (hs : Convex ℝ s) (hx₀s : x₀ ∈ s)
    (hf : ContDiffOn ℝ n f s) (hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n f s) s x₀) :
    (fun x ↦ f x - taylorWithinEval f (n + 1) s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (n + 1) := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDerivWithin_zero] at hd
    simpa [sub_sub] using hd.hasDerivWithinAt.isLittleO
  | succ n ih =>
    rcases s.eq_singleton_or_nontrivial hx₀s with rfl | hs'
    · simp
    replace hs' := uniqueDiffOn_convex hs (hs.nontrivial_iff_nonempty_interior.1 hs')
    simp only [Nat.cast_add, Nat.cast_one] at hf
    rw [iteratedDerivWithin_succ'] at hd
    convert Convex.isLittleO_pow_succ_real hs hx₀s ?_ (ih (hf.derivWithin hs' le_rfl) hd)
      (f := fun x ↦ f x - taylorWithinEval f (n + 1 + 1) s x₀ x) using 1
    · simp
    · exact fun x hx ↦ (hf.differentiableOn (by simp) _ hx).hasDerivWithinAt.sub
        (hasDerivAt_taylorWithinEval_succ f (n + 1)).hasDerivWithinAt

/-- **Taylor's theorem with Peano remainder.** If `f` is of class `C^n` within a convex set `s` at
`x₀ ∈ s`, and its `n`-th derivative is differentiable at `x₀` within `s`, then
`f x - taylorWithinEval f (n + 1) s x₀ x = o((x - x₀)^(n+1))` as `x → x₀` within `s`. The
`(n + 1)`-st derivative need not exist at any other point. -/
theorem taylor_isLittleO_succ (hs : Convex ℝ s) (hx₀s : x₀ ∈ s) (hf : ContDiffWithinAt ℝ n f s x₀)
    (hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n f s) s x₀) :
    (fun x ↦ f x - taylorWithinEval f (n + 1) s x₀ x) =o[𝓝[s] x₀] fun x ↦ (x - x₀) ^ (n + 1) := by
  -- `f` is of class `C^n` on the convex neighbourhood `t = s ∩ ball x₀ r` of `x₀` in `s`
  obtain ⟨u, hu, hx₀u, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 hu x₀ hx₀u
  rw [insert_eq_of_mem hx₀s] at hfu
  set t := s ∩ Metric.ball x₀ r
  have hball : Metric.ball x₀ r ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hr
  -- near `x₀` the sets `t` and `s` agree, so they give the same derivatives and Taylor polynomials
  have hderiv (k : ℕ) : ∀ x ∈ Metric.ball x₀ r,
      iteratedDerivWithin k f t x = iteratedDerivWithin k f s x := fun x hx ↦ by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_inter (Metric.isOpen_ball.mem_nhds hx)]
  have htaylor (x : ℝ) :
      taylorWithinEval f (n + 1) t x₀ x = taylorWithinEval f (n + 1) s x₀ x := by
    simp only [taylor_within_apply, hderiv _ x₀ (Metric.mem_ball_self hr)]
  have hd' : DifferentiableWithinAt ℝ (iteratedDerivWithin n f t) t x₀ :=
    (hd.mono inter_subset_left).congr (fun x hx ↦ hderiv n x hx.2)
      (hderiv n x₀ (Metric.mem_ball_self hr))
  have := taylor_isLittleO_succ_of_contDiffOn (hs.inter (convex_ball x₀ r))
    ⟨hx₀s, Metric.mem_ball_self hr⟩ (hfu.mono (inter_subset_inter_right _ hru)) hd'
  simpa only [htaylor, t, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hball)] using this

/-- The Taylor polynomial is a smooth function of the point at which it is evaluated. -/
@[fun_prop]
theorem contDiff_taylorWithinEval (f : ℝ → E) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) {m : ℕ∞ω} :
    ContDiff ℝ m (taylorWithinEval f n s x₀) := by
  simp only [funext (taylor_within_apply f n s x₀)]
  exact ContDiff.sum fun j _ ↦ by fun_prop

/-- The Taylor polynomial of order `n` of `f` at `x₀` has the same derivatives of order at most `n`
at `x₀` as `f`, all derivatives being taken within `s`. -/
theorem iteratedDerivWithin_taylorWithinEval_self (hs : UniqueDiffOn ℝ s) (hx₀s : x₀ ∈ s) {k : ℕ}
    (hk : k ≤ n) :
    iteratedDerivWithin k (taylorWithinEval f n s x₀) s x₀ = iteratedDerivWithin k f s x₀ := by
  have hT : taylorWithinEval f n s x₀ = fun x ↦ ∑ j ∈ Finset.range (n + 1),
      (x - x₀) ^ j • ((j ! : ℝ)⁻¹ • iteratedDerivWithin j f s x₀) := by
    ext x
    simp only [taylor_within_apply, smul_smul, mul_comm]
  rw [iteratedDerivWithin_eq_iteratedDeriv hs
    (contDiff_taylorWithinEval f n s x₀).contDiffAt hx₀s, hT,
    TauCeti.iteratedDeriv_sum_range_pow_sub_smul,
    Finset.sum_eq_single k (fun j _ hj ↦ ?_) fun hk' ↦ absurd (by simpa using hk) hk']
  · simp [Nat.descFactorial_self, smul_smul, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)]
  · rcases hj.lt_or_gt with hj | hj
    · simp [Nat.descFactorial_of_lt hj]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hj)]
