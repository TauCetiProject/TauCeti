/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Clopen

/-!
# Functions whose logarithm has constant second derivative

Let `f : ℝ → ℂ` be twice differentiable with `f 0 = 1` and `f' 0 = b`. If
`f'' * f - f' ^ 2 = c * f ^ 2` at every point where `f` does not vanish, then
`f t = exp (b t + c t ^ 2 / 2)` for every real `t`; in particular `f` has no zeros. Where `f` does
not vanish the hypothesis says that `(f' / f)' = c`, so `f'/f` is affine there and `f` is the
exponential of a quadratic polynomial near every point where it agrees to first order with
`g t = exp (b t + c t ^ 2 / 2)`. The set of such points is therefore open; it is closed by
continuity, and it contains `0`, so it is the whole line. No hypothesis excludes zeros of `f`:
the solution cannot reach a zero, because `g` has none.

* `TauCeti.eqOn_cexp_of_mul_sub_sq_eq_mul_sq`: the local statement, on an open preconnected set
  where `f` does not vanish, for a solution that agrees to first order with `g` at one point of it.
* `TauCeti.eq_cexp_of_mul_sub_sq_eq_mul_sq`: the global statement on the whole line.

This identifies characteristic functions satisfying such a differential equation as Gaussian, for
example in the characterization of the normal law by the independence of the sample mean and the
sum of squared deviations.
-/

public section

open Complex Metric Set

namespace TauCeti

/-- The quadratic polynomial `b s + c s ^ 2 / 2` has derivative `b + c s`. -/
private lemma hasDerivAt_mul_add_mul_sq_div_two (b c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ b * s + c * s ^ 2 / 2) (b + c * s) s := by
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 s := hasDerivAt_id s |>.ofReal_comp
  convert (hid.const_mul b).add ((hid.pow 2).const_mul c |>.div_const 2) using 1
  push_cast
  ring

/-- On an open preconnected set `U` where `f` does not vanish and
`f'' * f - f' ^ 2 = c * f ^ 2`, a solution that agrees to first order with
`exp (b t + c t ^ 2 / 2)` at one point of `U` agrees with it on all of `U`, and so does its
derivative with that of `exp (b t + c t ^ 2 / 2)`. -/
theorem eqOn_cexp_of_mul_sub_sq_eq_mul_sq {f f' f'' : ℝ → ℂ} {b c : ℂ} {U : Set ℝ}
    (hU : IsOpen U) (hU' : IsPreconnected U) (hf : ∀ t ∈ U, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ U, HasDerivAt f' (f'' t) t) (hne : ∀ t ∈ U, f t ≠ 0)
    (h : ∀ t ∈ U, f'' t * f t - f' t ^ 2 = c * f t ^ 2) {s : ℝ} (hs : s ∈ U)
    (h0 : f s = cexp (b * s + c * s ^ 2 / 2)) (h0' : f' s = (b + c * s) * f s) :
    EqOn f (fun t ↦ cexp (b * t + c * t ^ 2 / 2)) U ∧ EqOn f' (fun t ↦ (b + c * t) * f t) U := by
  -- On `U`, `f' / f` and `b + c ·` have the same derivative and agree at `s`.
  have hlog : EqOn (fun v ↦ f' v / f v) (fun v ↦ b + c * v) U := by
    have hd (v : ℝ) (hv : v ∈ U) : HasDerivAt (fun v ↦ f' v / f v) c v := by
      convert (hf' v hv).div (hf v hv) (hne v hv) using 1
      rw [eq_div_iff (pow_ne_zero 2 (hne v hv))]
      linear_combination (-1 : ℂ) * h v hv
    have hl (v : ℝ) : HasDerivAt (fun v : ℝ ↦ b + c * v) c v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.const_mul c).const_add b
    refine hU.eqOn_of_deriv_eq hU' (fun v hv ↦ (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v _ ↦ (hl v).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by rw [(hd v hv).deriv, (hl v).deriv]) hs ?_
    rw [h0', mul_div_assoc, div_self (hne s hs), mul_one]
  have hf'eq (v : ℝ) (hv : v ∈ U) : f' v = (b + c * v) * f v := by
    have := hlog hv
    simp only at this
    rw [← this, div_mul_cancel₀ _ (hne v hv)]
  -- Hence `f exp (-(b t + c t ^ 2 / 2))` has derivative `0` on `U` and equals `1` at `s`.
  have hratio : EqOn (fun v ↦ f v * cexp (-(b * v + c * v ^ 2 / 2))) (fun _ ↦ (1 : ℂ)) U := by
    have hd (v : ℝ) (hv : v ∈ U) :
        HasDerivAt (fun v ↦ f v * cexp (-(b * v + c * v ^ 2 / 2))) 0 v := by
      convert (hf v hv).mul (hasDerivAt_mul_add_mul_sq_div_two b c v).neg.cexp using 1
      rw [hf'eq v hv]
      ring
    refine hU.eqOn_of_deriv_eq hU' (fun v hv ↦ (hd v hv).differentiableAt.differentiableWithinAt)
      (differentiableOn_const 1) (fun v hv ↦ by rw [(hd v hv).deriv, deriv_const]) hs ?_
    rw [h0, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine ⟨fun u hu ↦ ?_, hf'eq⟩
  have := hratio hu
  simp only at this
  calc f u = f u * cexp (-(b * u + c * u ^ 2 / 2)) * cexp (b * u + c * u ^ 2 / 2) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = _ := by rw [this, one_mul]

/-- If `f : ℝ → ℂ` is twice differentiable with `f 0 = 1`, `f' 0 = b` and
`f'' t * f t - f' t ^ 2 = c * f t ^ 2` wherever `f t ≠ 0`, then `f t = exp (b t + c t ^ 2 / 2)`
for every real `t`. -/
theorem eq_cexp_of_mul_sub_sq_eq_mul_sq {f f' f'' : ℝ → ℂ} {b c : ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (h : ∀ t, f t ≠ 0 → f'' t * f t - f' t ^ 2 = c * f t ^ 2) (h0 : f 0 = 1) (h0' : f' 0 = b)
    (t : ℝ) : f t = cexp (b * t + c * t ^ 2 / 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s ↦ (hf s).continuousAt
  -- The set where `f` agrees with `exp (b t + c t ^ 2 / 2)` to first order is clopen and
  -- contains `0`.
  set E : Set ℝ := {s | f s = cexp (b * s + c * s ^ 2 / 2) ∧ f' s = (b + c * s) * f s}
  have hclosed : IsClosed E := by
    have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun s ↦ (hf' s).continuousAt
    exact (isClosed_eq hfc (by fun_prop)).inter (isClosed_eq hf'c (by fun_prop))
  have hopen : IsOpen E := by
    refine isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball s ε ⊆ {u | f u ≠ 0} :=
      Metric.isOpen_iff.1 (isOpen_ne_fun hfc continuous_const) s
        (by rw [mem_ofPred_eq, hs.1]; exact Complex.exp_ne_zero _)
    have hball' := eqOn_cexp_of_mul_sub_sq_eq_mul_sq isOpen_ball
      (convex_ball s ε).isPreconnected (fun v _ ↦ hf v) (fun v _ ↦ hf' v) (fun v hv ↦ hball hv)
      (fun v hv ↦ h v (hball hv)) (mem_ball_self hε) hs.1 hs.2
    exact Filter.mem_of_superset (ball_mem_nhds s hε) fun u hu ↦ ⟨hball'.1 hu, hball'.2 hu⟩
  have h0E : (0 : ℝ) ∈ E := ⟨by simp [h0], by simp [h0, h0']⟩
  have hE : E = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0E⟩
  exact (hE ▸ mem_univ t : t ∈ E).1

end TauCeti
