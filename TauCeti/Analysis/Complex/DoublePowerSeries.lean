/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Double power series in two complex variables

A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` whose coefficients satisfy
`∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on the open polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. The sum is
continuous there and holomorphic in each variable separately, by the Weierstrass test, so it is
analytic by Osgood's lemma.

## Main results

* `Complex.analyticOnNhd_tsum_mul_pow_mul_pow`: analyticity of a double power series on a
  polydisc of absolute convergence.
-/

public section

open Filter Topology

namespace Complex

/-- A double power series `∑_{m,n} c_{m,n} xᵐ yⁿ` with `∑ ‖c_{m,n}‖ r₁ᵐ r₂ⁿ < ∞` is analytic on
the polydisc `‖x‖ < r₁`, `‖y‖ < r₂`. -/
theorem analyticOnNhd_tsum_mul_pow_mul_pow {c : ℕ × ℕ → ℂ} {r₁ r₂ : ℝ}
    (h : Summable fun p : ℕ × ℕ => ‖c p‖ * r₁ ^ p.1 * r₂ ^ p.2) :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2)
      {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂} := by
  set D : Set (ℂ × ℂ) := {q | ‖q.1‖ < r₁ ∧ ‖q.2‖ < r₂}
  have hD : IsOpen D := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hle : ∀ p : ℕ × ℕ, ∀ x y : ℂ, ‖x‖ ≤ r₁ → ‖y‖ ≤ r₂ →
      ‖c p * x ^ p.1 * y ^ p.2‖ ≤ ‖c p‖ * r₁ ^ p.1 * r₂ ^ p.2 := fun p x y hx hy => by
    have : 0 ≤ r₁ := (norm_nonneg _).trans hx
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
  -- Transport to `Fin 2 → ℂ`, where Osgood's lemma is stated.
  let E := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  set f : ℂ × ℂ → ℂ := fun q => ∑' p : ℕ × ℕ, c p * q.1 ^ p.1 * q.2 ^ p.2
  have hc : ContinuousOn (f ∘ E) (E ⁻¹' D) :=
    continuousOn_tsum (fun p => by fun_prop) h fun p v hv => hle p _ _ hv.1.le hv.2.le
  have hd : ∀ v ∈ E ⁻¹' D, ∀ i : Fin 2,
      DifferentiableAt ℂ (fun x => (f ∘ E) (Function.update v i x)) (v i) := by
    intro v hv i
    fin_cases i
    · have h₁ : DifferentiableOn ℂ (fun x : ℂ => ∑' p : ℕ × ℕ, c p * x ^ p.1 * v 1 ^ p.2)
          (Metric.ball 0 r₁) :=
        differentiableOn_tsum_of_summable_norm h (fun p => by fun_prop) Metric.isOpen_ball
          fun p x hx => hle p _ _ (mem_ball_zero_iff.1 hx).le hv.2.le
      simpa [f, E] using h₁.differentiableAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hv.1))
    · have h₂ : DifferentiableOn ℂ (fun y : ℂ => ∑' p : ℕ × ℕ, c p * v 0 ^ p.1 * y ^ p.2)
          (Metric.ball 0 r₂) :=
        differentiableOn_tsum_of_summable_norm h (fun p => by fun_prop) Metric.isOpen_ball
          fun p y hy => hle p _ _ hv.1.le (mem_ball_zero_iff.1 hy).le
      simpa [f, E] using h₂.differentiableAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hv.2))
  intro q hq
  have hF : AnalyticAt ℂ (f ∘ E) (E.symm q) :=
    hc.analyticAt_of_differentiableAt_update
      ((hD.preimage E.continuous).mem_nhds (by simpa using hq)) hd
  have hfE : (f ∘ E) ∘ E.symm = f := funext fun x => congrArg f (E.apply_symm_apply x)
  exact hfE ▸ hF.comp (E.symm.analyticAt q)

end Complex
