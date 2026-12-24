/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import TauCeti.Analysis.Matrix.ContinuousBilinearForm
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Criteria
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# Lyapunov's indirect method: exponential stability

Let `f : (n → ℝ) → n → ℝ` be a continuously differentiable vector field with an equilibrium
`x₀`, whose derivative at `x₀` is given by a matrix `A`. If every complex eigenvalue of `A` has
negative real part, `TauCeti.isExponentiallyStable_of_re_neg` shows that `x₀` is exponentially
stable: the stability of the linearization `x′ = A (x - x₀)` passes to the nonlinear equation.

By Lyapunov's matrix theorem `Matrix.isHurwitz_iff_forall_posDef_exists_posDef` there is a
positive definite `P` with `Aᵀ P + P A = -1`. The quadratic function
`V x = (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)` is comparable with the squared distance to `x₀`, and its
derivative along `f` is `-(w ⬝ᵥ w)` up to a term that is small compared with `‖w‖ ^ 2`, where
`w = x - x₀`. So near `x₀` that derivative is at most a negative multiple of `V`, and
`TauCeti.isExponentiallyStable_of_lyapunov` applies.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.10.
* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Springer, 1998, proof of Theorem 19.
-/

public section

open Matrix Metric

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `P` satisfy the Lyapunov equation `Aᵀ P + P A = -1`, and let `B` be its bilinear form
`(u, v) ↦ u ⬝ᵥ P *ᵥ v`. If `u` differs from `A *ᵥ w` by at most `‖w‖ / (4 (‖B‖ + 1))`, then
`B w u + B u w`, the derivative of `v ↦ B v v` at `w` in the direction `u`, is at most
`-(‖w‖ ^ 2 / 2)`. -/
private theorem toContinuousLinearMap₂'_add_le {A P : Matrix n n ℝ} (hPA : Aᵀ * P + P * A = -1)
    {w u : n → ℝ} (hu : ‖u - A *ᵥ w‖ ≤ ‖w‖ / (4 * (‖P.toContinuousLinearMap₂'‖ + 1))) :
    P.toContinuousLinearMap₂' w u + P.toContinuousLinearMap₂' u w ≤ -(‖w‖ ^ 2 / 2) := by
  set B := P.toContinuousLinearMap₂'
  have hB : ∀ u v, B u v = u ⬝ᵥ P *ᵥ v := toContinuousLinearMap₂'_apply P
  set g := u - A *ᵥ w
  -- The linear part contributes `-(w ⬝ᵥ w)`, by the Lyapunov equation.
  have hlin : B w (A *ᵥ w) + B (A *ᵥ w) w = -(w ⬝ᵥ w) := by
    have h := congrArg (fun M : Matrix n n ℝ ↦ w ⬝ᵥ M *ᵥ w) hPA
    simp only [add_mulVec, dotProduct_add, neg_mulVec, one_mulVec, dotProduct_neg,
      ← mulVec_mulVec] at h
    rw [hB, hB, ← h, dotProduct_mulVec w Aᵀ, vecMul_transpose, add_comm]
  -- The remainder contributes at most `2 ‖B‖ ‖w‖ ‖g‖ ≤ ‖w‖ ^ 2 / 2`.
  have h1 : B w g ≤ ‖B‖ * ‖w‖ * ‖g‖ := (Real.le_norm_self _).trans (B.le_opNorm₂ _ _)
  have h2 : B g w ≤ ‖B‖ * ‖g‖ * ‖w‖ := (Real.le_norm_self _).trans (B.le_opNorm₂ _ _)
  have h3 : ‖B‖ * ‖g‖ ≤ ‖w‖ / 4 := by
    calc ‖B‖ * ‖g‖ ≤ (‖B‖ + 1) * (‖w‖ / (4 * (‖B‖ + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hu (norm_nonneg _) (by positivity)
      _ = ‖w‖ / 4 := by field_simp
  have hsplit : B w u + B u w = (B w (A *ᵥ w) + B (A *ᵥ w) w) + (B w g + B g w) := by
    simp only [g, hB, mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  have hw : ‖w‖ ^ 2 ≤ w ⬝ᵥ w := by
    simpa only [dotProduct_self_eq_sum_sq, Real.norm_eq_abs, sq_abs] using
      Pi.norm_pow_le_sum_norm_pow w two_ne_zero
  rw [hsplit, hlin]
  nlinarith [norm_nonneg w]

/-- **Lyapunov's indirect method for exponential stability.** Let `f : (n → ℝ) → n → ℝ` be
continuously differentiable with `f x₀ = 0`, and let its derivative at `x₀` be the matrix `A`:
`fderiv ℝ f x₀ v = A *ᵥ v` for all `v`. If every complex eigenvalue of `A` has negative real
part, that is, if `A` is Hurwitz (`Matrix.IsHurwitz`), then `x₀` is exponentially stable.

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.10, and Sontag,
*Mathematical Control Theory*, Theorem 19. -/
theorem isExponentiallyStable_of_re_neg {f : (n → ℝ) → n → ℝ} {x₀ : n → ℝ} {A : Matrix n n ℝ}
    (hf : ContDiff ℝ 1 f) (hf₀ : f x₀ = 0) (hA : ∀ v, fderiv ℝ f x₀ v = A *ᵥ v)
    (hre : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0) :
    IsExponentiallyStable f x₀ := by
  obtain ⟨P, hP, hPA⟩ :=
    (isHurwitz_iff_forall_posDef_exists_posDef A).mp (isHurwitz_iff.mpr hre) 1 PosDef.one
  -- `V x = B (x - x₀) (x - x₀)` for the bilinear form `B` of `P`.
  set B := P.toContinuousLinearMap₂'
  have hB : ∀ u v, B u v = u ⬝ᵥ P *ᵥ v := toContinuousLinearMap₂'_apply P
  set V : (n → ℝ) → ℝ := fun x ↦ B (x - x₀) (x - x₀)
  have hVd : ∀ x, HasFDerivAt V
      (B.precompR (n → ℝ) (x - x₀) (ContinuousLinearMap.id ℝ (n → ℝ)) +
        B.precompL (n → ℝ) (ContinuousLinearMap.id ℝ (n → ℝ)) (x - x₀)) x := fun x ↦
    B.hasFDerivAt_of_bilinear ((hasFDerivAt_id x).sub_const x₀)
      ((hasFDerivAt_id x).sub_const x₀)
  have hVderiv : ∀ x v, fderiv ℝ V x v = B (x - x₀) v + B v (x - x₀) := fun x v ↦ by
    simp [(hVd x).fderiv]
  -- `V` is comparable with the squared distance to `x₀` ...
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := P) fun x hx ↦ by
    simpa using hP.dotProduct_mulVec_pos hx
  have hVup : ∀ x, V x ≤ ‖B‖ * dist x x₀ ^ 2 := fun x ↦ by
    rw [dist_eq_norm]
    calc V x ≤ ‖V x‖ := Real.le_norm_self _
      _ ≤ ‖B‖ * ‖x - x₀‖ * ‖x - x₀‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * ‖x - x₀‖ ^ 2 := by ring
  -- ... and the remainder `f x - A *ᵥ (x - x₀)` is small compared with `x - x₀` near `x₀`.
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.1
    (((hf.differentiable one_ne_zero) x₀).hasFDerivAt.isLittleO.def
      (by positivity : (0 : ℝ) < 1 / (4 * (‖B‖ + 1))))
  refine isExponentiallyStable_of_lyapunov hf hr
    (fun x _ ↦ (hVd x).differentiableAt.differentiableWithinAt) (a := c) (b := ‖B‖)
    (κ := 1 / (2 * (‖B‖ + 1))) hc (by positivity) (fun x _ ↦ ?_) (fun x _ ↦ hVup x)
    fun x hx ↦ ?_
  · rw [dist_eq_norm]
    have hw : ‖x - x₀‖ ^ 2 ≤ ∑ i, (x - x₀) i ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using Pi.norm_pow_le_sum_norm_pow (x - x₀) two_ne_zero
    exact (mul_le_mul_of_nonneg_left hw hc.le).trans ((hlow _).trans_eq (hB _ _).symm)
  · -- Near `x₀` the derivative of `V` along `f` is at most `-(‖x - x₀‖ ^ 2 / 2)`.
    have hfd : fderiv ℝ V x (f x) ≤ -(‖x - x₀‖ ^ 2 / 2) := by
      rw [hVderiv]
      refine toContinuousLinearMap₂'_add_le hPA ?_
      have h := hrem (mem_ball.1 hx)
      rwa [hf₀, sub_zero, hA, one_div_mul_eq_div] at h
    have hκV : 1 / (2 * (‖B‖ + 1)) * V x ≤ ‖x - x₀‖ ^ 2 / 2 := by
      have h := hVup x
      rw [dist_eq_norm] at h
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg ‖x - x₀‖, norm_nonneg B]
    linarith

end TauCeti
