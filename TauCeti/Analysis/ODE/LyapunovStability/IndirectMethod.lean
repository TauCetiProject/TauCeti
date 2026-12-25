/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Matrix.ContinuousBilinearForm
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Criteria
import TauCeti.Analysis.Matrix.Exponential.Lyapunov.Indefinite
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.ODE.LyapunovStability.Chetaev
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# Lyapunov's indirect method: stability and instability from the linearization

Let `f : (n → ℝ) → n → ℝ` be a vector field whose derivative at `x₀` is given by a matrix `A`.
The linearization `x′ = A (x - x₀)` decides the stability of `x₀` for `x′ = f x`, unless the largest
real part of an eigenvalue of `A` is zero.

* If `f` is continuously differentiable with `f x₀ = 0`, and every complex eigenvalue of `A` has
  negative real part, then `x₀` is exponentially stable (`TauCeti.isExponentiallyStable_of_re_neg`).
* If some complex eigenvalue of `A` has positive real part, then `x₀` is not Lyapunov stable
  (`TauCeti.not_isLyapunovStable_of_re_pos`). It is enough here that `f` is differentiable at `x₀`
  and continuous near `x₀` (`TauCeti.not_isLyapunovStable_of_hasFDerivAt_of_re_pos`).

Both proofs use a quadratic function `V x = (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)`. Its derivative along `f` is
`w ⬝ᵥ (Aᵀ P + P A) *ᵥ w` up to a term that is small compared with `‖w‖ ^ 2`, where `w = x - x₀`.

* In the stable case Lyapunov's matrix theorem `Matrix.isHurwitz_iff_forall_posDef_exists_posDef`
  gives a positive definite `P` with `Aᵀ P + P A = -1`. Then `V` is comparable with the squared
  distance to `x₀`, and near `x₀` its derivative along `f` is at most a negative multiple of `V`, so
  `TauCeti.isExponentiallyStable_of_lyapunov` applies.
* In the unstable case `Matrix.exists_lyapunov_eq_smul_add_of_re_pos` gives a symmetric `P` with
  `Aᵀ P + P A = c P + Q`, where `c > 0`, `Q` is positive definite, and `P` is positive at some
  vector. So `V` takes positive values arbitrarily close to `x₀`, and near `x₀` its derivative along
  `f` is positive wherever `V` is. Chetaev's theorem `TauCeti.not_isLyapunovStable_of_chetaev`
  applies.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.10.
* E. D. Sontag, *Mathematical Control Theory*, 2nd ed., Springer, 1998, proof of Theorem 19, and
  Proposition 5.8.5 and Corollary 5.8.7 for the instability.
-/

public section

open Filter Matrix Metric Topology

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Let `B` be the bilinear form `(u, v) ↦ u ⬝ᵥ P *ᵥ v`. The derivative `B w u + B u w` of
`v ↦ B v v` at `w` in the direction `u` differs from its value `w ⬝ᵥ (Aᵀ P + P A) *ᵥ w` for
`u = A *ᵥ w` by at most `2 ‖B‖ ‖w‖ ‖u - A *ᵥ w‖`. -/
private theorem abs_toContinuousLinearMap₂'_add_sub_le (A P : Matrix n n ℝ) (w u : n → ℝ) :
    |P.toContinuousLinearMap₂' w u + P.toContinuousLinearMap₂' u w -
        w ⬝ᵥ (Aᵀ * P + P * A) *ᵥ w| ≤
      2 * (‖P.toContinuousLinearMap₂'‖ * ‖w‖ * ‖u - A *ᵥ w‖) := by
  set B := P.toContinuousLinearMap₂'
  have hB : ∀ u v, B u v = u ⬝ᵥ P *ᵥ v := toContinuousLinearMap₂'_apply P
  set g := u - A *ᵥ w
  have hsplit : B w u + B u w - w ⬝ᵥ (Aᵀ * P + P * A) *ᵥ w = B w g + B g w := by
    simp only [g, hB, mulVec_sub, dotProduct_sub, sub_dotProduct, add_mulVec, dotProduct_add,
      ← mulVec_mulVec]
    rw [dotProduct_mulVec w Aᵀ, vecMul_transpose]
    ring
  have h₁ : |B w g| ≤ ‖B‖ * ‖w‖ * ‖g‖ := B.le_opNorm₂ _ _
  have h₂ : |B g w| ≤ ‖B‖ * ‖g‖ * ‖w‖ := B.le_opNorm₂ _ _
  rw [hsplit]
  linarith [abs_add_le (B w g) (B g w)]

/-- A remainder `g` that is at most `ε ‖w‖ / (‖B‖ + 1)` contributes at most `ε ‖w‖ ^ 2`. -/
private theorem mul_norm_mul_norm_le {F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] {b ε : ℝ} (hb : 0 ≤ b) {w : F} {g : G}
    (hg : ‖g‖ ≤ ε / (b + 1) * ‖w‖) : b * ‖w‖ * ‖g‖ ≤ ε * ‖w‖ ^ 2 := by
  calc b * ‖w‖ * ‖g‖ ≤ (b + 1) * ‖w‖ * (ε / (b + 1) * ‖w‖) := by gcongr; linarith
    _ = ε * ‖w‖ ^ 2 := by field_simp

omit [DecidableEq n] in
/-- The square of the sup norm is at most the sum of the squares. -/
private theorem norm_sq_le_sum_sq (w : n → ℝ) : ‖w‖ ^ 2 ≤ ∑ i, w i ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using Pi.norm_pow_le_sum_norm_pow w two_ne_zero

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
  have hVd : ∀ x, HasFDerivAt V (B.flip (x - x₀) + B (x - x₀)) x := fun x ↦
    (hasFDerivAt_comp_sub (f := fun z ↦ B z z) x₀).2 (B.hasFDerivAt_apply_self (x - x₀))
  have hVderiv : ∀ x v, fderiv ℝ V x v = B (x - x₀) v + B v (x - x₀) := fun x v ↦ by
    rw [(hVd x).fderiv, add_apply, ContinuousLinearMap.flip_apply, add_comm]
  -- `V` is comparable with the squared distance to `x₀` ...
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := P) fun x hx ↦ by
    simpa using hP.dotProduct_mulVec_pos hx
  have hVup : ∀ x, V x ≤ ‖B‖ * dist x x₀ ^ 2 := fun x ↦
    (le_abs_self _).trans (by simpa [V, dist_eq_norm] using B.abs_re_apply_self_le (x - x₀))
  -- ... and the remainder `f x - A *ᵥ (x - x₀)` is small compared with `x - x₀` near `x₀`.
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.1
    (((hf.differentiable one_ne_zero) x₀).hasFDerivAt.isLittleO.def
      (by positivity : (0 : ℝ) < 1 / 4 / (‖B‖ + 1)))
  refine isExponentiallyStable_of_lyapunov hf hr
    (fun x _ ↦ (hVd x).differentiableAt.differentiableWithinAt) (a := c) (b := ‖B‖)
    (κ := 1 / (2 * (‖B‖ + 1))) hc (by positivity) (fun x _ ↦ ?_) (fun x _ ↦ hVup x)
    fun x hx ↦ ?_
  · rw [dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) hc.le).trans
      ((hlow _).trans_eq (hB _ _).symm)
  · -- Near `x₀` the derivative of `V` along `f` is at most `-(‖x - x₀‖ ^ 2 / 2)`.
    have hfd : fderiv ℝ V x (f x) ≤ -(‖x - x₀‖ ^ 2 / 2) := by
      have h := hrem (mem_ball.1 hx)
      rw [hf₀, sub_zero, hA] at h
      have h₁ := (abs_le.1 (abs_toContinuousLinearMap₂'_add_sub_le A P (x - x₀) (f x))).2
      have h₂ := mul_norm_mul_norm_le (norm_nonneg B) h
      have h₃ := norm_sq_le_sum_sq (x - x₀)
      rw [hPA, neg_mulVec, one_mulVec, dotProduct_neg, dotProduct_self_eq_sum_sq] at h₁
      rw [hVderiv]
      linarith
    have hκV : 1 / (2 * (‖B‖ + 1)) * V x ≤ ‖x - x₀‖ ^ 2 / 2 := by
      have h := hVup x
      rw [dist_eq_norm] at h
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg ‖x - x₀‖, norm_nonneg B]
    linarith

/-- **Instability from the linearization.** Let `f : (n → ℝ) → n → ℝ` be continuous near `x₀` and
differentiable at `x₀`, with the matrix `A` as its derivative there. If some complex eigenvalue of
`A` has positive real part, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_of_re_pos {f : (n → ℝ) → n → ℝ} {x₀ : n → ℝ}
    {A : Matrix n n ℝ} (hf : ∀ᶠ x in 𝓝 x₀, ContinuousAt f x)
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap x₀)
    (hre : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) : ¬IsLyapunovStable f x₀ := by
  intro hst
  have hf₀ := hst.eq_zero
  obtain ⟨P, c, Q, -, hc, hQ, hPA, y, hy⟩ := exists_lyapunov_eq_smul_add_of_re_pos A hre
  -- `V x = B (x - x₀) (x - x₀)` for the bilinear form `B` of `P`.
  set B := P.toContinuousLinearMap₂'
  have hB : ∀ u v, B u v = u ⬝ᵥ P *ᵥ v := toContinuousLinearMap₂'_apply P
  set V : (n → ℝ) → ℝ := fun x ↦ B (x - x₀) (x - x₀)
  have hVd (x : n → ℝ) : HasFDerivAt V (B.flip (x - x₀) + B (x - x₀)) x :=
    (hasFDerivAt_comp_sub (f := fun z ↦ B z z) x₀).2 (B.hasFDerivAt_apply_self (x - x₀))
  obtain ⟨a, ha, hlow⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := Q) fun x hx ↦ by
    simpa using hQ.dotProduct_mulVec_pos hx
  -- Near `x₀` the field is continuous and the remainder `f x - A *ᵥ (x - x₀)` is small.
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hf.and (hA.isLittleO.def (by positivity : (0 : ℝ) < a / 4 / (‖B‖ + 1))))
  refine not_isLyapunovStable_of_chetaev (V := V)
    (fun x hx ↦ (hball (mem_ball.1 hx)).1.continuousWithinAt) hr (by fun_prop) ?_
    (fun x hx hVx ↦ ?_) hst
  · -- `V` is positive at the points `x₀ + s y` for `s ≠ 0`.
    have hc : Continuous fun s : ℝ ↦ x₀ + s • y := by fun_prop
    refine mem_closure_of_tendsto (b := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds
      (hc.tendsto' 0 x₀ (by simp))) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
    have : V (x₀ + s • y) = s * (s * (y ⬝ᵥ P *ᵥ y)) := by
      simp only [V, hB, add_sub_cancel_left, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
    rw [Set.mem_ofPred_eq, this]
    positivity
  · have h := (hball (mem_ball.1 hx)).2
    rw [hf₀, sub_zero, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] at h
    have h₁ := (abs_le.1 (abs_toContinuousLinearMap₂'_add_sub_le A P (x - x₀) (f x))).1
    have h₂ := mul_norm_mul_norm_le (norm_nonneg B) h
    have h₃ := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq (x - x₀)) ha.le
    rw [hPA, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, ← hB, smul_eq_mul] at h₁
    rw [(hVd x).fderiv, add_apply, ContinuousLinearMap.flip_apply]
    have h₄ : 0 < c * B (x - x₀) (x - x₀) := mul_pos hc hVx
    have h₅ : 0 ≤ a * ‖x - x₀‖ ^ 2 := by positivity
    linarith [hlow (x - x₀)]

/-- **Lyapunov's indirect method for instability.** Let `f : (n → ℝ) → n → ℝ` be continuously
differentiable, and let its derivative at `x₀` be the matrix `A`: `fderiv ℝ f x₀ v = A *ᵥ v` for all
`v`. If some complex eigenvalue of `A` has positive real part, then `x₀` is not Lyapunov stable.

See Sontag, *Mathematical Control Theory*, Corollary 5.8.7. -/
theorem not_isLyapunovStable_of_re_pos {f : (n → ℝ) → n → ℝ} {x₀ : n → ℝ} {A : Matrix n n ℝ}
    (hf : ContDiff ℝ 1 f) (hA : ∀ v, fderiv ℝ f x₀ v = A *ᵥ v)
    (hre : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) : ¬IsLyapunovStable f x₀ := by
  refine not_isLyapunovStable_of_hasFDerivAt_of_re_pos
    (.of_forall fun x ↦ hf.continuous.continuousAt) ?_ hre
  convert (hf.differentiable one_ne_zero x₀).hasFDerivAt using 1
  ext1 v
  exact (hA v).symm

end TauCeti
