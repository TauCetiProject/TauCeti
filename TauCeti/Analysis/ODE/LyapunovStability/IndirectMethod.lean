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
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# Lyapunov's indirect method: stability and instability from the linearization

Let `f : (n → ℝ) → n → ℝ` be a vector field with `f x₀ = 0` whose derivative at `x₀` is given by a
matrix `A`. The linearization `x′ = A (x - x₀)` decides the stability of `x₀` for `x′ = f x`,
unless the largest real part of an eigenvalue of `A` is zero.

* If `f` is continuously differentiable and every complex eigenvalue of `A` has
  negative real part, then `x₀` is exponentially stable (`TauCeti.isExponentiallyStable_of_re_neg`).
* If some complex eigenvalue of `A` has positive real part, then `x₀` is not Lyapunov stable
  (`TauCeti.not_isLyapunovStable_of_re_pos`). Here `f` need not be continuous away from `x₀`, and
  `f x₀ = 0` is not assumed, since a Lyapunov stable point is an equilibrium.

Both proofs use a quadratic function `V x = (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)`. Its derivative along `f` is
`w ⬝ᵥ (Aᵀ P + P A) *ᵥ w` up to a term that is small compared with `‖w‖ ^ 2`, where `w = x - x₀`.

* In the stable case Lyapunov's matrix theorem `Matrix.isHurwitz_iff_forall_posDef_exists_posDef`
  gives a positive definite `P` with `Aᵀ P + P A = -1`. Then `V` is comparable with the squared
  distance to `x₀`, and near `x₀` its derivative along `f` is at most a negative multiple of `V`, so
  `TauCeti.isExponentiallyStable_of_lyapunov` applies.
* In the unstable case `Matrix.exists_lyapunov_eq_smul_add_of_re_pos` gives a symmetric `P` with
  `Aᵀ P + P A = c P + Q`, where `c > 0`, `Q` is positive definite, and `P` is positive at some
  vector. So `V` takes positive values arbitrarily close to `x₀`, and near `x₀` its derivative along
  `f` is at least `c V`. The form `TauCeti.not_isLyapunovStable_of_forall_exists_le_fderiv` of
  Chetaev's theorem applies.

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

/-- **The derivative of a quadratic function along a field.** Let `f x₀ = 0` and let `A` be the
derivative of `f` at `x₀`. Near `x₀` the derivative of `V x = (x - x₀) ⬝ᵥ P *ᵥ (x - x₀)` along `f`
differs from its value `w ⬝ᵥ (Aᵀ P + P A) *ᵥ w` for the linearization, where `w = x - x₀`, by at
most `ε ∑ i, w i ^ 2`. -/
private theorem eventually_abs_fderiv_sub_le {f : (n → ℝ) → n → ℝ} {x₀ : n → ℝ} {A : Matrix n n ℝ}
    (hA : HasFDerivAt f A.mulVecLin.toContinuousLinearMap x₀) (hf₀ : f x₀ = 0) (P : Matrix n n ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀,
      |fderiv ℝ (fun x ↦ P.toContinuousLinearMap₂' (x - x₀) (x - x₀)) x (f x) -
        (x - x₀) ⬝ᵥ (Aᵀ * P + P * A) *ᵥ (x - x₀)| ≤ ε * ∑ i, (x - x₀) i ^ 2 := by
  set B := P.toContinuousLinearMap₂'
  filter_upwards [hA.isLittleO.def (by positivity : (0 : ℝ) < ε / (2 * (‖B‖ + 1)))] with x hx
  have hVd : HasFDerivAt (fun x ↦ B (x - x₀) (x - x₀)) (B.flip (x - x₀) + B (x - x₀)) x :=
    (hasFDerivAt_comp_sub (f := fun z ↦ B z z) x₀).2 (B.hasFDerivAt_apply_self (x - x₀))
  rw [hf₀, sub_zero, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply] at hx
  rw [hVd.fderiv, add_apply, ContinuousLinearMap.flip_apply, ← toContinuousLinearMap₂'_mulVec_add]
  set w := x - x₀
  set g := f x - A *ᵥ w
  have hsplit : B (f x) w + B w (f x) - (B w (A *ᵥ w) + B (A *ᵥ w) w) = B w g + B g w := by
    simp only [g, map_sub, _root_.sub_apply]
    ring
  have h₁ : |B w g| ≤ ‖B‖ * ‖w‖ * ‖g‖ := B.le_opNorm₂ _ _
  have h₂ : |B g w| ≤ ‖B‖ * ‖g‖ * ‖w‖ := B.le_opNorm₂ _ _
  have h₃ : ‖w‖ ^ 2 ≤ ∑ i, w i ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using Pi.norm_pow_le_sum_norm_pow w two_ne_zero
  rw [hsplit]
  calc |B w g + B g w| ≤ 2 * (‖B‖ + 1) * ‖w‖ * ‖g‖ := by
        linarith [abs_add_le (B w g) (B g w), mul_nonneg (norm_nonneg w) (norm_nonneg g)]
    _ ≤ 2 * (‖B‖ + 1) * ‖w‖ * (ε / (2 * (‖B‖ + 1)) * ‖w‖) := by gcongr
    _ = ε * ‖w‖ ^ 2 := by field_simp
    _ ≤ ε * ∑ i, w i ^ 2 := by gcongr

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
  -- `V` is comparable with the squared distance to `x₀`.
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := P) fun x hx ↦ by
    simpa using hP.dotProduct_mulVec_pos hx
  have hsq (x : n → ℝ) : dist x x₀ ^ 2 ≤ ∑ i, (x - x₀) i ^ 2 := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, sq_abs] using
      Pi.norm_pow_le_sum_norm_pow (x - x₀) two_ne_zero
  have hVup : ∀ x, V x ≤ ‖B‖ * dist x x₀ ^ 2 := fun x ↦
    (le_abs_self _).trans (by simpa [V, dist_eq_norm] using B.abs_re_apply_self_le (x - x₀))
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.1 (eventually_abs_fderiv_sub_le
    (((hf.differentiable one_ne_zero) x₀).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext hA)) hf₀ P one_half_pos)
  refine isExponentiallyStable_of_lyapunov hf hr (V := V) (by fun_prop) (a := c) (b := ‖B‖)
    (κ := 1 / (2 * (‖B‖ + 1))) hc (by positivity) (fun x _ ↦ ?_) (fun x _ ↦ hVup x)
    fun x hx ↦ ?_
  · exact (mul_le_mul_of_nonneg_left (hsq x) hc.le).trans ((hlow _).trans_eq (hB _ _).symm)
  · -- Near `x₀` the derivative of `V` along `f` is at most `-(dist x x₀ ^ 2 / 2)`.
    have hfd := (abs_le.1 (hrem (mem_ball.1 hx))).2
    rw [hPA, neg_mulVec, one_mulVec, dotProduct_neg, dotProduct_self_eq_sum_sq] at hfd
    have hκV : 1 / (2 * (‖B‖ + 1)) * V x ≤ dist x x₀ ^ 2 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (dist x x₀), norm_nonneg B, hVup x]
    linarith [hsq x]

/-- **Lyapunov's indirect method for instability.** Let the derivative of `f : (n → ℝ) → n → ℝ` at
`x₀` be the matrix `A`: `fderiv ℝ f x₀ v = A *ᵥ v` for all `v`. If some complex eigenvalue of `A`
has positive real part, then `x₀` is not Lyapunov stable. The field need not be continuous at other
points than `x₀`.

See Sontag, *Mathematical Control Theory*, Corollary 5.8.7, for continuously differentiable
fields. -/
theorem not_isLyapunovStable_of_re_pos {f : (n → ℝ) → n → ℝ} {x₀ : n → ℝ} {A : Matrix n n ℝ}
    (hA : ∀ v, fderiv ℝ f x₀ v = A *ᵥ v)
    (hre : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) : ¬IsLyapunovStable f x₀ := by
  intro hst
  obtain ⟨P, c, Q, -, hc, hQ, hPA, y, hy⟩ := exists_lyapunov_eq_smul_add_of_re_pos A hre
  -- `f` is differentiable at `x₀`, since `A ≠ 0`.
  have hf : DifferentiableAt ℝ f x₀ := by
    by_contra h
    have hA₀ : A = 0 := Matrix.ext_of_mulVec_single fun i ↦ by
      rw [← hA, fderiv_zero_of_not_differentiableAt h, zero_mulVec, _root_.zero_apply]
    obtain ⟨μ, hμ, hμ₀⟩ := hre
    obtain ⟨v, hv, hμv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1 hμ
    rw [hA₀, Matrix.map_zero _ (map_zero _), zero_mulVec, eq_comm, smul_eq_zero] at hμv
    simp [hμv.resolve_right hv] at hμ₀
  -- `V x = B (x - x₀) (x - x₀)` for the bilinear form `B` of `P`.
  set B := P.toContinuousLinearMap₂'
  have hB : ∀ u v, B u v = u ⬝ᵥ P *ᵥ v := toContinuousLinearMap₂'_apply P
  set V : (n → ℝ) → ℝ := fun x ↦ B (x - x₀) (x - x₀)
  obtain ⟨a, ha, hlow⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := Q) fun x hx ↦ by
    simpa using hQ.dotProduct_mulVec_pos hx
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.1 (eventually_abs_fderiv_sub_le
    (hf.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext hA)) hst.eq_zero P ha)
  refine not_isLyapunovStable_of_forall_exists_le_fderiv (V := V) hr (by fun_prop)
    ?_ (fun ε hε ↦ ⟨c * ε, by positivity, fun x hx hVx ↦ ?_⟩) hst
  · -- `V` is positive at the points `x₀ + s y` for `s ≠ 0`.
    have hc : Continuous fun s : ℝ ↦ x₀ + s • y := by fun_prop
    refine mem_closure_of_tendsto (b := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds
      (hc.tendsto' 0 x₀ (by simp))) (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
    have : V (x₀ + s • y) = s * (s * (y ⬝ᵥ P *ᵥ y)) := by
      simp only [V, hB, add_sub_cancel_left, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
    rw [Set.mem_ofPred_eq, this]
    positivity
  · -- Near `x₀` the derivative of `V` along `f` is at least `c V`.
    have h := (abs_le.1 (hrem (mem_ball.1 hx))).1
    rw [hPA, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, ← hB, smul_eq_mul] at h
    linarith [hlow (x - x₀), mul_le_mul_of_nonneg_left hVx hc.le]

end TauCeti
