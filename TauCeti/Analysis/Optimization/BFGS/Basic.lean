/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.LineSearch
public import TauCeti.Analysis.Optimization.UnitStep
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.PosDef
import TauCeti.Analysis.Matrix.LogDet.TraceInequality
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.QuasiNewton.TraceDet
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Runs of the BFGS method with a Wolfe line search

The BFGS method minimizes a function `f` on `EuclideanSpace ℝ ι`. It keeps a matrix `B k` that
approximates the Hessian, moves along the quasi-Newton direction `p = -(B k)⁻¹ ∇ f (x k)` by a step
that satisfies the Wolfe conditions, and corrects `B k` by the BFGS update along the step
`s = x (k + 1) - x k` and the change of the gradient `y = ∇ f (x (k + 1)) - ∇ f (x k)`.

The update of a positive definite matrix along `s ≠ 0` is positive definite exactly when
`0 < sᵀ y`. This file shows that the Wolfe conditions with `c₂ < 1` guarantee this condition, so
all the matrices of a run are positive definite. No nonvanishing of the gradient is needed for
this: if `∇ f (x k) = 0`, then the direction and the step are zero, and the update returns `B k`.

It then carries out the trace-determinant argument of global convergence. If the curvature
ratios `⟪s, y⟫ / ‖s‖²` and `‖y‖² / ⟪s, y⟫` of the steps stay above `m > 0` and below `M`, then
`trace (B k) - log (det (B k))` grows by at most `M - log m - 1 + log cos² θ k` per step, where
`θ k` is the angle between the gradient and the quasi-Newton direction
(`Matrix.PosDef.trace_sub_log_det_bfgsUpdate_le`), while it stays above the dimension. Hence, if
no gradient along the run vanishes, `cos² θ k` stays above a fixed `δ > 0` infinitely often, and
Zoutendijk's theorem (`TauCeti.summable_zoutendijk`) turns this into `liminf ‖∇ f (x k)‖ = 0`. A
run that reaches a stationary point stays there, so the liminf claim is immediate in that case.
When `∇ f` is Lipschitz with constant `L` on the initial sublevel set, the upper bound holds with
`M = L² / m`, so only the lower bound `m` needs to be assumed. Under Nocedal–Wright's
Assumption 6.1 the curvature ratios are bounded in this way, which is how the convergence of the
BFGS method on a strongly convex sublevel set is proved.

Near a minimizer `x⋆` with positive definite Hessian `H`, the matrices `B k` only need to
approximate `H` along the steps for the method to become fast: if
`‖(B k - H) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ → 0` (the Dennis–Moré condition), then the
quasi-Newton directions satisfy the hypothesis of the unit step theorem
`TauCeti.eventually_isWolfeStep_one_and_superlinear_of_limit_hessian`, because
`B k p = -∇ f (x k)` for the direction `p`. So the unit step is eventually a Wolfe step, and
taking it gives superlinear convergence. The condition also forces the limit of a run with `c₂ < 1`
to be a stationary point: it bounds the angle between the step and the gradient away from a right
angle, and then the curvature condition bounds the gradients by a multiple of their changes.

Nocedal and Wright derive the Dennis–Moré condition for BFGS from the growth of
`trace B - log (det B)` along the run, after the change of variables by `∇²f(x⋆)^(-1/2)`
(`Matrix.bfgsUpdate_transpose_mul_mul`). When the Hessian is Lipschitz at `x⋆`, the step and the
gradient change are nearly equal in those variables (`TauCeti.norm_sub_sub_fderiv_sub_le_mul`), and
the term they contribute to that growth is then small
(`TauCeti.norm_sq_div_inner_sub_log_sub_one_le`). The derivation is
`TauCeti.IsBFGSRun.superlinear`.

## Main definitions

* `Matrix.bfgsDirection`: the quasi-Newton direction `-B⁻¹ g`.
* `TauCeti.IsBFGSRun`: the sequences of points, matrices and step lengths of a run of the BFGS
  method with Wolfe steps.

## Main results

* `Matrix.PosDef.inner_bfgsDirection_neg`: for `B` positive definite and `g ≠ 0` the quasi-Newton
  direction is a descent direction.
* `TauCeti.IsBFGSRun.posDef`: for `c₂ < 1`, every matrix of a run is positive definite.
* `TauCeti.IsBFGSRun.dotProduct_pos_iff`: for `c₂ < 1`, the curvature condition `0 < sᵀ y` holds at
  step `k` if and only if `∇ f (x k) ≠ 0`.
* `TauCeti.IsBFGSRun.eq_of_le_of_gradient_eq_zero`: once the gradient vanishes at an iterate, the
  run stays there.
* `TauCeti.IsBFGSRun.exists_frequently_le_inner_sq_div`: for `c₂ < 1`, if no gradient along the
  run vanishes and the curvature ratios lie between `m > 0` and `M`, then the squared cosines of
  the angles between gradients and directions are at least a fixed `δ > 0` infinitely often.
* `TauCeti.IsBFGSRun.frequently_norm_gradient_lt`: for `0 < c₁` and `c₂ < 1`, if `f` is bounded
  below and `∇ f` is Lipschitz on the initial sublevel set, and the curvature ratios
  `⟪s, y⟫ / ‖s‖²` stay above `m > 0`, then `liminf ‖∇ f (x k)‖ = 0`.
* `TauCeti.IsBFGSRun.gradient_eq_zero_of_tendsto`: for `c₂ < 1`, under the Dennis–Moré condition
  with a positive definite limit, a convergent run converges to a stationary point.
* `TauCeti.IsBFGSRun.eventually_isWolfeStep_one_and_superlinear`: under the Dennis–Moré condition
  at a nondegenerate minimizer, the unit step is eventually a Wolfe step, and if it is eventually
  taken the convergence is superlinear.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.1:
  Algorithm 6.1 and (6.8); Theorem 3.6, p. 46; §6.4: Assumption 6.1, p. 153, the proof of Theorem
  6.5, p. 154, and Theorem 6.6 with its proof, pp. 158–160.
* J. E. Dennis and J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560.
-/

public section

open Filter Topology
open scoped Gradient InnerProductSpace Matrix NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Matrix

/-- The quasi-Newton direction `-B⁻¹ g` for the Hessian approximation `B` and the gradient `g`.
The inverse is Mathlib's, so the direction is `0` if `B` is singular. -/
noncomputable def bfgsDirection (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (-(B⁻¹ *ᵥ g.ofLp))

/-- The defining formula of `bfgsDirection`. -/
theorem bfgsDirection_def (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    bfgsDirection B g = WithLp.toLp 2 (-(B⁻¹ *ᵥ g.ofLp)) := (rfl)

/-- The coordinate vector of the quasi-Newton direction. -/
@[simp]
theorem ofLp_bfgsDirection (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    (bfgsDirection B g).ofLp = -(B⁻¹ *ᵥ g.ofLp) := by
  rw [bfgsDirection_def]

/-- The quasi-Newton direction for the gradient `0` is `0`. -/
@[simp]
theorem bfgsDirection_zero (B : Matrix ι ι ℝ) : bfgsDirection B 0 = 0 := by
  simp [bfgsDirection_def]

/-- The quasi-Newton equation: for invertible `B` the direction `p = bfgsDirection B g` solves
`B p = -g`. -/
theorem mulVec_bfgsDirection {B : Matrix ι ι ℝ} (hB : IsUnit B) (g : EuclideanSpace ℝ ι) :
    B *ᵥ (bfgsDirection B g).ofLp = -g.ofLp := by
  rw [ofLp_bfgsDirection, mulVec_neg, mulVec_mulVec,
    mul_nonsing_inv B (B.isUnit_iff_isUnit_det.1 hB), one_mulVec]

/-- The quasi-Newton equation `B p = -g` for invertible `B` and `p = bfgsDirection B g`, with `B`
acting on `EuclideanSpace ℝ ι` by `Matrix.toEuclideanCLM`. -/
-- Simplify before `Matrix.toEuclideanCLM_apply` rewrites the map to `Matrix.toEuclideanLin`.
@[simp↓]
theorem toEuclideanCLM_bfgsDirection {B : Matrix ι ι ℝ} (hB : IsUnit B)
    (g : EuclideanSpace ℝ ι) : toEuclideanCLM (𝕜 := ℝ) B (bfgsDirection B g) = -g :=
  WithLp.ofLp_injective 2 <| by
    rw [ofLp_toEuclideanCLM, mulVec_bfgsDirection hB, WithLp.ofLp_neg]

/-- A nonzero quasi-Newton direction comes from an invertible matrix: for singular `B` the inverse
is `0`, and so is the direction. -/
theorem isUnit_of_bfgsDirection_ne_zero {B : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    (h : bfgsDirection B g ≠ 0) : IsUnit B := by
  by_contra hB
  rw [isUnit_iff_isUnit_det] at hB
  exact h (by simp [bfgsDirection_def, nonsing_inv_apply_not_isUnit B hB])

/-- The quasi-Newton direction of a positive definite matrix and a nonzero gradient is a descent
direction. -/
theorem PosDef.inner_bfgsDirection_neg {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) : ⟪g, bfgsDirection B g⟫_ℝ < 0 := by
  have h := hB.inv.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg)
  rw [star_trivial, dotProduct_comm] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct] using h

/-- The quasi-Newton direction of an invertible matrix and a nonzero gradient is nonzero. -/
theorem bfgsDirection_ne_zero {B : Matrix ι ι ℝ} (hB : IsUnit B) {g : EuclideanSpace ℝ ι}
    (hg : g ≠ 0) : bfgsDirection B g ≠ 0 := fun h ↦ hg <| by
  simpa [h] using (mulVec_bfgsDirection hB g).symm

end Matrix

namespace TauCeti

open Matrix

/-- A run of the BFGS method with a Wolfe line search (Nocedal–Wright, Algorithm 6.1, without its
stopping test): `B 0` is positive definite, every step is a Wolfe step along the quasi-Newton
direction `-(B k)⁻¹ ∇ f (x k)`, and `B (k + 1)` is the BFGS update of `B k` along the step
`x (k + 1) - x k` with gradient change `∇ f (x (k + 1)) - ∇ f (x k)`. -/
structure IsBFGSRun (f : EuclideanSpace ℝ ι → ℝ) (c₁ c₂ : ℝ) (x : ℕ → EuclideanSpace ℝ ι)
    (B : ℕ → Matrix ι ι ℝ) (α : ℕ → ℝ) : Prop where
  /-- The initial matrix is positive definite. -/
  posDef_zero : (B 0).PosDef
  /-- Every step length satisfies the Wolfe conditions along the quasi-Newton direction. -/
  wolfe : ∀ k, IsWolfeStep f c₁ c₂ (x k) (bfgsDirection (B k) (∇ f (x k))) (α k)
  /-- The next point is reached by the step. -/
  step : ∀ k, x (k + 1) = x k + α k • bfgsDirection (B k) (∇ f (x k))
  /-- The next matrix is the BFGS update. -/
  update : ∀ k, B (k + 1) =
    bfgsUpdate (B k) (x (k + 1) - x k).ofLp (∇ f (x (k + 1)) - ∇ f (x k)).ofLp

namespace IsBFGSRun

variable {f : EuclideanSpace ℝ ι → ℝ} {c₁ c₂ : ℝ} {x : ℕ → EuclideanSpace ℝ ι}
  {B : ℕ → Matrix ι ι ℝ} {α : ℕ → ℝ}

/-- A run stays at a point where the gradient vanishes. -/
theorem succ_eq_self (hrun : IsBFGSRun f c₁ c₂ x B α) {k : ℕ} (hg : ∇ f (x k) = 0) :
    x (k + 1) = x k := by
  rw [hrun.step k, hg, bfgsDirection_zero, smul_zero, add_zero]

/-- If the gradient vanishes at `x k₀`, the run stays at `x k₀` from then on. -/
theorem eq_of_le_of_gradient_eq_zero (hrun : IsBFGSRun f c₁ c₂ x B α) {k₀ : ℕ}
    (hg : ∇ f (x k₀) = 0) {k : ℕ} (hk : k₀ ≤ k) : x k = x k₀ := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [hrun.succ_eq_self (ih ▸ hg), ih]

/-- The curvature condition at a step where the matrix is positive definite and the gradient does
not vanish. -/
private theorem dotProduct_pos_of_posDef (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1) {k : ℕ}
    (hB : (B k).PosDef) (hg : ∇ f (x k) ≠ 0) :
    0 < (x (k + 1) - x k).ofLp ⬝ᵥ (∇ f (x (k + 1)) - ∇ f (x k)).ofLp := by
  have hα := (isWolfeStep_iff.mp (hrun.wolfe k)).1
  have hd := neg_pos.2 (hB.inner_bfgsDirection_neg hg)
  have h := (mul_pos (mul_pos (sub_pos.2 hc₂) hα) hd).trans_le
    (hrun.wolfe k).mul_neg_inner_le_inner_smul_sub
  rwa [← hrun.step k, ← sub_eq_iff_eq_add'.2 (hrun.step k),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- **Positive definiteness along a BFGS run.** If the steps satisfy the Wolfe conditions with
`c₂ < 1`, then every matrix of the run is positive definite. -/
theorem posDef (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1) (k : ℕ) : (B k).PosDef := by
  induction k with
  | zero => exact hrun.posDef_zero
  | succ k ih =>
    rw [hrun.update k]
    by_cases hg : ∇ f (x k) = 0
    · simpa [hrun.succ_eq_self hg] using ih
    have hpos := hrun.dotProduct_pos_of_posDef hc₂ ih hg
    have hs : (x (k + 1) - x k).ofLp ≠ 0 := fun h ↦ by simp [h] at hpos
    exact (bfgsUpdate_posDef_iff (B k) ih hs).2 hpos

/-- **The curvature condition along a BFGS run.** If the steps satisfy the Wolfe conditions with
`c₂ < 1`, then the step `s = x (k + 1) - x k` and the gradient change
`y = ∇ f (x (k + 1)) - ∇ f (x k)` satisfy `0 < sᵀ y` if and only if the gradient at `x k` is not
zero. -/
theorem dotProduct_pos_iff (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1) {k : ℕ} :
    0 < (x (k + 1) - x k).ofLp ⬝ᵥ (∇ f (x (k + 1)) - ∇ f (x k)).ofLp ↔ ∇ f (x k) ≠ 0 := by
  refine ⟨fun h hg ↦ ?_, hrun.dotProduct_pos_of_posDef hc₂ (hrun.posDef hc₂ k)⟩
  simp [hrun.succ_eq_self hg] at h

/-- Along a run, if `B k` is positive definite, then the squared cosine of the angle
between the step `s = x (k + 1) - x k` and `B k s` equals the squared cosine of the angle between
the gradient and the quasi-Newton direction. (The cosines themselves have opposite signs.) -/
private theorem sq_dotProduct_div_eq (hrun : IsBFGSRun f c₁ c₂ x B α) {k : ℕ}
    (hB : (B k).PosDef) :
    ((x (k + 1) - x k).ofLp ⬝ᵥ (B k *ᵥ (x (k + 1) - x k).ofLp)) ^ 2 /
        ((x (k + 1) - x k).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp *
          ((B k *ᵥ (x (k + 1) - x k).ofLp) ⬝ᵥ (B k *ᵥ (x (k + 1) - x k).ofLp))) =
      ⟪∇ f (x k), bfgsDirection (B k) (∇ f (x k))⟫_ℝ ^ 2 /
        (‖∇ f (x k)‖ ^ 2 * ‖bfgsDirection (B k) (∇ f (x k))‖ ^ 2) := by
  have hα := (isWolfeStep_iff.mp (hrun.wolfe k)).1.ne'
  have hs : (x (k + 1) - x k).ofLp = α k • (bfgsDirection (B k) (∇ f (x k))).ofLp := by
    rw [hrun.step k, add_sub_cancel_left, WithLp.ofLp_smul]
  rw [hs, mulVec_smul, mulVec_bfgsDirection hB.isUnit, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_dotProduct,
    dotProduct_smul, dotProduct_neg, neg_dotProduct, smul_eq_mul, dotProduct_comm
      (∇ f (x k)).ofLp]
  field_simp

/-- One step of the estimate behind global convergence: if the curvature ratios at step `k`
satisfy `m ≤ ⟪s, y⟫ / ‖s‖²` and `‖y‖² / ⟪s, y⟫ ≤ M`, then `trace B - log (det B)` grows by at most
`M - log m - 1 + log cos² θ k`, where `θ k` is the angle between the gradient and the
direction. -/
private theorem trace_sub_log_det_succ_le (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1)
    {k : ℕ} (hg : ∇ f (x k) ≠ 0) {m M : ℝ} (hm : 0 < m)
    (hmk : m * ‖x (k + 1) - x k‖ ^ 2 ≤ ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ)
    (hMk : ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ^ 2 ≤
      M * ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) :
    (B (k + 1)).trace - Real.log (B (k + 1)).det ≤
      (B k).trace - Real.log (B k).det + (M - Real.log m - 1) +
        Real.log (⟪∇ f (x k), bfgsDirection (B k) (∇ f (x k))⟫_ℝ ^ 2 /
          (‖∇ f (x k)‖ ^ 2 * ‖bfgsDirection (B k) (∇ f (x k))‖ ^ 2)) := by
  have hB := hrun.posDef hc₂ k
  set s := (x (k + 1) - x k).ofLp
  set y := (∇ f (x (k + 1)) - ∇ f (x k)).ofLp
  have hsy : 0 < y ⬝ᵥ s := by rw [dotProduct_comm]; exact (hrun.dotProduct_pos_iff hc₂).2 hg
  have hs : s ≠ 0 := fun h ↦ by simp [h] at hsy
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_iff.2 hs
  -- The hypotheses on the curvature ratios, in coordinates.
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at hmk hMk
  have hM : y ⬝ᵥ y / (y ⬝ᵥ s) ≤ M := (div_le_iff₀ hsy).2 hMk
  have hlog : Real.log m ≤ Real.log (y ⬝ᵥ s / (s ⬝ᵥ s)) :=
    Real.log_le_log hm ((le_div_iff₀ hss).2 (by rwa [dotProduct_comm s s] at hmk))
  rw [hrun.update k, ← hrun.sq_dotProduct_div_eq hB]
  linarith [hB.trace_sub_log_det_bfgsUpdate_le hsy]

/-- **The angles of a BFGS run do not degenerate.** Let the steps satisfy the Wolfe conditions
with `c₂ < 1`, let no gradient along the run vanish, and let the curvature ratios of the steps
`s = x (k + 1) - x k` and gradient changes `y = ∇ f (x (k + 1)) - ∇ f (x k)` satisfy
`m ‖s‖² ≤ ⟪s, y⟫` and `‖y‖² ≤ M ⟪s, y⟫` with `m > 0`. Then the squared cosines of the angles
between the gradients and the quasi-Newton directions are at least some `δ > 0` for infinitely
many `k` (Nocedal–Wright, proof of Theorem 6.5). -/
theorem exists_frequently_le_inner_sq_div (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1)
    (hg : ∀ k, ∇ f (x k) ≠ 0) {m M : ℝ} (hm : 0 < m)
    (hmk : ∀ k, m * ‖x (k + 1) - x k‖ ^ 2 ≤ ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ)
    (hMk : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ^ 2 ≤
      M * ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ) :
    ∃ δ > 0, ∃ᶠ k in atTop, δ ≤ ⟪∇ f (x k), bfgsDirection (B k) (∇ f (x k))⟫_ℝ ^ 2 /
      (‖∇ f (x k)‖ ^ 2 * ‖bfgsDirection (B k) (∇ f (x k))‖ ^ 2) := by
  set ψ : ℕ → ℝ := fun k ↦ (B k).trace - Real.log (B k).det
  set c := M - Real.log m - 1
  refine ⟨Real.exp (-c - 1), Real.exp_pos _, ?_⟩
  by_contra hfreq
  simp only [not_frequently, not_le, eventually_atTop] at hfreq
  obtain ⟨N, hN⟩ := hfreq
  -- After `N` the logarithm of the squared cosine is below `-c - 1`, so `ψ` drops by `1`.
  have hdrop (k : ℕ) (hk : N ≤ k) : ψ (k + 1) ≤ ψ k - 1 := by
    have hpos : 0 < ⟪∇ f (x k), bfgsDirection (B k) (∇ f (x k))⟫_ℝ ^ 2 /
        (‖∇ f (x k)‖ ^ 2 * ‖bfgsDirection (B k) (∇ f (x k))‖ ^ 2) := by
      have := ((hrun.posDef hc₂ k).inner_bfgsDirection_neg (hg k)).ne
      have := norm_pos_iff.2 (hg k)
      have := norm_pos_iff.2 (bfgsDirection_ne_zero (hrun.posDef hc₂ k).isUnit (hg k))
      positivity
    have hlog := (Real.log_lt_iff_lt_exp hpos).2 (hN k hk)
    linarith [hrun.trace_sub_log_det_succ_le hc₂ (hg k) hm (hmk k) (hMk k)]
  have hle (j : ℕ) : ψ (N + j) ≤ ψ N - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc]
      push_cast
      linarith [hdrop (N + j) (Nat.le_add_right N j)]
  -- But `ψ` stays above the dimension.
  have hlow (k : ℕ) : 0 ≤ ψ k := by
    have hlog := (hrun.posDef hc₂ k).log_re_det_le_re_trace_sub_card
    simp only [RCLike.re_to_real] at hlog
    linarith [hlog,
      (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have h := hle (⌈ψ N⌉₊ + 1)
  push_cast at h
  linarith [hlow (N + (⌈ψ N⌉₊ + 1)), Nat.le_ceil (ψ N)]

/-- **A BFGS run with bounded curvature ratios approaches stationarity** (Nocedal–Wright, proof of
Theorem 6.5). Let `f` be bounded below on the initial sublevel set and have a gradient that is
Lipschitz there, let the steps satisfy the Wolfe conditions with `0 < c₁` and `c₂ < 1`, and let the
steps `s = x (k + 1) - x k` and gradient changes `y = ∇ f (x (k + 1)) - ∇ f (x k)` satisfy
`m ‖s‖² ≤ ⟪s, y⟫` with `m > 0`. Then `liminf ‖∇ f (x k)‖ = 0`: for every `ε > 0`,
`‖∇ f (x k)‖ < ε` for infinitely many `k`. The upper curvature bound `‖y‖² ≤ (L² / m) ⟪s, y⟫`
follows from the Lipschitz bound. -/
theorem frequently_norm_gradient_lt (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₁ : 0 < c₁)
    (hc₂ : c₂ < 1) (hbdd : BddBelow (f '' {y | f y ≤ f (x 0)})) {L : ℝ≥0}
    (hlip : LipschitzOnWith L (∇ f) {y | f y ≤ f (x 0)}) {m : ℝ} (hm : 0 < m)
    (hmk : ∀ k, m * ‖x (k + 1) - x k‖ ^ 2 ≤ ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ‖∇ f (x k)‖ < ε := by
  by_cases h0 : ∃ k, ∇ f (x k) = 0
  · -- A run that reaches a stationary point stays there.
    obtain ⟨k, hk⟩ := h0
    refine (eventually_atTop.2 ⟨k, fun j hj ↦ ?_⟩).frequently
    simpa [hrun.eq_of_le_of_gradient_eq_zero hk hj, hk] using hε
  simp only [not_exists] at h0
  have hp k := ((hrun.posDef hc₂ k).inner_bfgsDirection_neg (h0 k)).le
  -- Sufficient decrease keeps the run in the initial sublevel set, where `∇ f` is Lipschitz.
  have hmem (k : ℕ) : x k ∈ {y | f y ≤ f (x 0)} :=
    antitone_apply_of_isWolfeStep hc₁.le hp hrun.wolfe hrun.step (Nat.zero_le k)
  -- Hence `‖y‖² ≤ L² ‖s‖² ≤ (L² / m) ⟪s, y⟫`.
  have hMk (k : ℕ) : ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ^ 2 ≤
      (L ^ 2 / m : ℝ) * ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ :=
    calc ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ^ 2 ≤ ((L : ℝ) * ‖x (k + 1) - x k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hlip.norm_sub_le (hmem (k + 1)) (hmem k)) 2
      _ = (L ^ 2 / m : ℝ) * (m * ‖x (k + 1) - x k‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmk k) (by positivity)
  obtain ⟨δ, hδ, hfreq⟩ := hrun.exists_frequently_le_inner_sq_div hc₂ h0 hm hmk hMk
  -- The terms `cos² θ k ‖∇ f (x k)‖²` of the Zoutendijk series tend to zero.
  have hsum := summable_zoutendijk hc₁ hc₂ hbdd hlip hp hrun.wolfe hrun.step
  have hev := hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : 0 < δ * ε ^ 2))
  refine (hfreq.and_eventually hev).mono fun k ⟨hk, hk'⟩ ↦ ?_
  have hp := bfgsDirection_ne_zero (hrun.posDef hc₂ k).isUnit (h0 k)
  have hg2 : 0 < ‖∇ f (x k)‖ ^ 2 := by have := norm_pos_iff.2 (h0 k); positivity
  have hp2 : 0 < ‖bfgsDirection (B k) (∇ f (x k))‖ ^ 2 := by
    have := norm_pos_iff.2 hp; positivity
  -- `δ ‖∇ f (x k)‖² ≤ cos² θ k ‖∇ f (x k)‖² < δ ε²`.
  rw [le_div_iff₀ (mul_pos hg2 hp2)] at hk
  rw [div_lt_iff₀ hp2] at hk'
  have hlt : ‖∇ f (x k)‖ ^ 2 < ε ^ 2 := by nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 hlt

/-- A run whose quasi-Newton direction vanishes at step `N` stays at `x N` with the matrix `B N`
from then on. -/
private theorem apply_eq_of_bfgsDirection_eq_zero (hrun : IsBFGSRun f c₁ c₂ x B α) {N : ℕ}
    (hN : bfgsDirection (B N) (∇ f (x N)) = 0) {k : ℕ} (hk : N ≤ k) :
    x k = x N ∧ B k = B N := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k _ ih =>
    have hx : x (k + 1) = x N := by rw [hrun.step, ih.1, ih.2, hN, smul_zero, add_zero]
    refine ⟨hx, ?_⟩
    rw [hrun.update, hx, ih.1, ih.2, sub_self, WithLp.ofLp_zero, bfgsUpdate_zero]

/-- Along a run, at a step whose direction `p` does not vanish, the Dennis–Moré quotient of the
step equals the quotient `‖∇ f (x k) + H p‖ / ‖p‖`, for every linear map `H`. -/
private theorem norm_toEuclideanCLM_sub_div_eq (hrun : IsBFGSRun f c₁ c₂ x B α) {k : ℕ}
    (hp : bfgsDirection (B k) (∇ f (x k)) ≠ 0) (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) - H (x (k + 1) - x k)‖ /
        ‖x (k + 1) - x k‖ =
      ‖∇ f (x k) + H (bfgsDirection (B k) (∇ f (x k)))‖ / ‖bfgsDirection (B k) (∇ f (x k))‖ := by
  have hα := (isWolfeStep_iff.mp (hrun.wolfe k)).1
  rw [hrun.step k, add_sub_cancel_left, map_smul, map_smul, ← smul_sub, norm_smul, norm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.2 hα.ne'),
    toEuclideanCLM_bfgsDirection (isUnit_of_bfgsDirection_ne_zero hp)]
  congr 1
  rw [← norm_neg]
  congr 1
  abel

/-- One step of the estimate behind `gradient_eq_zero_of_tendsto`: if `-α g` is within
`(m / 2) ‖s‖` of `H s`, where `m ‖s‖² ≤ ⟪H s, s⟫`, and `-c ⟪g, s⟫ ≤ ⟪s, y⟫`, then `‖g‖` is at most
a multiple of `‖y‖`. -/
private theorem mul_norm_gradient_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E →L[ℝ] E} {g s y : E} {a c m : ℝ} (ha : 0 < a) (hs : s ≠ 0)
    (hm : m * ‖s‖ ^ 2 ≤ ⟪H s, s⟫_ℝ) (hd : ‖-(a • g) - H s‖ ≤ m / 2 * ‖s‖)
    (hcurv : c * -⟪g, s⟫_ℝ ≤ ⟪s, y⟫_ℝ) :
    c * (m / 2) * ‖g‖ ≤ (‖H‖ + m / 2) * ‖y‖ := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hm0 : 0 ≤ m / 2 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) hs0
  rcases le_total c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hm0)
      (norm_nonneg g)).trans (by positivity)
  have hup : a * ‖g‖ ≤ (‖H‖ + m / 2) * ‖s‖ := by
    have h1 := norm_le_norm_add_norm_sub' (-(a • g)) (H s)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ha.le] at h1
    linarith [H.le_opNorm s]
  have hlow : m / 2 * ‖s‖ ^ 2 ≤ a * -⟪g, s⟫_ℝ := by
    have h1 := neg_le_of_abs_le ((abs_real_inner_le_norm (-(a • g) - H s) s).trans
      (mul_le_mul_of_nonneg_right hd hs0.le))
    rw [inner_sub_left, inner_neg_left, real_inner_smul_left] at h1
    linarith
  have hlen : c * (m / 2) * ‖s‖ ≤ a * ‖y‖ := by
    refine le_of_mul_le_mul_right ?_ hs0
    linarith [mul_le_mul_of_nonneg_left hlow hc,
      mul_le_mul_of_nonneg_left (hcurv.trans (real_inner_le_norm _ _)) ha.le]
  refine le_of_mul_le_mul_right ?_ hs0
  linarith [mul_le_mul_of_nonneg_right hlen (norm_nonneg g),
    mul_le_mul_of_nonneg_right hup (norm_nonneg y)]

/-- **Under the Dennis–Moré condition a BFGS run converges to a stationary point.** Let the steps
satisfy the Wolfe conditions with `c₂ < 1`, let the points `x k` converge to a point `x⋆` at which
`∇ f` is continuous, and let `‖(B k - H) sₖ‖ / ‖sₖ‖ → 0` along the steps `sₖ = x (k + 1) - x k`,
for a linear map `H` with `⟪H v, v⟫ > 0` for `v ≠ 0`. Then `∇ f x⋆ = 0`. -/
theorem gradient_eq_zero_of_tendsto {xs : EuclideanSpace ℝ ι}
    {H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₂ : c₂ < 1) (hf : ContinuousAt (∇ f) xs)
    (hlim : Tendsto x atTop (𝓝 xs)) (hpd : ∀ v, v ≠ 0 → 0 < ⟪H v, v⟫_ℝ)
    (hdm : Tendsto (fun k => ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
        H (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    ∇ f xs = 0 := by
  obtain ⟨m, hm, hcoer⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ (innerSL ℝ).comp H) continuousOn_const (fun _ _ v hv ↦ by simpa using hpd v hv)
  replace hcoer : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by simpa using hcoer
  have hg := hf.tendsto.comp hlim
  have hy : Tendsto (fun k ↦ ‖∇ f (x (k + 1)) - ∇ f (x k)‖) atTop (𝓝 0) := by
    simpa using ((hg.comp (tendsto_add_atTop_nat 1)).sub hg).norm
  -- The gradients are bounded by a multiple of their changes, which tend to zero.
  suffices h : ∀ᶠ k in atTop, (1 - c₂) * (m / 2) * ‖∇ f (x k)‖ ≤
      (‖H‖ + m / 2) * ‖∇ f (x (k + 1)) - ∇ f (x k)‖ by
    have hle := le_of_tendsto_of_tendsto (hg.norm.const_mul _) (hy.const_mul _) h
    rw [mul_zero] at hle
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hle
      (mul_pos (sub_pos.2 hc₂) (half_pos hm)))
  filter_upwards [hdm.eventually (gt_mem_nhds (half_pos hm))] with k hk
  by_cases hs : x (k + 1) - x k = 0
  · -- The curvature condition fails at a vanishing step, so the gradient is zero.
    have h0 : ∇ f (x k) = 0 := by
      by_contra h0
      simpa [hs] using (hrun.dotProduct_pos_iff hc₂).2 h0
    rw [h0, norm_zero, mul_zero]
    positivity
  have hB := hrun.posDef hc₂ k
  have hα := (isWolfeStep_iff.mp (hrun.wolfe k)).1
  have hcurv := (hrun.wolfe k).mul_neg_inner_le_inner_smul_sub
  have hstep : α k • bfgsDirection (B k) (∇ f (x k)) = x (k + 1) - x k := by
    rw [hrun.step k, add_sub_cancel_left]
  have hBs : toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) = -(α k • ∇ f (x k)) := by
    rw [← hstep, map_smul, toEuclideanCLM_bfgsDirection hB.isUnit, smul_neg]
  rw [mul_assoc, mul_neg, ← real_inner_smul_right, hstep, add_sub_cancel] at hcurv
  rw [hBs] at hk
  exact mul_norm_gradient_le hα hs (hcoer _)
    ((div_lt_iff₀ (norm_pos_iff.2 hs)).1 hk).le hcurv

/-- **The unit step along a BFGS run under the Dennis–Moré condition** (Nocedal–Wright,
Theorem 6.6, its last part, with `c₁ < 1/2`). Let `f` be `C²`, let the points of a BFGS run
converge to `x⋆` with `∇ f x⋆ = 0` and positive definite Hessian `H` at `x⋆`, and let the matrices
satisfy the Dennis–Moré condition `‖(B k - H) sₖ‖ / ‖sₖ‖ → 0` along the steps
`sₖ = x (k + 1) - x k`. Then the unit step is eventually a Wolfe step for every `c₁ < 1/2` and
`c₂ > 0`, and if `α k = 1` eventually, the convergence is superlinear. -/
theorem eventually_isWolfeStep_one_and_superlinear {xs : EuclideanSpace ℝ ι}
    (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) (hf : ContDiff ℝ 2 f)
    (hlim : Tendsto x atTop (𝓝 xs)) (hg : ∇ f xs = 0)
    (hpd : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) xs v, v⟫_ℝ)
    (hdm : Tendsto (fun k => ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
        fderiv ℝ (∇ f) xs (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (bfgsDirection (B k) (∇ f (x k))) 1) ∧
      ((∀ᶠ k in atTop, α k = 1) →
        Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) := by
  set H := fderiv ℝ (∇ f) xs
  by_cases hp : ∀ k, bfgsDirection (B k) (∇ f (x k)) ≠ 0
  · -- The Dennis–Moré quotient is the quotient of the unit step theorem with the Hessian at `x⋆`.
    exact eventually_isWolfeStep_one_and_superlinear_of_limit_hessian hc₁ hc₂ hf hp hrun.step
      hlim hg hpd (hdm.congr fun k ↦ hrun.norm_toEuclideanCLM_sub_div_eq (hp k) H)
  · -- A vanishing direction stops the run, necessarily at `x⋆`, and both claims are immediate.
    push Not at hp
    obtain ⟨N, hN⟩ := hp
    have hxs : x N = xs := tendsto_nhds_unique
      (tendsto_atTop_of_eventually_const fun k hk ↦
        (hrun.apply_eq_of_bfgsDirection_eq_zero hN hk).1) hlim
    have hev : ∀ᶠ k in atTop, x k = xs ∧ bfgsDirection (B k) (∇ f (x k)) = 0 :=
      eventually_atTop.2 ⟨N, fun k hk ↦ by
        rw [(hrun.apply_eq_of_bfgsDirection_eq_zero hN hk).1,
          (hrun.apply_eq_of_bfgsDirection_eq_zero hN hk).2]
        exact ⟨hxs, hN⟩⟩
    refine ⟨hev.mono fun k hk ↦ by simp [hk.2, isWolfeStep_iff], fun _ ↦ ?_⟩
    refine tendsto_const_nhds.congr' (((tendsto_add_atTop_nat 1).eventually hev).mono ?_)
    intro k hk
    simp [hk.1]

end IsBFGSRun

end TauCeti
