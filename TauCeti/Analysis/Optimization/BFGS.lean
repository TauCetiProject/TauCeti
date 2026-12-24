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
import TauCeti.Analysis.Calculus.Gradient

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

Let `f` be `C²` and let `x⋆` be a point with `∇ f x⋆ = 0` and positive definite Hessian. Near
`x⋆` the behaviour of a run is governed by the Dennis–Moré condition
`‖(B k - ∇²f(x⋆)) s k‖ / ‖s k‖ → 0` on its steps. Along a run converging to `x⋆`, with Wolfe
constants `c₁ < 1/2` and `0 < c₂ < 1`, it makes the quasi-Newton directions asymptotically Newton
directions, so the unit step is eventually a Wolfe step and taking it gives superlinear
convergence, by the unit-step theorem `TauCeti.eventually_isWolfeStep_one_and_superlinear`.
Nocedal and Wright derive the Dennis–Moré condition for BFGS from the growth of
`trace B - log (det B)` along the run, after the change of variables by `∇²f(x⋆)^(-1/2)`
(`Matrix.bfgsUpdate_transpose_mul_mul`). When the Hessian is Lipschitz at `x⋆`, the step and the
gradient change are nearly equal in those variables (`TauCeti.norm_sub_sub_fderiv_sub_le_mul`), and
the term they contribute to that growth is then small
(`TauCeti.norm_sq_div_inner_sub_log_sub_one_le`).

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
* `TauCeti.IsBFGSRun.eventually_isWolfeStep_one_and_superlinear`: for `f` of class `C²` and Wolfe
  constants `c₁ < 1/2` and `0 < c₂ < 1`, along a run converging to a point `x⋆` with
  `∇ f x⋆ = 0` and positive definite Hessian, the Dennis–Moré condition makes the unit step
  eventually a Wolfe step, and unit steps then converge superlinearly.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.1:
  Algorithm 6.1 and (6.8); §6.4, the proof of Theorem 6.6, pp. 158–160, which concludes with
  Theorem 3.6.
-/

public section

open Filter Topology
open scoped Gradient InnerProductSpace Matrix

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

/-- The quasi-Newton equation `B p = -g` for the linear map `Matrix.toEuclideanCLM B` of an
invertible matrix `B` and the direction `p = bfgsDirection B g`. -/
@[simp]
theorem toEuclideanCLM_bfgsDirection {B : Matrix ι ι ℝ} (hB : IsUnit B) (g : EuclideanSpace ℝ ι) :
    toEuclideanCLM (𝕜 := ℝ) B (bfgsDirection B g) = -g := by
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanCLM, mulVec_bfgsDirection hB, WithLp.ofLp_neg]

/-- The quasi-Newton direction of a positive definite matrix and a nonzero gradient is a descent
direction. -/
theorem PosDef.inner_bfgsDirection_neg {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) : ⟪g, bfgsDirection B g⟫_ℝ < 0 := by
  have h := hB.inv.dotProduct_mulVec_pos (x := g.ofLp) (by simpa using hg)
  rw [star_trivial, dotProduct_comm] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct] using h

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

/-- If the gradient vanishes at `x k₀`, the run stays at `x k₀` from then on. -/
theorem eq_of_le_of_gradient_eq_zero (hrun : IsBFGSRun f c₁ c₂ x B α) {k₀ : ℕ}
    (hg : ∇ f (x k₀) = 0) {k : ℕ} (hk : k₀ ≤ k) : x k = x k₀ := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [hrun.succ_eq_self (ih ▸ hg), ih]

/-- Along a run whose quasi-Newton directions never vanish, the Dennis–Moré condition on the steps
`s k = x (k + 1) - x k` gives the condition of `TauCeti.eventually_isWolfeStep_one_and_superlinear`
on the directions `p k`: the step is a positive multiple of `p k`, `B k p k = -∇ f (x k)`, and
the Hessians at `x k` tend to the Hessian at `x⋆`. -/
private theorem tendsto_norm_gradient_add_div_of_tendsto (hrun : IsBFGSRun f c₁ c₂ x B α)
    (hc₂ : c₂ < 1) (hf : ContDiff ℝ 2 f) {xs : EuclideanSpace ℝ ι} (hlim : Tendsto x atTop (𝓝 xs))
    (hp : ∀ k, bfgsDirection (B k) (∇ f (x k)) ≠ 0)
    (hDM : Tendsto (fun k => ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
        fderiv ℝ (∇ f) xs (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    Tendsto (fun k => ‖∇ f (x k) + fderiv ℝ (∇ f) (x k) (bfgsDirection (B k) (∇ f (x k)))‖ /
      ‖bfgsDirection (B k) (∇ f (x k))‖) atTop (𝓝 0) := by
  set H := fderiv ℝ (∇ f) xs
  set p := fun k => bfgsDirection (B k) (∇ f (x k))
  -- The Dennis–Moré ratio is homogeneous, so it may be computed along `p k`.
  have hratio (k : ℕ) : ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) - H (x (k + 1) - x k)‖ /
      ‖x (k + 1) - x k‖ = ‖toEuclideanCLM (𝕜 := ℝ) (B k) (p k) - H (p k)‖ / ‖p k‖ := by
    have hα := (isWolfeStep_iff.mp (hrun.wolfe k)).1
    simp only [hrun.step k, add_sub_cancel_left, map_smul, ← smul_sub, norm_smul]
    -- The positive step length `α k` cancels.
    rw [Real.norm_of_nonneg hα.le, mul_div_mul_left _ _ hα.ne']
  rw [funext hratio] at hDM
  have hHess : Tendsto (fun k => ‖fderiv ℝ (∇ f) (x k) - H‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1
      (((hf.continuous_fderiv_gradient le_rfl).tendsto xs).comp hlim)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) (by simpa using hDM.add hHess)
  -- With `B k p k = -∇ f (x k)`, the residual splits into the two terms above.
  have hBp := toEuclideanCLM_bfgsDirection (hrun.posDef hc₂ k).isUnit (∇ f (x k))
  have hsplit : ∇ f (x k) + fderiv ℝ (∇ f) (x k) (p k) =
      -(toEuclideanCLM (𝕜 := ℝ) (B k) (p k) - H (p k)) + (fderiv ℝ (∇ f) (x k) - H) (p k) := by
    rw [hBp, sub_apply]
    abel
  have hpk : 0 < ‖p k‖ := norm_pos_iff.2 (hp k)
  rw [hsplit, div_le_iff₀ hpk, add_mul, div_mul_cancel₀ _ hpk.ne']
  exact (norm_add_le _ _).trans (add_le_add (norm_neg _).le
    ((fderiv ℝ (∇ f) (x k) - H).le_opNorm (p k)))

/-- **The Dennis–Moré condition gives the unit step along a BFGS run.** Let `f` be `C²`, let a
BFGS run with Wolfe constants `c₁ < 1/2` and `0 < c₂ < 1` converge to a point `x⋆` where
`∇ f x⋆ = 0` and the Hessian is positive definite, and let the steps `s k = x (k + 1) - x k`
satisfy the Dennis–Moré condition `‖(B k - ∇²f(x⋆)) s k‖ / ‖s k‖ → 0`. Then the unit step is
eventually a Wolfe step along the quasi-Newton direction, and if the step lengths are eventually
`1` the convergence is superlinear. This is how Nocedal and Wright conclude Theorem 6.6 from
Theorem 3.6. -/
theorem eventually_isWolfeStep_one_and_superlinear (hrun : IsBFGSRun f c₁ c₂ x B α)
    (hc₁ : c₁ < 1 / 2) (hc₂ : 0 < c₂) (hc₂' : c₂ < 1) (hf : ContDiff ℝ 2 f)
    {xs : EuclideanSpace ℝ ι} (hlim : Tendsto x atTop (𝓝 xs)) (hg : ∇ f xs = 0)
    (hpd : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ f) xs v, v⟫_ℝ)
    (hDM : Tendsto (fun k => ‖toEuclideanCLM (𝕜 := ℝ) (B k) (x (k + 1) - x k) -
        fderiv ℝ (∇ f) xs (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, IsWolfeStep f c₁ c₂ (x k) (bfgsDirection (B k) (∇ f (x k))) 1) ∧
      ((∀ᶠ k in atTop, α k = 1) →
        Tendsto (fun k => ‖x (k + 1) - xs‖ / ‖x k - xs‖) atTop (𝓝 0)) := by
  by_cases hzero : ∃ k₀, ∇ f (x k₀) = 0
  · -- The run reaches a stationary point, stays there, and so has reached `x⋆`.
    obtain ⟨k₀, hk₀⟩ := hzero
    have hconst : ∀ᶠ k in atTop, x k = x k₀ := (eventually_ge_atTop k₀).mono fun k hk =>
      hrun.eq_of_le_of_gradient_eq_zero hk₀ hk
    have hxs : x k₀ = xs := tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono
      fun k hk => hk.symm)) hlim
    refine ⟨hconst.mono fun k hk => ?_, fun _ => tendsto_const_nhds.congr' ?_⟩
    · rw [hk, hk₀, bfgsDirection_zero]
      exact isWolfeStep_iff.2 ⟨one_pos, by simp, by simp⟩
    · filter_upwards [eventually_ge_atTop k₀] with k hk
      rw [hrun.eq_of_le_of_gradient_eq_zero hk₀ (hk.trans k.le_succ), hxs, sub_self, norm_zero,
        zero_div]
  push Not at hzero
  have hp (k : ℕ) : bfgsDirection (B k) (∇ f (x k)) ≠ 0 := fun h0 => hzero k (by
    simpa [h0] using (toEuclideanCLM_bfgsDirection (hrun.posDef hc₂' k).isUnit (∇ f (x k))).symm)
  exact TauCeti.eventually_isWolfeStep_one_and_superlinear hc₁ hc₂ hf hp hrun.step hlim hg hpd
    (hrun.tendsto_norm_gradient_add_div_of_tendsto hc₂' hf hlim hp hDM)

end IsBFGSRun

end TauCeti
