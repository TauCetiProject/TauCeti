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

Near a minimizer `x⋆` with positive definite Hessian `H`, the matrices `B k` only need to
approximate `H` along the steps for the method to become fast: if
`‖(B k - H) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖ → 0` (the Dennis–Moré condition), then the
quasi-Newton directions satisfy the hypothesis of the unit step theorem
`TauCeti.eventually_isWolfeStep_one_and_superlinear`, because `B k p = -∇ f (x k)` for the direction
`p`. So the unit step is eventually a Wolfe step, and taking it gives superlinear convergence.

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
* `TauCeti.IsBFGSRun.eventually_isWolfeStep_one_and_superlinear`: under the Dennis–Moré condition
  at a nondegenerate minimizer, the unit step is eventually a Wolfe step, and if it is eventually
  taken the convergence is superlinear.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.1:
  Algorithm 6.1 and (6.8); Theorem 3.6, p. 46, and Theorem 6.6, p. 158.
* J. E. Dennis and J. J. Moré, *A characterization of superlinear convergence and its application
  to quasi-Newton methods*, Math. Comp. 28 (1974), 549–560.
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

/-- The quasi-Newton equation `B p = -g` for invertible `B` and `p = bfgsDirection B g`, with `B`
acting on `EuclideanSpace ℝ ι` by `Matrix.toEuclideanCLM`. -/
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
    toEuclideanCLM_bfgsDirection (isUnit_of_bfgsDirection_ne_zero hp), ← norm_neg, neg_sub,
    sub_neg_eq_add, add_comm]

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
  · -- The directions satisfy the hypothesis of the unit step theorem: the Hessians at `x k`
    -- converge to `H`, and the quotient with `H` is the Dennis–Moré quotient.
    have hHc : Tendsto (fun k ↦ ‖fderiv ℝ (∇ f) (x k) - H‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1
        (((hf.continuous_fderiv_gradient le_rfl).tendsto xs).comp hlim)
    refine TauCeti.eventually_isWolfeStep_one_and_superlinear hc₁ hc₂ hf hp hrun.step hlim hg
      hpd (squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
        (by simpa only [add_zero] using hdm.add hHc))
    have hpk := norm_pos_iff.2 (hp k)
    rw [hrun.norm_toEuclideanCLM_sub_div_eq (hp k), div_le_iff₀ hpk, add_mul,
      div_mul_cancel₀ _ hpk.ne']
    set p := bfgsDirection (B k) (∇ f (x k))
    calc ‖∇ f (x k) + fderiv ℝ (∇ f) (x k) p‖
        = ‖(∇ f (x k) + H p) + (fderiv ℝ (∇ f) (x k) - H) p‖ := by
          rw [sub_apply, add_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _)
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
