/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Optimization.LineSearch
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.PosDef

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

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.1:
  Algorithm 6.1 and (6.8).
-/

public section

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

end IsBFGSRun

end TauCeti
