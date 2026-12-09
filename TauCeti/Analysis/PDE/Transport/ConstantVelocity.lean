/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Dynamics.Flow.ConstantVelocity

/-!
# Homogeneous transport with constant velocity

`constantVelocityTransportSolution` pulls back the initial data along the backward
`constantVelocityFlow`. Its Fréchet derivative gives the homogeneous transport equation
in the direction `(1, b)`, and `existsUnique_constantVelocityTransportSolution` gives existence
and uniqueness for `C¹` data. This is the homogeneous case of Evans, *Partial Differential
Equations*, §2.1.
-/

public section

open ContinuousLinearMap

namespace TauCeti

variable {E F : Type*}

section

variable [TopologicalSpace E] [AddCommGroup E] [ContinuousAdd E] [Module ℝ E] [ContinuousSMul ℝ E]

/-- Carry the initial data `u₀` forward with velocity `b`: at `(t, x)`, evaluate `u₀`
at the backward characteristic foot `x - t • b` given by the time-`-t` flow. -/
def constantVelocityTransportSolution (b : E) (u₀ : E → F) (p : ℝ × E) : F :=
  u₀ (constantVelocityFlow b (-p.1) p.2)

/-- The value at `(t, x)` is the initial value at `x - t • b`. -/
@[simp] theorem constantVelocityTransportSolution_apply (b : E) (u₀ : E → F) (p : ℝ × E) :
    constantVelocityTransportSolution b u₀ p = u₀ (p.2 - p.1 • b) := by
  rw [constantVelocityTransportSolution, constantVelocityFlow_apply, neg_smul, ← sub_eq_add_neg]

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Constant-velocity transport preserves `Cⁿ` regularity. -/
theorem contDiff_constantVelocityTransportSolution {n : WithTop ℕ∞} {u₀ : E → F}
    (h : ContDiff ℝ n u₀) (b : E) : ContDiff ℝ n (constantVelocityTransportSolution b u₀) := by
  have hback : ContDiff ℝ n (fun p : ℝ × E ↦ p.2 - p.1 • b) := by fun_prop
  simpa only [Function.comp_def, ← constantVelocityTransportSolution_apply] using h.comp hback

section

variable [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- The derivative of the transported field sends an increment `(s, y)` to the derivative
of the initial data at the backward characteristic foot applied to `y - s • b`. -/
theorem hasFDerivAt_constantVelocityTransportSolution {b : E} {u₀ : E → F} {p : ℝ × E}
    {L : E →L[ℝ] F} (h : HasFDerivAt u₀ L (p.2 - p.1 • b)) :
    HasFDerivAt (constantVelocityTransportSolution b u₀)
      (L.comp (snd ℝ ℝ E - (fst ℝ ℝ E).smulRight b)) p := by
  have hback : HasFDerivAt (fun q : ℝ × E ↦ q.2 - q.1 • b)
      (snd ℝ ℝ E - (fst ℝ ℝ E).smulRight b) p :=
    hasFDerivAt_snd.sub (HasFDerivAt.smul_const hasFDerivAt_fst b)
  simpa only [Function.comp_def, ← constantVelocityTransportSolution_apply] using h.comp p hback

/-- The transported field is differentiable at `p` exactly when the initial data are
differentiable at the backward characteristic foot of `p`. -/
@[simp] theorem differentiableAt_constantVelocityTransportSolution_iff {b : E} {u₀ : E → F}
    {p : ℝ × E} :
    DifferentiableAt ℝ (constantVelocityTransportSolution b u₀) p ↔
      DifferentiableAt ℝ u₀ (p.2 - p.1 • b) := by
  refine ⟨?_, fun h ↦
    (hasFDerivAt_constantVelocityTransportSolution h.hasFDerivAt).differentiableAt⟩
  intro h
  let j : E → ℝ × E := fun x ↦ (p.1, x + p.1 • b)
  have hj : Differentiable ℝ j := by dsimp [j]; fun_prop
  have hpoint : j (p.2 - p.1 • b) = p := by simp [j]
  have hcomp : constantVelocityTransportSolution b u₀ ∘ j = u₀ := by
    funext x
    simp [j]
  rw [← hcomp]
  exact (hpoint ▸ h).comp _ hj.differentiableAt

variable [T2Space F] in
/-- `fderiv` vanishes in the characteristic direction `(1, b)`. At differentiability points
of a real-valued field this is `∂ₜu + Dₓu[b] = 0`, or `∂ₜu + ⟪b, ∇ₓu⟫ = 0` in a
finite-dimensional real inner product space. At other points `fderiv` is zero by convention. -/
theorem fderiv_constantVelocityTransportSolution_eq_zero (b : E) (u₀ : E → F)
    (p : ℝ × E) : fderiv ℝ (constantVelocityTransportSolution b u₀) p (1, b) = 0 := by
  by_cases hd : DifferentiableAt ℝ u₀ (p.2 - p.1 • b)
  · rw [(hasFDerivAt_constantVelocityTransportSolution hd.hasFDerivAt).fderiv]
    simp
  · rw [fderiv_zero_of_not_differentiableAt
      (fun h ↦ hd (differentiableAt_constantVelocityTransportSolution_iff.mp h)), zero_apply]

end

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A differentiable field with vanishing derivative along `(1, b)` is determined by its
initial data `u₀`; continuity of the derivative is not needed. -/
theorem eq_constantVelocityTransportSolution_of_fderiv_eq_zero {u : ℝ × E → F} {u₀ : E → F}
    (hu : Differentiable ℝ u) {b : E} (h₀ : ∀ x, u (0, x) = u₀ x)
    (hPDE : ∀ p, fderiv ℝ u p (1, b) = 0) : u = constantVelocityTransportSolution b u₀ := by
  let A : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (fst ℝ ℝ E).prod (snd ℝ ℝ E + (fst ℝ ℝ E).smulRight b)
  have hA (q : ℝ × E) : A q = (q.1, q.2 + q.1 • b) := by simp [A]
  have hdir (q : ℝ × E) : fderiv ℝ (u ∘ A) q (1, 0) = 0 := by
    rw [fderiv_comp q hu.differentiableAt A.differentiableAt, A.fderiv, comp_apply, hA (1, 0)]
    simpa only [zero_add, one_smul] using hPDE (A q)
  funext p
  have heq := apply_eq_apply_zero_of_fderiv_fst_eq_zero (hu.comp A.differentiable) hdir
    p.1 (p.2 - p.1 • b)
  simpa only [Function.comp_apply, hA, sub_add_cancel, Prod.mk.eta, zero_smul, add_zero,
    h₀, constantVelocityTransportSolution_apply] using heq

/-- For `C¹` initial data `u₀`, `constantVelocityTransportSolution b u₀` is the unique
`C¹` solution on `ℝ × E` of the homogeneous transport equation with velocity `b`. -/
theorem existsUnique_constantVelocityTransportSolution {u₀ : E → F} (h : ContDiff ℝ 1 u₀) (b : E) :
    ∃! u : ℝ × E → F, ContDiff ℝ 1 u ∧ (∀ x, u (0, x) = u₀ x) ∧
      ∀ p, fderiv ℝ u p (1, b) = 0 := by
  refine ⟨constantVelocityTransportSolution b u₀, ⟨contDiff_constantVelocityTransportSolution h b,
    fun x ↦ by simp,
    fderiv_constantVelocityTransportSolution_eq_zero b u₀⟩, ?_⟩
  rintro u ⟨hu, h₀, hPDE⟩
  exact eq_constantVelocityTransportSolution_of_fderiv_eq_zero (hu.differentiable (by simp)) h₀ hPDE

end TauCeti
