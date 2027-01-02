/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The boundary flux for the Hessian energy

The difference between the squared Laplacian and the squared Hilbert–Schmidt norm of the
Hessian is the divergence of `TauCeti.hessianFlux`. Thus the discrepancy between the two
energies on a domain is determined by the normal component of this field on the boundary.

See P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Chapter 3.
-/

public section

open ContinuousLinearMap Laplacian TauCeti
open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {x : E}

namespace TauCeti

/-- The vector field `Δu ∇u - D²u ∇u` whose normal component compares the Laplacian and
Hessian energies. -/
noncomputable def hessianFlux (u : E → ℝ) (x : E) : E :=
  Δ u x • ∇ u x - hessianOperator u x (∇ u x)

/-- The value of the Hessian flux in terms of the Laplacian, gradient and Hessian. -/
theorem hessianFlux_apply (u : E → ℝ) (x : E) :
    hessianFlux u x = Δ u x • ∇ u x - hessianOperator u x (∇ u x) := (rfl)

end TauCeti

namespace ContDiffAt

/-- The Hessian flux of a function of class `C^{m+2}` at a point is `Cᵐ` there. -/
theorem contDiffAt_hessianFlux {m n : WithTop ℕ∞} (hu : ContDiffAt ℝ n u x)
    (hmn : m + 2 ≤ n) : ContDiffAt ℝ m (hessianFlux u) x := by
  have hH := hu.contDiffAt_hessianOperator hmn
  have hg := hu.gradient_right (m := m) ((add_le_add_right one_le_two m).trans hmn)
  have hl : ContDiffAt ℝ m (Δ u) x := by
    simp only [funext (laplacian_eq_trace_fderiv_gradient u), fderiv_gradient,
      ← traceCLM_apply]
    exact (traceCLM ℝ E).contDiff.contDiffAt.comp x hH
  exact (hl.smul hg).sub (hH.clm_apply hg)

/-- **Divergence of the Hessian flux.** For a function of class `C³` at `x`, the divergence
of `Δu ∇u - D²u ∇u` is `(Δu)² - ‖D²u‖²_HS` at `x`. -/
theorem trace_fderiv_hessianFlux (hu : ContDiffAt ℝ 3 u x) :
    LinearMap.trace ℝ E (fderiv ℝ (hessianFlux u) x : E →ₗ[ℝ] E) =
      Δ u x ^ 2 - (hessianOperator u x).hilbertSchmidtNorm ^ 2 := by
  have hg := hu.gradient_right (m := 2) (by norm_num)
  have hd := hg.differentiableAt two_ne_zero
  have hD := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl := (traceCLM ℝ E).hasFDerivAt.comp x hD.hasFDerivAt
  simp only [Function.comp_def, traceCLM_apply, ← laplacian_eq_trace_fderiv_gradient] at hl
  -- The two derivatives of the Hessian have matching traces by symmetry of D²(∇u).
  have hflip : (fderiv ℝ (fderiv ℝ (∇ u)) x).flip (∇ u x) =
      fderiv ℝ (fderiv ℝ (∇ u)) x (∇ u x) :=
    ContinuousLinearMap.ext fun v ↦ hg.isSymmSndFDerivAt (by norm_num) v _
  have hsq : LinearMap.trace ℝ E ((fderiv ℝ (∇ u) x ∘L fderiv ℝ (∇ u) x).toLinearMap) =
      (hessianOperator u x).hilbertSchmidtNorm ^ 2 := by
    have h₂ := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    rw [← hilbertSchmidtInner_adjoint_right, fderiv_gradient,
      h₂.isSelfAdjoint_hessianOperator.adjoint_eq,
      hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
  have htrace : LinearMap.trace ℝ E
      (fderiv ℝ (fun y ↦ fderiv ℝ (∇ u) y (∇ u y)) x : E →ₗ[ℝ] E) =
      (hessianOperator u x).hilbertSchmidtNorm ^ 2 + fderiv ℝ (Δ u) x (∇ u x) := by
    rw [fderiv_clm_apply hD hd, hflip, hl.fderiv]
    simp only [toLinearMap_add, map_add, hsq, comp_apply, traceCLM_apply]
  -- Both divergences contain D(Δu) applied to ∇u.
  unfold hessianFlux
  conv_lhs => rw [← funext (fderiv_gradient u)]
  rw [fderiv_fun_sub (hl.differentiableAt.fun_smul hd) (hD.clm_apply hd)]
  simp only [toLinearMap_sub, map_sub, trace_fderiv_smul hl.differentiableAt hd, htrace,
    ← laplacian_eq_trace_fderiv_gradient, add_sub_add_right_eq_sub, sq (Δ u x)]

end ContDiffAt
