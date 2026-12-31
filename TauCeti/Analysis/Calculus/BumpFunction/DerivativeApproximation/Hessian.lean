/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Smooth approximation of gradients and Hessian operators

Uniform approximation of the first two iterated derivatives gives simultaneous uniform
approximation of their Riesz representatives. This form is useful for expressions involving
both derivatives, such as the flux comparing the Hessian and Laplacian energies.
-/

public section

open Filter TauCeti InnerProductSpace
open scoped ContDiff Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Set F}

/-- For a function of class `C²` near a compact set there are smooth functions whose gradients
and Hessian operators converge uniformly on that set to those of the given function. -/
theorem IsCompact.exists_contDiff_tendstoUniformlyOn_gradient_hessianOperator
    (hK : IsCompact K) {f : F → ℝ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ g : ℕ → F → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      TendstoUniformlyOn (fun n x ↦ (∇ (g n) x, hessianOperator (g n) x))
        (fun x ↦ (∇ f x, hessianOperator f x)) atTop K := by
  obtain ⟨U, hU, hKU, hfU⟩ := exists_isOpen_superset_contDiffOn (by simp) hf
  obtain ⟨g, L, -, -, hg, hlim⟩ :=
    hfU.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv (N := 2) hU hK hKU
  refine ⟨g, fun n ↦ (hg n).1, ?_⟩
  have h₁ := (toDual ℝ F).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn
    ((continuousMultilinearCurryFin1 ℝ F ℝ).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hlim 1 (by norm_num)))
  have h₂ := (continuousMultilinearCurryFin2 ℝ F ℝ).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn (hlim 2 (by norm_num))
  simp only [Function.comp_def, continuousMultilinearCurryFin1_iteratedFDeriv_one] at h₁
  simp only [Function.comp_def, continuousMultilinearCurryFin2_iteratedFDeriv_two] at h₂
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K := fun x hx ↦
    (((hf x hx).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  simp only [hessianOperator_eq_continuousLinearMapOfBilin]
  exact h₁.prodMk_same ((hK.image_of_continuousOn hc).comp_tendstoUniformlyOn
    (fun _ _ ↦ continuous_continuousLinearMapOfBilin.continuousAt) h₂)
