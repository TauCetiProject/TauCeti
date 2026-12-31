/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Smooth approximation of gradients and Hessian operators

Uniform approximation of the first two iterated derivatives gives simultaneous uniform
approximation of their Riesz representatives. This form is useful for expressions involving
both derivatives, such as the flux comparing the Hessian and Laplacian energies.
-/

public section

open Filter TauCeti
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
  have hchain (k : ℕ) (hk : k + 1 ≤ 2) :
      TendstoUniformlyOn (fun n ↦ iteratedGradientChain (g n) k)
        (iteratedGradientChain f k) atTop K := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_eq_norm_sub,
      norm_iteratedGradientChain_sub_iteratedGradientChain_eq_norm_iteratedFDeriv_sub]
      using hlim (k + 1) (by exact_mod_cast hk)
  simpa only [iteratedGradientChain_succ, iteratedGradientChain_zero, fderiv_gradient]
    using (hchain 0 (by decide)).prodMk_same (hchain (0 + 1) (by decide))
