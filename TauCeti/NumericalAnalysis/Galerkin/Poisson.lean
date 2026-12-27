/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem

/-!
# Pythagoras for the Galerkin approximation of the Poisson problem

In the gradient seminorm the Galerkin solution is a best approximation. Taking a coarser
Galerkin solution as competitor identifies the drop in squared error under refinement with
the squared distance between the solutions. This identity is used to justify bulk marking
in adaptive methods.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

open PDE

/-- **Galerkin Pythagoras for the Dirichlet Laplacian.** The squared error of any trial
function is the sum of the squared Galerkin error and the squared distance to the Galerkin
solution, all measured in the gradient seminorm. -/
theorem IsGalerkinSolution.norm_gradient_sub_sq_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} {f : Lp ℝ 2 (μ.restrict Ω)}
    {V : Submodule ℝ (W1p0 μ Ω 2)} {u uh v : W1p0 μ Ω 2}
    (huh : IsGalerkinSolution (fun _ ↦ 1) 0 0 f V uh)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (hv : v ∈ V) :
    ‖W1p.gradient ((u : W1p μ Ω 2) - (v : W1p μ Ω 2))‖ ^ 2 =
      ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2 +
      ‖W1p.gradient ((uh : W1p μ Ω 2) - (v : W1p μ Ω 2))‖ ^ 2 := by
  have horth := huh.energyFormH1_sub_eq_zero (b := 0) (c := 0)
    (memLp_top_const (energyIntegrand (1 : Matrix ι ι ℝ) 0 0)) hu (V.sub_mem huh.mem hv)
  rw [energyFormH1_one_zero_zero_eq_inner, Submodule.coe_sub] at horth
  simpa only [← sq, ← map_add, sub_add_sub_cancel] using
    norm_add_sq_eq_norm_sq_add_norm_sq_real horth

end TauCeti
