/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem

/-!
# Galerkin Pythagoras and optimal marking for the Poisson problem

In the gradient seminorm the Galerkin solution is a best approximation. Taking a coarser
Galerkin solution as competitor identifies the drop in squared error under refinement with
the squared distance between the solutions. Under efficiency and discrete reliability,
a trial function that more than halves the squared error forces the indicators controlling
the change of solution to satisfy the Dörfler marking criterion.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate
  for an adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550,
  §6 (optimal marking for vanishing data oscillation).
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

/-- **Optimal marking.** Let `uh` be a coarse approximation and `uf` the Galerkin solution
in a space containing it. Assume efficiency with constant `B` and discrete reliability on
`S` with constant `D`, both for squared quantities. If a trial function more than halves
the squared error, `S` is nonempty and satisfies the Dörfler criterion for every `θ` with
`θ² B D ≤ 1/2`. Here `η` denotes squared indicators. -/
theorem IsGalerkinSolution.nonempty_and_mul_sum_le_sum_of_norm_gradient_sub_sq_lt
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} {f : Lp ℝ 2 (μ.restrict Ω)}
    {V : Submodule ℝ (W1p0 μ Ω 2)} {u uh uf v : W1p0 μ Ω 2}
    (huf : IsGalerkinSolution (fun _ ↦ 1) 0 0 f V uf)
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u) (huh : uh ∈ V) (hv : v ∈ V)
    {η : α → ℝ} {S : Finset α} {B D θ : ℝ} (hD : 0 ≤ D) (hθ : θ ^ 2 * B * D ≤ 1 / 2)
    (heff : ∑ i, η i ≤ B * ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2)
    (hrel : ‖W1p.gradient ((uf : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2 ≤ D * ∑ i ∈ S, η i)
    (hlt : ‖W1p.gradient ((u : W1p μ Ω 2) - (v : W1p μ Ω 2))‖ ^ 2 <
      ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2 / 2) :
    S.Nonempty ∧ θ ^ 2 * ∑ i, η i ≤ ∑ i ∈ S, η i := by
  set e := ‖W1p.gradient ((u : W1p μ Ω 2) - (uh : W1p μ Ω 2))‖ ^ 2
  have hjump : e / 2 < D * ∑ i ∈ S, η i := by
    rw [huf.norm_gradient_sub_sq_eq_add hu hv] at hlt
    linarith only [hlt, huf.norm_gradient_sub_sq_eq_add hu huh, hrel,
      sq_nonneg ‖W1p.gradient ((uf : W1p μ Ω 2) - (v : W1p μ Ω 2))‖]
  obtain ⟨hD0, hS⟩ := ne_zero_and_ne_zero_of_mul ((show 0 ≤ e / 2 by positivity).trans_lt hjump).ne'
  refine ⟨Finset.nonempty_of_sum_ne_zero hS, ?_⟩
  apply (mul_le_mul_iff_right₀ (hD.lt_of_ne hD0.symm)).mp
  calc D * (θ ^ 2 * ∑ i, η i) ≤ D * (θ ^ 2 * (B * e)) := by gcongr
    _ = θ ^ 2 * B * D * e := by ring
    _ ≤ 1 / 2 * e := by gcongr
    _ ≤ _ := by linarith only [hjump]

end TauCeti
