/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.FullMultigrid
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.DirichletConvergence

/-!
# Full multigrid on nested Lagrange spaces

For the Poisson problem on a fixed domain, suppose the level solvers contract the energy
error uniformly. Then full multigrid with a fixed positive number of steps per level
converges in energy on shape-regular meshes with vanishing mesh size and nested conforming
Lagrange spaces of positive degree.
This qualitative version of the convergence result of Brenner and Scott
(*The Mathematical Theory of Finite Element Methods*, 3rd ed., Theorem 6.7.1, p. 170)
uses convergence of the Galerkin solutions. In particular it applies to weak solutions
without H² regularity.
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped Topology

namespace TauCeti

open PDE

/-- On nested Lagrange spaces of positive degree, full multigrid converges to the weak
Dirichlet solution in energy for any initial vector if the level solver contracts the
energy error uniformly and the mesh sizes tend to zero. The contraction is measured
relative to the Galerkin solution on the new mesh. -/
theorem tendsto_norm_gradient_sub_fullMultigrid_lagrange {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {σ ζ : ℝ} {p r : ℕ} (hp : 0 < p)
    (T : ℕ → SimplicialMesh d) (hT : ∀ k, (T k).domainOpens = Ω) (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun k ↦ (T k).meshSize) atTop (𝓝 0))
    (hV : ∀ k, (T k).lagrangeSubmoduleW1p0 p Ω 2 ≤ (T (k + 1)).lagrangeSubmoduleW1p0 p Ω 2)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : W1p0 volume Ω 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f u)
    {step : ∀ k, (T (k + 1)).lagrangeSubmoduleW1p0 p Ω 2 →
      (T (k + 1)).lagrangeSubmoduleW1p0 p Ω 2}
    (hζ : 0 ≤ ζ) (hr : ζ ^ r < 1)
    (hstep : ∀ k w, IsGalerkinSolution (fun _ ↦ 1) 0 0 f
      ((T (k + 1)).lagrangeSubmoduleW1p0 p Ω 2) w →
      ∀ x, ‖W1p.gradient (w - (step k x).val : W1p volume Ω 2)‖ ≤
        ζ * ‖W1p.gradient (w - x.val : W1p volume Ω 2)‖)
    (x₀ : (T 0).lagrangeSubmoduleW1p0 p Ω 2) :
    Tendsto (fun k ↦ ‖W1p.gradient (u - (fullMultigrid hV step r x₀ k).val : W1p volume Ω 2)‖)
      atTop (𝓝 0) := by
  have hA := uniformlyEllipticOn_const_one_one (n := Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hex (k : ℕ) := (existsUnique_isGalerkinSolution (b := 0) (c := 0) (gamma := 0) hA
    aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) ((T k).lagrangeSubmoduleW1p0 p Ω 2) f).exists
  choose U hU using hex
  exact tendsto_norm_gradient_sub_fullMultigrid (U := fun k ↦ ⟨U k, (hU k).mem⟩) hu hU hV hζ
    (fun k ↦ hstep k _ (hU (k + 1))) hr
    (tendsto_galerkin hp hA aestronglyMeasurable_const T hT hσ hh hu hU) x₀

end TauCeti
