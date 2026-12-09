/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# Convergence of the conforming Lagrange Galerkin method

The Galerkin solutions of a uniformly elliptic divergence-form Dirichlet problem on a fixed
domain converge in the gradient seminorm along shape-regular simplicial meshes whose mesh
sizes tend to zero, at every positive polynomial degree.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Corollary 26.15.
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology

namespace TauCeti

open PDE

/-- **Convergence in the energy seminorm.** For a uniformly elliptic, almost everywhere strongly
measurable coefficient matrix of a pure divergence-form elliptic operator, the conforming
Lagrange Galerkin solutions of positive degree on a shape-regular family of simplicial meshes
with fixed open domain in positive dimension and vanishing mesh size converge to the weak
Dirichlet solution in the
L² norm of the gradient. -/
theorem tendsto_galerkin {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {lam Lam σ : ℝ}
    {k : ℕ} (hk : 0 < k)
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {ι : Type*} {l : Filter ι} (T : ι → SimplicialMesh d) (hT : ∀ n, (T n).domainOpens = Ω)
    (hσ : IsShapeRegular T σ)
    (hh : Tendsto (fun n => (T n).meshSize) l (𝓝 0))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} {u : W1p0 volume Ω 2}
    (hu : IsWeakSolutionDirichlet A 0 0 f u) {uh : ι → W1p0 volume Ω 2}
    (huh : ∀ n, IsGalerkinSolution A 0 0 f ((T n).lagrangeSubmoduleW1p0 k Ω 2) (uh n)) :
    Tendsto (fun n => ‖W1p.gradient ((u : W1p volume Ω 2) - (uh n : W1p volume Ω 2))‖)
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hL : 0 ≤ Lam / lam := div_nonneg hA.upper_nonneg hA.pos.le
  have hpos : 0 < ε / (1 + Lam / lam) := div_pos hε (by linarith)
  filter_upwards [eventually_exists_lagrangeSubmoduleW1p0_norm_gradient_sub_lt
    (by norm_num) hk T hT hσ hh u hpos] with n hn
  obtain ⟨v, hv, hve⟩ := hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (norm_gradient_sub_le_div_mul_norm_gradient_sub hA hAm hu (huh n) hv).trans_lt ?_
  calc
    _ ≤ (1 + Lam / lam) * ‖W1p.gradient ((u : W1p volume Ω 2) - (v : W1p volume Ω 2))‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (1 + Lam / lam) * (ε / (1 + Lam / lam)) :=
      mul_lt_mul_of_pos_left hve (by linarith)
    _ = ε := by field_simp

end TauCeti
