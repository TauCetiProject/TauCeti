/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm

/-!
# Gradient error rates for conforming Lagrange elements

For a function in `W^{s+1,p}` with zero boundary values, the Lagrange space of degree
`k ≥ s` admits an approximation with gradient error bounded by `C h^s |u|_{s+1,p}`.
The constant is uniform over meshes with a common shape bound and connected stars.
For positive degree, Scott–Zhang interpolation preserves the boundary condition and
the sum of the local gradient estimates gives the global bound. At degree zero the
zero function suffices.

At `p = 2`, Céa's inequality transfers this approximation estimate to the Galerkin
solution of the uniformly elliptic Dirichlet problem. The coefficient matrix may be
nonsymmetric.

## References

* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), 483–493, Section 4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (4.8.7)–(4.8.16), pp. 122–123, and (5.4.4), p. 136.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 32.2, p. 117.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- In positive dimension, for `1 ≤ p < ∞`, degree `k` and shape bound `σ`, there is a
constant `C ≥ 0` valid for every simplicial mesh of `Ω` with connected stars and
`h_K ≤ σ ρ_K` on each cell. For every `s ≤ k` and `w ∈ W^{s+1,p}(Ω)` with first-order
part `u ∈ W₀^{1,p}(Ω)`, some zero-boundary Lagrange function `v` of degree `k` satisfies
`‖∇(u - v)‖_{Lᵖ} ≤ C h^s |w|_{s+1,p}`, where `h` is the mesh size. -/
theorem exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s ≤ k, ∀ (w : Wkp volume Ω p (s + 1)) (u : W1p0 volume Ω p),
        Wkp.firstOrder s w = (u : W1p volume Ω p) →
        ∃ v ∈ M.lagrangeSubmoduleW1p0 k Ω p,
          ‖W1p.gradient ((u : W1p volume Ω p) - (v : W1p volume Ω p))‖ ≤
            C * M.meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun M _ _ _ s hs w u hw ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩
    obtain rfl := Nat.eq_zero_of_le_zero hs
    simp only [Submodule.coe_zero, sub_zero, pow_zero, one_mul]
    rw [Wkp.seminorm_one_apply 0 le_rfl w, hw]
  | succ k =>
    cases d with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      obtain ⟨C, hC, hI⟩ := SimplicialMesh.exists_scottZhang (n := n) hp k.succ_pos σ
      refine ⟨C ^ p.toReal⁻¹, Real.rpow_nonneg hC _, fun M hΩ hσ hM s hs w u hw ↦ ?_⟩
      subst Ω
      obtain ⟨I, hmem, _, hzero, herr⟩ := hI M hσ hM
      refine ⟨⟨I (u : W1p volume M.domainOpens p), hzero _ u.property⟩,
        M.mem_lagrangeSubmoduleW1p0_iff.mpr (hmem _), ?_⟩
      simpa only [Subtype.coe_mk, hw] using
        M.norm_gradient_le_mul_meshSize_pow_of_sum_le hp hC w _ (herr s hs w).2

open PDE

/-- **Galerkin gradient error rate.** For a uniformly elliptic, almost everywhere strongly
measurable coefficient matrix on `Ω` in positive dimension, and `s ≤ k`, there is a
constant `C ≥ 0` uniform over all mesh families covering `Ω` with shape bound `σ` and
connected stars. If the weak Dirichlet solution `u` of `-div(A ∇u) = f` is the first-order
part of `w ∈ H^{s+1}(Ω)`, every conforming Lagrange Galerkin solution `uh` of degree `k`
on a mesh of the family satisfies `‖∇(u - uh)‖_{L²} ≤ C h^s |w|_{s+1,2}`. -/
theorem exists_galerkin_rate {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam σ : ℝ} {k s : ℕ} (hsk : s ≤ k)
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, (∀ n, (T n).domainOpens = Ω) →
      IsShapeRegular T σ → (∀ n, (T n).HasConnectedStars) →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2} (w : Wkp volume Ω 2 (s + 1)),
        Wkp.firstOrder s w = (u : W1p volume Ω 2) →
        IsWeakSolutionDirichlet A 0 0 f u → ∀ n (uh : W1p0 volume Ω 2),
          IsGalerkinSolution A 0 0 f ((T n).lagrangeSubmoduleW1p0 k Ω 2) uh →
          ‖W1p.gradient ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ ≤
            C * (T n).meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  have hL : 0 ≤ Lam / lam := div_nonneg hA.upper_nonneg hA.pos.le
  obtain ⟨C, hC, happ⟩ := exists_lagrangeSubmoduleW1p0_norm_gradient_sub_le
    (Ω := Ω) (p := 2) (by norm_num) k σ
  refine ⟨Lam / lam * C, mul_nonneg hL hC, fun T hT hσ hM f u w hw hu n uh huh ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := happ (T n) (hT n) (fun i ↦ by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact (isShapeRegular_iff.mp hσ) n i) (hM n) s hsk w u hw
  refine (norm_gradient_sub_le_div_mul_norm_gradient_sub hA hAm hu huh hv).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hL

end TauCeti
