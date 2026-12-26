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
# Gradient error rates for conforming Lagrange elements

Céa's inequality transfers the zero-boundary Lagrange gradient estimate at `p = 2` to the Galerkin
solution of the uniformly elliptic Dirichlet problem. The coefficient matrix may be
nonsymmetric.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (5.4.4), p. 136.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 32.2, p. 117.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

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
    (d := d) (p := 2) (by norm_num) k σ
  refine ⟨Lam / lam * C, mul_nonneg hL hC, fun T hT hσ hM f u w hw hu n uh huh ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := happ (T n) (hT n) (fun i ↦ by
    rw [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def]
    exact (isShapeRegular_iff.mp hσ) n i) (hM n) s hsk w u hw
  refine (norm_gradient_sub_le_div_mul_norm_gradient_sub hA hAm hu huh hv).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he hL

end TauCeti
