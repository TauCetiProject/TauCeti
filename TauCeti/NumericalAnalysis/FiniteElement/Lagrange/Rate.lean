/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Duality

/-!
# Error rates for conforming Lagrange elements

Céa's inequality transfers the zero-boundary Lagrange gradient estimate at `p = 2` to the Galerkin
solution of the uniformly elliptic Dirichlet problem. If the adjoint problem has `H²` regularity,
the Aubin–Nitsche estimate gains one more power of the mesh size for the error in `L²`. The
coefficient matrix may be nonsymmetric.

## Main results

* `TauCeti.exists_galerkin_rate`: `‖∇(u - u_h)‖_{L²} ≤ C h^s |u|_{s+1,2}` for `s ≤ k`.
* `TauCeti.exists_galerkin_L2_rate`: `‖u - u_h‖_{L²} ≤ C h^{s+1} |u|_{s+1,2}` for `s ≤ k` and
  `1 ≤ k`, under `H²` regularity of the adjoint problem.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (5.4.4), p. 136, and (5.4.8), p. 137.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 32.2, p. 117, and Lemma 32.11, p. 122.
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

/-- **Galerkin `L²` error rate.** Let the coefficient matrix `A` be uniformly elliptic and almost
everywhere strongly measurable on `Ω` in positive dimension, and let the adjoint Dirichlet problem
have `H²` regularity with constant `Creg`. For `1 ≤ k` and `s ≤ k` there is a constant `C ≥ 0`
uniform over all mesh families covering `Ω` with shape bound `σ` and connected stars. If the weak
Dirichlet solution `u` of `-div(A ∇u) = f` is the first-order part of `w ∈ H^{s+1}(Ω)`, every
conforming Lagrange Galerkin solution `uh` of degree `k` on a mesh of the family satisfies
`‖u - uh‖_{L²} ≤ C h^{s+1} |w|_{s+1,2}`, where `h` is the mesh size. This is one power of `h` more
than for the gradient in `TauCeti.exists_galerkin_rate`. -/
theorem exists_galerkin_L2_rate {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam σ Creg : ℝ} {k s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k)
    (hA : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin d))) A lam Lam)
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hreg : HasAdjointH2Regularity volume Ω A Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ → SimplicialMesh d, (∀ n, (T n).domainOpens = Ω) →
      IsShapeRegular T σ → (∀ n, (T n).HasConnectedStars) →
      ∀ {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
        {u : W1p0 volume Ω 2} (w : Wkp volume Ω 2 (s + 1)),
        Wkp.firstOrder s w = (u : W1p volume Ω 2) →
        IsWeakSolutionDirichlet A 0 0 f u → ∀ n (uh : W1p0 volume Ω 2),
          IsGalerkinSolution A 0 0 f ((T n).lagrangeSubmoduleW1p0 k Ω 2) uh →
          ‖W1p.value ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ ≤
            C * (T n).meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by
  obtain ⟨C₁, hC₁, hdual⟩ := exists_aubinNitsche (σ := σ) hk hA.upper_nonneg
    (fun _ hx ↦ hA.upper_bound hx) hAm hreg
  obtain ⟨C₂, hC₂, hrate⟩ := exists_galerkin_rate (σ := σ) hsk hA hAm
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun T hT hσ hM f u w hw hu n uh huh ↦ ?_⟩
  calc ‖W1p.value ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖
      ≤ C₁ * (T n).meshSize * ‖W1p.gradient ((u : W1p volume Ω 2) - (uh : W1p volume Ω 2))‖ :=
        hdual T hT hσ hM hu n uh huh
    _ ≤ C₁ * (T n).meshSize *
          (C₂ * (T n).meshSize ^ s * Wkp.seminorm (s + 1) (s + 1) le_rfl w) :=
        mul_le_mul_of_nonneg_left (hrate T hT hσ hM w hw hu n uh huh)
          (mul_nonneg hC₁ (T n).meshSize_nonneg)
    _ = C₁ * C₂ * (T n).meshSize ^ (s + 1) * Wkp.seminorm (s + 1) (s + 1) le_rfl w := by ring

end TauCeti
