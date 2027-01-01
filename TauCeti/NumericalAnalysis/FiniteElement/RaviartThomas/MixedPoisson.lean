/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space

/-!
# Exact divergence in the mixed Poisson method

The Raviart–Thomas flux space `TauCeti.SimplicialMesh.rtFamilies` couples the local
polynomial fields by continuity of their normal components. The pressure space is the
full broken polynomial space, so a test pressure may be supported on a single cell.

For a discrete solution the divergence agrees on each cell with the load in every
polynomial moment up to the pressure degree. As an L² function it is exactly the
orthogonal projection of the load onto the broken pressure space. In particular this
identifies the divergence error with a best approximation error, independently of the
compliance and of any mesh regularity constant.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, equations (51.5)–(51.6), pp. 380–381, discrete problem (51.21),
  p. 387, and Theorem 51.16 (i), pp. 388–389.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ
local notation "μ" => volume.restrict (M.domainOpens : Set E)

/-- A discrete solution of the mixed diffusion problem with compliance `C`, load `g` and
homogeneous Dirichlet data. The flux equation tests against conforming fields and the
conservation equation against all broken pressures. Integrability is explicit so both
equations are genuine integral identities even for variable coefficients. -/
structure IsMixedPoissonSolution (k : ℕ) (C : E → Matrix (Fin d) (Fin d) ℝ) (g : E → ℝ)
    (σ : Fin M.numCells → Fin d → P) (p : Fin M.numCells → P) : Prop where
  /-- The discrete flux is normal-continuous. -/
  flux_mem : σ ∈ M.rtFamilies k
  /-- The pressure can be discontinuous across facets. -/
  pressure_mem : p ∈ M.brokenPoly k
  /-- The load is square integrable on the open mesh domain. -/
  memLp : MemLp g 2 μ
  /-- Each compliance pairing is integrable on every cell. -/
  integrableOn_compliance : ∀ τ ∈ M.rtFamilies k, ∀ i, IntegrableOn (fun x ↦
    ∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x * polynomialEvalₗ (Fin d) (τ i l) x)
    (M.cell i).closedInterior
  /-- The weak constitutive equation with zero boundary pressure. -/
  flux_eq : ∀ τ ∈ M.rtFamilies k, ∑ i, ∫ x in (M.cell i).closedInterior,
    ((∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x * polynomialEvalₗ (Fin d) (τ i l) x) -
      polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x * polynomialEvalₗ (Fin d) (p i) x) = 0
  /-- The divergence and the load agree against all pressure tests. -/
  conservation : ∀ q ∈ M.brokenPoly k, ∑ i, ∫ x in (M.cell i).closedInterior,
    polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x * polynomialEvalₗ (Fin d) (q i) x =
      ∑ i, ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (q i) x

/-- For any compliance, zero flux and zero pressure solve the problem with zero load. -/
@[simp] theorem isMixedPoissonSolution_zero (k : ℕ) (C : E → Matrix (Fin d) (Fin d) ℝ) :
    M.IsMixedPoissonSolution k C 0 0 0 := by
  refine ⟨zero_mem _, zero_mem _, MemLp.zero, ?_, ?_, ?_⟩ <;> simp

variable {k : ℕ} {σ : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}

/-- The conservation equation identifies the divergence of a cellwise Raviart–Thomas
flux as the broken L² projection, independently of the constitutive equation. -/
theorem starProjection_eq_polyDivergence_of_conservation {g : E → ℝ}
    (hσ : ∀ i, σ i ∈ raviartThomas (Fin d) ℝ k) (hg : MemLp g 2 μ)
    (hcons : ∀ q ∈ M.brokenPoly k, ∑ i, ∫ x in (M.cell i).closedInterior,
      polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x * polynomialEvalₗ (Fin d) (q i) x =
        ∑ i, ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (q i) x) :
    (M.brokenPolyLp 2 k).starProjection (hg.toLp g) =
      M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)) :=
  (M.starProjection_brokenPolyLp_eq_iff hg (M.polyDivergence_mem_brokenPoly hσ)).mpr hcons

namespace IsMixedPoissonSolution

variable {M} {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ} {p : Fin M.numCells → MvPolynomial (Fin d) ℝ}
  (h : M.IsMixedPoissonSolution k C g σ p)

include h

/-- Local conservation of all moments through degree `k`. Testing with the constant
polynomial gives exact balance of the total source on each cell. -/
theorem setIntegral_polyDivergence_mul_eq (i : Fin M.numCells) {q : P} (hq : q.totalDegree ≤ k) :
    ∫ x in (M.cell i).closedInterior,
      polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x * polynomialEvalₗ (Fin d) q x =
    ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) q x :=
  (M.sum_setIntegral_mul_brokenPoly_eq_iff
    (u := fun i ↦ polynomialEvalₗ (Fin d) (polyDivergence (σ i))) (v := fun _ ↦ g)).mp
      h.conservation i q hq

/-- **Exact discrete divergence** (Ern–Guermond, Theorem 51.16 (i)). The L² projection
of the load onto the pressure space is the assembled divergence of the discrete flux. -/
theorem starProjection_eq_polyDivergence :
    (M.brokenPolyLp 2 k).starProjection (h.memLp.toLp g) =
      M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)) :=
  M.starProjection_eq_polyDivergence_of_conservation
    (M.mem_rtFamilies.mp h.flux_mem).1 h.memLp h.conservation

/-- When the load is a broken polynomial of pressure degree, the divergence reproduces
the given polynomials as formal polynomials on every cell. -/
theorem polyDivergence_eq_of_ae_eq {q : Fin M.numCells → P} (hq : q ∈ M.brokenPoly k)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) :
    (fun i ↦ polyDivergence (σ i)) = q :=
  M.eq_of_starProjection_brokenPolyLp_eq_of_ae_eq h.memLp h.starProjection_eq_polyDivergence hq hg

/-- The squared divergence error is bounded by the squared error of every broken
polynomial comparison, with constant one and no shape regularity assumption. -/
theorem sum_setIntegral_sub_polyDivergence_sq_le {q : Fin M.numCells → P}
    (hq : q ∈ M.brokenPoly k) :
    ∑ i, ∫ x in (M.cell i).closedInterior,
        (g x - polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x) ^ 2 ≤
      ∑ i, ∫ x in (M.cell i).closedInterior, (g x - polynomialEvalₗ (Fin d) (q i) x) ^ 2 :=
  M.sum_setIntegral_sub_sq_le_of_starProjection_brokenPolyLp_eq
    h.memLp h.starProjection_eq_polyDivergence hq

end IsMixedPoissonSolution

end TauCeti.SimplicialMesh
