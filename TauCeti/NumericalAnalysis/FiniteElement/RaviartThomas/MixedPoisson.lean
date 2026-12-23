/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial
import TauCeti.LinearAlgebra.Pi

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

/-- Global Raviart–Thomas fields of degree `k`. The two normal components on a shared
facet are compared using the same normal, pointing out of the first cell. -/
def rtFamilies (k : ℕ) : Submodule ℝ (Fin M.numCells → Fin d → P) where
  carrier := {v | (∀ i, v i ∈ raviartThomas (Fin d) ℝ k) ∧
    ∀ i a j, M.neighbor i a = some j →
      EqOn (normalComp (v i) ((M.cell i).facetNormal a))
        (normalComp (v j) ((M.cell i).facetNormal a))
        ((M.cell i).faceOpposite a).closedInterior}
  zero_mem' := ⟨fun _ ↦ zero_mem _, fun _ _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro v w ⟨hv, hvn⟩ ⟨hw, hwn⟩
    refine ⟨fun i ↦ add_mem (hv i) (hw i), fun i a j hj x hx ↦ ?_⟩
    simp only [Pi.add_apply, normalComp_add, hvn i a j hj hx, hwn i a j hj hx]
  smul_mem' := by
    rintro c v ⟨hv, hvn⟩
    refine ⟨fun i ↦ Submodule.smul_mem _ c (hv i), fun i a j hj x hx ↦ ?_⟩
    simp only [Pi.smul_apply, normalComp_smul, hvn i a j hj hx]

variable {k : ℕ} {σ : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}

/-- Membership amounts to the cellwise shape condition and equality of normal traces. -/
theorem mem_rtFamilies :
    σ ∈ M.rtFamilies k ↔ (∀ i, σ i ∈ raviartThomas (Fin d) ℝ k) ∧
      ∀ i a j, M.neighbor i a = some j →
        EqOn (normalComp (σ i) ((M.cell i).facetNormal a))
          (normalComp (σ j) ((M.cell i).facetNormal a))
          ((M.cell i).faceOpposite a).closedInterior := (Iff.rfl)

instance (k : ℕ) : Module.Finite ℝ (M.rtFamilies k) := by
  let V := Submodule.pi (univ : Set (Fin M.numCells)) fun _ ↦ raviartThomas (Fin d) ℝ k
  have : Module.Finite ℝ V := Module.Finite.equiv (Submodule.piEquiv _).symm
  have h : M.rtFamilies k ≤ V := fun _ hv ↦
    Submodule.mem_pi.mpr fun i _ ↦ (M.mem_rtFamilies.mp hv).1 i
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective _)

/-- The cellwise divergence of a global Raviart–Thomas field is a discrete pressure. -/
theorem polyDivergence_mem_brokenPoly (hσ : σ ∈ M.rtFamilies k) :
    (fun i ↦ polyDivergence (σ i)) ∈ M.brokenPoly k := by
  refine M.mem_brokenPoly.mpr fun i ↦ (mem_restrictTotalDegree _ _ _).mp ?_
  exact map_polyDivergence_raviartThomas_le k
    ⟨σ i, (M.mem_rtFamilies.mp hσ).1 i, rfl⟩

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
    ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) q x := by
  have hq' : Pi.single i q ∈ M.brokenPoly k := by
    refine M.mem_brokenPoly.mpr fun j ↦ ?_
    by_cases hj : j = i
    · simpa [hj] using hq
    · simp [Pi.single_eq_of_ne hj]
  have heq := h.conservation _ hq'
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at heq
  · simpa using heq
  all_goals intro j _ hj; simp [Pi.single_eq_of_ne hj]

/-- **Exact discrete divergence** (Ern–Guermond, Theorem 51.16 (i)). The L² projection
of the load onto the pressure space is the assembled divergence of the discrete flux. -/
theorem starProjection_eq_polyDivergence :
    (M.brokenPolyLp 2 k).starProjection (h.memLp.toLp g) =
      M.brokenPolyToLp 2 (fun i ↦ polyDivergence (σ i)) :=
  (M.starProjection_brokenPolyLp_eq_iff h.memLp
    (M.polyDivergence_mem_brokenPoly h.flux_mem)).mpr h.conservation

/-- When the load is a broken polynomial of pressure degree, the divergence reproduces
the given polynomials as formal polynomials on every cell. -/
theorem polyDivergence_eq_of_ae_eq {q : Fin M.numCells → P} (hq : q ∈ M.brokenPoly k)
    (hg : ∀ i, g =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) :
    (fun i ↦ polyDivergence (σ i)) = q := by
  have heq : h.memLp.toLp g = M.brokenPolyToLp 2 q := by
    refine Lp.ext (h.memLp.coeFn_toLp.trans (M.ae_restrict_domainOpens_iff.mpr fun i ↦ ?_))
    exact (hg i).trans (M.coeFn_brokenPolyToLp 2 q i).symm
  apply M.brokenPolyToLp_injective 2
  rw [← h.starProjection_eq_polyDivergence, heq]
  exact Submodule.starProjection_eq_self_iff.mpr (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)

/-- The squared divergence error is bounded by the squared error of every broken
polynomial comparison, with constant one and no shape regularity assumption. -/
theorem sum_setIntegral_sub_polyDivergence_sq_le {q : Fin M.numCells → P}
    (hq : q ∈ M.brokenPoly k) :
    ∑ i, ∫ x in (M.cell i).closedInterior,
        (g x - polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x) ^ 2 ≤
      ∑ i, ∫ x in (M.cell i).closedInterior, (g x - polynomialEvalₗ (Fin d) (q i) x) ^ 2 := by
  rw [← M.norm_sub_brokenPolyToLp_sq h.memLp (fun i ↦ polyDivergence (σ i)),
    ← M.norm_sub_brokenPolyToLp_sq h.memLp q, ← h.starProjection_eq_polyDivergence]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem (M.brokenPolyToLp_mem_brokenPolyLp.mpr hq)

end IsMixedPoissonSolution

end TauCeti.SimplicialMesh
