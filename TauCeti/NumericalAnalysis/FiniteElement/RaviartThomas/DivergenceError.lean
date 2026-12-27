/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.ProjectionError

/-!
# Divergence error in the mixed Poisson method

The conservation equation identifies the discrete divergence with the broken L² projection
of the load. Its approximation rate therefore requires regularity only of the load.
For a mixed Poisson solution the hypotheses on the flux and its moments follow from
`IsMixedPoissonSolution.flux_mem` and `IsMixedPoissonSolution.conservation`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Theorem 51.16 (i)–(ii), pp. 388–389.
-/

public section

open MeasureTheory

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- **Divergence error estimate** for a cellwise Raviart–Thomas flux satisfying the
discrete conservation equation. For an Hʳ load with `r ≤ k + 1`, the broken L² error
is of order `r`, uniformly over shape-regular meshes. No constitutive law is needed. -/
theorem exists_polyDivergence_error_le_of_conservation (σ : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ k : ℕ, r ≤ k + 1 → ∀ (u : Wkp volume M.domainOpens 2 r) (g : E → ℝ),
      ⇑(Wkp.value r u) =ᵐ[volume.restrict M.domainOpens] g →
      ∀ v : Fin M.numCells → Fin d → P, (∀ i, v i ∈ raviartThomas (Fin d) ℝ k) →
      (∀ q ∈ M.brokenPoly k, ∑ i, ∫ x in (M.cell i).closedInterior,
        polynomialEvalₗ (Fin d) (polyDivergence (v i)) x * polynomialEvalₗ (Fin d) (q i) x =
          ∑ i, ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) (q i) x) →
      √(∑ i, ∫ x in (M.cell i).closedInterior,
        (g x - polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2) ≤
          C * M.meshSize ^ r * Wkp.seminorm r r le_rfl u := by
  obtain ⟨C, hC, hproj⟩ := exists_norm_sub_starProjection_brokenPolyLp_le (d := d) σ r
  refine ⟨C, hC, fun M hM k hk u g hu v hv hcons ↦ ?_⟩
  have hg := (Lp.memLp (Wkp.value r u)).ae_eq hu
  have heq : Wkp.value r u = hg.toLp g := Lp.ext (hu.trans hg.coeFn_toLp.symm)
  have h := hproj M hM k hk u
  rw [heq, M.starProjection_eq_polyDivergence_of_conservation hv hg hcons] at h
  rw [← M.norm_sub_brokenPolyToLp_sq hg, Real.sqrt_sq (norm_nonneg _)]
  exact h

/-- For a mixed Poisson solution the divergence error has order `r` for an Hʳ load
with `r ≤ k + 1`. The constant is independent of the compliance and the solution. -/
theorem IsMixedPoissonSolution.exists_polyDivergence_error_le (σ : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ k : ℕ, r ≤ k + 1 → ∀ {A : E → Matrix (Fin d) (Fin d) ℝ} {g : E → ℝ}
        {v : Fin M.numCells → Fin d → P} {p : Fin M.numCells → P},
      M.IsMixedPoissonSolution k A g v p → ∀ u : Wkp volume M.domainOpens 2 r,
      ⇑(Wkp.value r u) =ᵐ[volume.restrict M.domainOpens] g →
      √(∑ i, ∫ x in (M.cell i).closedInterior,
        (g x - polynomialEvalₗ (Fin d) (polyDivergence (v i)) x) ^ 2) ≤
          C * M.meshSize ^ r * Wkp.seminorm r r le_rfl u := by
  obtain ⟨C, hC, hdiv⟩ := exists_polyDivergence_error_le_of_conservation (d := d) σ r
  exact ⟨C, hC, fun M hM k hk _ g v _ h u hu ↦
    hdiv M hM k hk u g hu v (M.mem_rtFamilies.mp h.flux_mem).1 h.conservation⟩

end TauCeti.SimplicialMesh
