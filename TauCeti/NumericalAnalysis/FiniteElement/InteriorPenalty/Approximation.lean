/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
public import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.FacetError

/-!
# Approximation in the augmented interior penalty norm

A single broken polynomial approximates a homogeneous Dirichlet function in the energy
norm and its normal derivatives in the weighted facet norm. This supplies the comparison
function for `TauCeti.SimplicialMesh.sipgErrorSq_le`. The constant is uniform over meshes
with the given shape bound, including meshes with widely varying cell diameters.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.15) and Theorem 38.10, pp. 205–206.
-/

public section

open MeasureTheory MvPolynomial
open scoped ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable {n m : ℕ} (M : SimplicialMesh (n + 2))

local notation "tr₂(" M ", " i ", " a ")" =>
  Affine.Simplex.facetTrace (μ := volume) (SimplicialMesh.cell M i) finrank_euclideanSpace_fin
    (p := 2) ENNReal.ofNat_ne_top a
local notation "res(" M ", " m ", " i ", " u ")" =>
  Wkp.restrictL (SimplicialMesh.cellOpen_le_domainOpens M i) (m + 2) u
local notation "flux(" M ", " m ", " i ", " a ", " u ")" =>
  tr₂(M, i, a) (Wkp.firstOrder m (Wkp.lineDerivL
    (Affine.Simplex.facetNormal (SimplicialMesh.cell M i) a) (m + 1) res(M, m, i, u)))

private theorem sipgErrorSq_eq_sum_cell_add_jumpForm
    (u : Wkp volume M.domainOpens 2 (m + 2)) (v : M.CellPolynomials) :
    M.sipgErrorSq (W1p.gradient (Wkp.firstOrder (m + 1) u)) v =
      (∑ i, ∫ x in (M.cell i).closedInterior,
        ‖W1p.gradient (Wkp.firstOrder (m + 1) res(M, m, i, u)) x -
          ∇ (polynomialEvalₗ _ (v i)) x‖ ^ 2) + M.jumpForm v v := by
  rw [sipgErrorSq_def]
  refine congrArg (· + M.jumpForm v v) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]
  refine integral_congr_ae ?_
  have h := Wkp.iteratedGradient_toOrderL_restrictL_ae (M.cellOpen_le_domainOpens i)
    (j := 0) (by omega : 1 ≤ m + 1 + 1) u
  rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero,
    Wkp.toOrderL_one_left_apply, Wkp.toOrderL_one_left_apply] at h
  filter_upwards [h] with x hx
  simp only [hx, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply,
    gradient_apply_eq_fderiv_apply_single, fderiv_polynomialEvalₗ_single]

/-- For `s = m + 1`, a broken polynomial of degree at most `s` approximates every
`H^{s+1} ∩ H¹₀` function to order `s` in the augmented SIPG norm. The bound includes
the jumps and the error of the averaged normal derivatives, with the exact flux given
by the cell traces of the weak normal derivatives. -/
theorem exists_brokenPoly_sipg_approximation (σ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 2),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ u : Wkp volume M.domainOpens 2 (m + 2),
        Wkp.firstOrder (m + 1) u ∈ w1p0Submodule volume M.domainOpens 2 →
        ∃ v ∈ M.brokenPoly (m + 1),
          M.sipgErrorSq (W1p.gradient (Wkp.firstOrder (m + 1) u)) v +
            M.sipgFluxErrorSq (fun i a ↦ flux(M, m, i, a, u)) v ≤
          C * (M.meshSize ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl u) ^ 2 := by
  obtain ⟨B, hB, hcell⟩ := exists_polynomial_sipg_approximation (n := n) σ m
  refine ⟨2 * B, by positivity, fun M hM u hu ↦ ?_⟩
  choose v hv he using fun i ↦ hcell (M.cell i) (hM i) res(M, m, i, u)
  refine ⟨v, M.mem_brokenPoly.mpr hv, ?_⟩
  have hres (i : Fin M.numCells) : Wkp.firstOrder (m + 1) res(M, m, i, u) =
      W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder (m + 1) u) := by
    have ht := Wkp.toOrderL_restrictL (M.cellOpen_le_domainOpens i) (Nat.succ_pos (m + 1)) u
    rw [Wkp.toOrderL_one_left_apply, Wkp.restrictL_one, Wkp.toOrderL_one_left_apply] at ht
    exact ht
  have hj := M.jumpForm_self_le_sum_trace_error
    (τ := fun i a ↦ tr₂(M, i, a) (Wkp.firstOrder (m + 1) res(M, m, i, u))) v
    (fun _ _ ↦ Lp.memLp _) (by
      intro i a hb
      rw [hres, (M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule
        finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a (M.cellOpen_le_domainOpens i)
        (by simpa only [M.coe_domainOpens, M.frontier_interior_domain] using
          hb.closedInterior_subset_frontier) hu]
      exact Lp.coeFn_zero _ _ _) (by
      intro i a j b h
      rw [hres, hres]
      exact M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some
        ENNReal.ofNat_ne_top h (Wkp.firstOrder (m + 1) u))
  have hf := M.sum_avgNormalDeriv_error_le (τ := fun i a ↦ flux(M, m, i, a, u)) v
    (fun _ _ ↦ Lp.memLp _) fun _ _ _ _ h ↦
      M.facetTrace_lineDerivL_ae_eq_neg_of_neighborFacet_eq_some ENNReal.ofNat_ne_top h u
  -- Sum the local bounds before replacing the cell diameters by the mesh size.
  have hs := M.sum_cellDiam_pow_mul_seminorm_rpow_le ENNReal.ofNat_ne_top (m + 1) le_rfl u
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i
  rw [← Finset.mul_sum] at hsum
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left hs hB)
  simp only [Finset.sum_add_distrib] at htotal
  have hpos := M.sipgFluxErrorSq_nonneg (fun i a ↦ flux(M, m, i, a, u)) v
  rw [M.sipgErrorSq_eq_sum_cell_add_jumpForm u v, sipgFluxErrorSq_def]
  rw [sipgFluxErrorSq_def] at hpos
  have hg : 0 ≤ ∑ i, ∫ x in (M.cell i).closedInterior,
      ‖W1p.gradient (Wkp.firstOrder (m + 1) res(M, m, i, u)) x -
        ∇ (polynomialEvalₗ _ (v i)) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  simp only [show n + 2 - 1 = n + 1 by omega] at hj hf hpos ⊢
  -- The jump bound costs a factor of two. Enlarge the other two terms to match.
  linear_combination 2 * htotal + hj + 2 * hf + hg + hpos

end TauCeti.SimplicialMesh
