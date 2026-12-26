/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.FacetTrace
public import TauCeti.NumericalAnalysis.FiniteElement.InteriorPenalty.Error
public import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.FacetError

/-!
# Approximation in the augmented interior penalty norm

For a homogeneous Dirichlet function in H^{s+1}, a single broken polynomial of degree
at most `s` approximates its gradient, its zero jumps and its outward fluxes to order
`s` in the augmented norm. The constant is uniform in the mesh. This gives the comparison
function for the symmetric interior penalty energy estimate `SimplicialMesh.sipgErrorSq_le`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.15) and Theorem 38.10, pp. 205–206.
-/

public section

open MeasureTheory MvPolynomial Set
open scoped ENNReal Gradient

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 2))

local notation "tr₂(" i ", " a ")" =>
  Affine.Simplex.facetTrace (μ := volume) (p := 2) (M.cell i)
    finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a

-- Express the cellwise gradient error using the coordinates in the discrete form.
private theorem integral_gradient_sub_sq (i : Fin M.numCells)
    (u : W1p volume M.domainOpens 2) (q : MvPolynomial (Fin (n + 2)) ℝ) :
    (∫ x in (M.cell i).closedInterior,
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x -
        ∇ (polynomialEvalₗ _ q) x‖ ^ 2) =
    ∫ x in (M.cell i).closedInterior, ∑ l,
      (W1p.gradient u x l - polynomialEvalₗ _ (pderiv l q) x) ^ 2 := by
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]
  apply integral_congr_ae
  filter_upwards [W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u] with x hx
  rw [hx, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.sub_apply, ← q.fderiv_polynomialEvalₗ_single, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

-- The zero boundary condition and trace matching eliminate all exact jumps.
private theorem jumpForm_le_sum_facetTrace_error {u : W1p volume M.domainOpens 2}
    (hu : u ∈ w1p0Submodule volume M.domainOpens 2) (v : M.CellPolynomials) :
    M.jumpForm v v ≤ 2 * ∑ i, ∑ a, ((M.cell i).faceOpposite a).cellDiam⁻¹ *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        (tr₂(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u) x -
          polynomialEvalₗ _ (v i) x) ^ 2 ∂μHE[n + 1] := by
  refine M.jumpForm_self_le_sum_trace_error
    (τ := fun i a ↦ tr₂(i, a) (W1p.restrictL (M.cellOpen_le_domainOpens i) u)) v
    (fun _ _ ↦ Lp.memLp _) ?_ (fun _ _ _ _ h ↦
      M.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some ENNReal.ofNat_ne_top h u)
  intro i a hb
  rw [(M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule
    finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a (M.cellOpen_le_domainOpens i)
    (by simpa only [M.coe_domainOpens, M.frontier_interior_domain]
      using hb.closedInterior_subset_frontier) hu]
  exact Lp.coeFn_zero _ _ _

/-- **Global approximation in the augmented SIPG norm.** In dimension `n + 2`, the squared
energy and averaged normal derivative errors together are bounded by a constant times
`h^{2(m+1)} |u|²_{H^{m+2}}`. The comparison has degree at most `m + 1` on each
cell. Only the dimension, order and cell shape bound enter the constant. -/
theorem exists_sipg_approximation (σ : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 2),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ u : Wkp volume M.domainOpens 2 (m + 2),
        Wkp.firstOrder (m + 1) u ∈ w1p0Submodule volume M.domainOpens 2 →
        ∃ v ∈ M.brokenPoly (m + 1),
          M.sipgErrorSq (W1p.gradient (Wkp.firstOrder (m + 1) u)) v +
            M.sipgFluxErrorSq (fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a u) v ≤
          C * (M.meshSize ^ (m + 1) * Wkp.seminorm (m + 2) (m + 2) le_rfl u) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_polynomial_sipg_approximation (n := n) σ m
  refine ⟨2 * C, by positivity, fun M hM u hu ↦ ?_⟩
  choose v hv he using fun i ↦ h (M.cell i) (hM i)
    (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u)
  refine ⟨v, M.mem_brokenPoly.mpr hv, ?_⟩
  have hr (i : Fin M.numCells) :
      Wkp.firstOrder (m + 1) (Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 2) u) =
        W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder (m + 1) u) := by
    have ht := Wkp.toOrderL_restrictL (M.cellOpen_le_domainOpens i) (Nat.succ_pos (m + 1)) u
    rw [Wkp.toOrderL_one_left_apply, Wkp.toOrderL_one_left_apply, Wkp.restrictL_one] at ht
    exact ht
  -- Sum the one-sided errors before replacing the cell diameters by the mesh size.
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i
  simp only [hr, M.integral_gradient_sub_sq, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hmesh := M.sum_cellDiam_pow_mul_seminorm_rpow_le ENNReal.ofNat_ne_top (m + 1) le_rfl u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmesh
  have hlocal := hs.trans (mul_le_mul_of_nonneg_left hmesh hC)
  have hj := M.jumpForm_le_sum_facetTrace_error hu v
  have hf := M.sum_avgNormalDeriv_error_le
    (τ := fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a u) v
    (fun _ _ ↦ Lp.memLp _) (fun _ _ _ _ h ↦
      M.normalDerivTrace_ae_eq_neg_of_neighborFacet_eq_some ENNReal.ofNat_ne_top h u)
  have hf₀ := M.sipgFluxErrorSq_nonneg (fun i a ↦ M.normalDerivTrace ENNReal.ofNat_ne_top i a u) v
  have hg₀ : 0 ≤ ∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
      (W1p.gradient (Wkp.firstOrder (m + 1) u) x l -
        polynomialEvalₗ _ (pderiv l (v i)) x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- Only the jump estimate costs a factor of two.
  rw [sipgErrorSq_def, add_assoc, mul_assoc 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlocal zero_le_two)
  rw [mul_add, mul_add]
  refine add_le_add (le_mul_of_one_le_left hg₀ one_le_two) (add_le_add hj ?_)
  rw [sipgFluxErrorSq_def] at hf₀ ⊢
  refine hf.trans ?_
  simp only [M.normalDerivTrace_apply ENNReal.ofNat_ne_top _ _ u] at hf hf₀ ⊢
  exact le_mul_of_one_le_left (hf₀.trans hf) one_le_two

end TauCeti.SimplicialMesh
