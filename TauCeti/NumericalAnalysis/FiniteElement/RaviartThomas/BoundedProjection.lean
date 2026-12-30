/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.PressureReconstruction
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Analysis.Real.Sqrt
import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Moments
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Smoothing
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Lift
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.PressureJump

/-!
# Uniformly bounded commuting projections for the divergence

On shape-regular meshes with connected stars in dimension at least two, there are
uniformly L²-bounded projections onto the conforming Raviart–Thomas space and the
broken pressure space which commute with divergence on H(div).

We use the dual characterization by pressure reconstruction in
`exists_commutingProjection_iff_exists_pressureReconstruction`. Smooth the cell means
into the Dirichlet Lagrange space and lift the missing moments with cell bubbles.
The discrete divergence pairing controls both the variation inside cells and the jumps
of the means. These bounds control the residual divided by the local cell diameter,
as required by the gradient estimate for the lift. The result therefore allows
graded meshes. Dimension enters through the comparison of neighbouring cell sizes.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Theorem 23.12, p. 296 (the divergence square).
-/

public section

open MeasureTheory Submodule
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

-- Both terms in the smoother's error estimate are controlled by the same pairing.
private theorem exists_smoothing_of_divergence_bound (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ L G D : ℝ, ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∃ S : Lp ℝ 2 (volume.restrict M.domainOpens) →L[ℝ] W1p0 volume M.domainOpens 2,
        ∀ q, ‖W1p0.valueL (S q)‖ ≤ L * ‖q‖ ∧
        (q ∈ M.brokenPolyLp 2 k → ∀ R : ℝ,
          (∀ v g, (v, g) ∈ M.rtDivergenceGraph k → ⟪g, q⟫ ≤ R * ‖v‖) →
          ‖W1p.gradient (S q : W1p volume M.domainOpens 2)‖ ^ 2 ≤ G * R ^ 2 ∧
          ∑ i, (lpNorm (q - W1p0.valueL (S q) : Lp ℝ 2 (volume.restrict M.domainOpens)) 2
            (volume.restrict (M.cell i).closedInterior) / (M.cell i).cellDiam) ^ 2 ≤
              D * R ^ 2) := by
  obtain ⟨A, -, hA⟩ := exists_sum_inv_cellDiam_sq_mul_sub_average_sq_le (d := d) k
  obtain ⟨C, hC, h⟩ := exists_l2Smoothing hd σ
  let J := σ ^ 2 * (4 * (((d : ℝ) + 1) / d ^ 2))
  refine ⟨√C, C * J, 2 * (A + C * J), fun M hσ hM ↦ ?_⟩
  obtain ⟨S, hS⟩ := h M hσ hM
  refine ⟨S, fun q ↦ ?_⟩
  obtain ⟨-, hv, hg, he⟩ := hS q
  refine ⟨by simpa only [Real.sqrt_mul_sq, abs_norm] using Real.le_sqrt_of_sq_le hv,
    fun hq R hR ↦ ?_⟩
  let m := fun i ↦ ⨍ x in (M.cell i).closedInterior, q x
  have hj : (∑ i, volume.real (M.cell i).closedInterior / (M.cell i).cellDiam ^ 2 *
      ∑ a, (m i - (M.neighbor i a).elim 0 m) ^ 2) ≤ J * R ^ 2 := by
    have hjump := M.sum_volume_div_cellDiam_sq_mul_sub_setAverage_sq_le
      (k := k) (q := q) (R := R) hd hσ (fun v g hv ↦ by rw [real_inner_comm]; exact hR v g hv)
    unfold J
    rw [mul_assoc]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) hjump
    rw [← (M.cell i).volume_eq_volume_real_closedInterior (by simp), Finset.mul_sum]
  have hJ := mul_le_mul_of_nonneg_left hj hC
  rw [← mul_assoc] at hJ
  refine ⟨hg.trans hJ, he.trans ?_⟩
  rw [mul_assoc, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ hJ) zero_le_two
  -- Compute the within-cell oscillation using the polynomial representative of q.
  rw [brokenPolyLp_def, Submodule.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_) (hA M p hp R hR)
  have heval := M.coeFn_brokenPolyToLp 2 p i
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [heval] with x hx
  rw [hx, average_congr heval]

-- The projected gradient of *any* moment lift represents the negative adjoint divergence.
private theorem inner_le_of_pressure_moments {M : SimplicialMesh d} {k : ℕ}
    {u : W1p0 volume M.domainOpens 2} {q : Lp ℝ 2 (volume.restrict (M.domainOpens : Set E))}
    (hu : (M.brokenPolyLp 2 k).starProjection (W1p0.valueL u) = q)
    (v g) (hvg : (v, g) ∈ M.rtDivergenceGraph k) :
    ⟪g, q⟫ ≤ ‖(M.rtFamiliesL2 k).starProjection (W1p.gradient u.val)‖ * ‖v‖ := by
  obtain ⟨hv, hg⟩ := M.rtDivergenceGraph_le_prod k hvg
  have h := hasWeakDivergenceOn_iff_inner_gradient.mp
    (M.hasWeakDivergenceOn_of_mem_rtDivergenceGraph hvg) u
  rw [← inner_starProjection_right_of_mem hg, hu, ← inner_starProjection_right_of_mem hv] at h
  rw [← neg_eq_iff_eq_neg.mpr h, ← inner_neg_left, mul_comm]
  exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])

/-- **Uniformly bounded commuting projections for H(div).** In dimension at least two,
a common shape bound and connected stars suffice for a uniform L² bound on projections
onto the conforming Raviart–Thomas fields and broken polynomials of degree `k`.
For any field with square-integrable weak divergence, the divergence of its projection
equals the pressure projection of its divergence. Meshes of Lipschitz domains have
connected stars by `hasConnectedStars_of_isLipschitzDomain`. -/
theorem exists_boundedCommutingProjection_div (hd : 2 ≤ d) (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      let V := Lp E 2 (volume.restrict M.domainOpens)
      let W := Lp ℝ 2 (volume.restrict M.domainOpens)
      ∃ J : V →L[ℝ] V, ∃ Jb : W →L[ℝ] W,
        LinearMap.IsProj (M.rtFamiliesL2 k) J ∧ LinearMap.IsProj (M.brokenPolyLp 2 k) Jb ∧
        ‖J‖ ≤ C ∧ ‖Jb‖ ≤ C ∧
        ∀ (v : V) (g : W), HasWeakDivergenceOn volume M.domainOpens v g →
          (J v, Jb g) ∈ M.rtDivergenceGraph k := by
  obtain ⟨L, G, D, hs⟩ := exists_smoothing_of_divergence_bound hd k σ
  obtain ⟨K, hK, hb⟩ := exists_lifting_starProjection_brokenPolyLp_eq (d := d) k σ
  let C := max 1 (max (L + K * (1 + L)) (√G + √(K ^ 2 * D)))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun M hσ hM ↦ ?_⟩
  obtain ⟨S, hS⟩ := hs M hσ hM
  obtain ⟨B, hB⟩ := hb M hσ
  apply (M.exists_commutingProjection_iff_exists_pressureReconstruction hC).mpr
  -- Smooth first, then restore all moments by lifting the residual.
  let T := ContinuousLinearMap.id ℝ _ - W1p0.valueL.comp S
  let R := (S + B.comp T).toLinearMap.comp (M.brokenPolyLp 2 k).subtype
  refine ⟨R, fun q ↦ ?_⟩
  let w := q.val - W1p0.valueL (S q)
  have hr : R q = S q + B w := by
    simp only [R, T, w, LinearMap.comp_apply, subtype_apply, ContinuousLinearMap.coe_coe,
      add_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply]
  obtain ⟨hp, -, hv, hg⟩ := hB w
  have hm : (M.brokenPolyLp 2 k).starProjection (W1p0.valueL (R q)) = q := by
    rw [hr, map_add, map_add, hp]
    simp only [w, map_sub, add_sub_cancel, starProjection_eq_self_iff.mpr q.property]
  obtain ⟨hl, he⟩ := hS q
  refine ⟨hm, ?_, ?_⟩
  · have hw := (norm_sub_le q.val (W1p0.valueL (S q))).trans (add_le_add_right hl _)
    rw [hr, map_add, ← Submodule.norm_coe q]
    refine (norm_add_le_of_le hl (hv.trans (mul_le_mul_of_nonneg_left hw hK))).trans ?_
    rw [← one_add_mul, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · obtain ⟨hgrad, herr⟩ := he q.property _ (inner_le_of_pressure_moments hm)
    have hcorr := hg.trans (mul_le_mul_of_nonneg_left herr (sq_nonneg K))
    rw [← mul_assoc] at hcorr
    have hsum := add_le_add (Real.le_sqrt_of_sq_le hgrad) (Real.le_sqrt_of_sq_le hcorr)
    simp only [Real.sqrt_mul_sq, abs_norm, ← add_mul] at hsum
    refine le_trans ?_ (hsum.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
    rw [hr, Submodule.coe_add, map_add]
    exact norm_add_le _ _

end TauCeti.SimplicialMesh
