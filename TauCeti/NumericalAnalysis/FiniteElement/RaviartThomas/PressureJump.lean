/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Flux
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Jumps of cell averages and the Raviart–Thomas divergence

Smoothing a piecewise constant pressure by averaging at vertices requires bounds on
differences of cell averages across facets, including the difference from zero on
the boundary. Testing against lowest-order Raviart–Thomas fields measures these
jumps even for an arbitrary L² pressure, since the divergence is constant on each cell.

We prescribe the *total* outward flux on each facet. On an interior facet the two
prescriptions must be opposite. Weighting each jump by the smaller of the two values
of `|K| / h_K²` gives an estimate independent of cell shapes, also for intervals of
very different lengths. In dimension at least two, shape regularity allows either
cell's own weight. These are the local scales for gradient bounds in a moment-preserving
pressure reconstruction for bounded commuting projections.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, §14.1 (Raviart–Thomas degrees of freedom) and Theorem 23.12
  (bounded commuting projections).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

-- Pair the two oriented contributions. Boundary jumps are taken against zero,
-- so their full square (rather than half) occurs in the pairing.
private theorem sum_jump_sq_le_two_mul_sum (m w : Fin M.numCells → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    let W := fun i a ↦ (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j))
    let J := fun i a ↦ m i - (M.neighbor i a).elim 0 m
    (∑ i, ∑ a, W i a * J i a ^ 2) ≤ 2 * ∑ i, ∑ a, m i * (W i a * J i a) := by
  intro W J
  let T := fun p : Fin M.numCells × Fin (d + 1) ↦ m p.1 * (W p.1 p.2 * J p.1 p.2)
  rw [← Fintype.sum_prod_type' (fun i a ↦ W i a * J i a ^ 2),
    ← Fintype.sum_prod_type' (fun i a ↦ m i * (W i a * J i a)),
    ← M.sum_elim_neighborFacet_mean T, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨i, a⟩ _ ↦ ?_
  dsimp only
  cases h : M.neighborFacet i a with
  | none =>
    simp only [Option.elim_none, T, W, J, neighbor_def, h, Option.map_none, sub_zero]
    nlinarith [mul_nonneg (hw i) (sq_nonneg (m i))]
  | some p =>
    obtain ⟨j, b⟩ := p
    simp only [Option.elim_some, T, W, J, neighbor_def, h, M.neighborFacet_eq_some_symm h,
      Option.map_some, min_comm (w j) (w i)]
    exact le_of_eq (by ring)

variable {k : ℕ} {R : ℝ}
  {q : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}

/-- **Control of pressure jumps on arbitrary meshes.** If the adjoint of the discrete
divergence applied to `q` has norm at most `R`, then the weighted squared jumps of the
cell averages are bounded independently of mesh geometry. An interior facet is counted
twice with the smaller weight, a boundary facet once with exterior value zero. -/
theorem sum_min_mul_sub_setAverage_sq_le
    (hR : ∀ v g, (v, g) ∈ M.rtDivergenceGraph k → ⟪q, g⟫ ≤ R * ‖v‖) :
    let m := fun i ↦ ⨍ x in (M.cell i).closedInterior, q x
    let w := fun i ↦ (M.cell i).volume / (M.cell i).cellDiam ^ 2
    (∑ i, ∑ a, (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j)) *
      (m i - (M.neighbor i a).elim 0 m) ^ 2) ≤ 4 * (((d : ℝ) + 1) / d ^ 2) * R ^ 2 := by
  intro m w
  have hw (i) : 0 < w i := div_pos (M.cell i).volume_pos (sq_pos_of_pos (M.cell i).cellDiam_pos)
  let W := fun i a ↦ (M.neighbor i a).elim (w i) (fun j ↦ min (w i) (w j))
  let J := fun i a ↦ m i - (M.neighbor i a).elim 0 m
  -- Symmetric weights turn the jumps into cancelling fluxes.
  let t := fun i a ↦ W i a * J i a
  let v := fun i ↦ (M.cell i).raviartThomasOfFlux (t i)
  have hv : v ∈ M.rtFamilies k := by
    refine (M.raviartThomasOfFlux_mem_rtFamilies_iff t k).mpr fun i a j b h ↦ ?_
    simp [t, W, J, neighbor_def, h, M.neighborFacet_eq_some_symm h, min_comm (w j) (w i),
      ← mul_neg]
  let S := ∑ i, ∑ a, W i a * J i a ^ 2
  have hl : S ≤ 2 * (R * ‖M.brokenPolyFieldToL2 v‖) := by
    have h := hR _ _ (M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr ⟨hv, rfl⟩)
    rw [M.inner_polyDivergence_raviartThomasOfFlux t] at h
    exact (M.sum_jump_sq_le_two_mul_sum m w (fun i ↦ (hw i).le)).trans
      (mul_le_mul_of_nonneg_left h two_pos.le)
  -- Each facet weight is bounded by the weight of either adjacent cell.
  have hu : ‖M.brokenPolyFieldToL2 v‖ ^ 2 ≤ ((d : ℝ) + 1) / d ^ 2 * S := by
    refine (M.norm_brokenPolyFieldToL2_raviartThomasOfFlux_sq_le t).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
    have hW : 0 ≤ W i a ∧ W i a ≤ w i := by
      unfold W
      cases M.neighbor i a with
      | none => exact ⟨(hw i).le, le_rfl⟩
      | some j => exact ⟨le_min (hw i).le (hw j).le, min_le_left _ _⟩
    rw [div_le_iff₀ (hw i)]
    calc
      t i a ^ 2 = W i a * J i a ^ 2 * W i a := by dsimp only [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW.2 (mul_nonneg hW.1 (sq_nonneg (J i a)))
  by_cases hS : 0 < S
  · apply le_of_mul_le_mul_right _ hS
    calc
      S * S ≤ (2 * (R * ‖M.brokenPolyFieldToL2 v‖)) ^ 2 :=
        (sq S) ▸ pow_le_pow_left₀ hS.le hl 2
      _ = 2 ^ 2 * (R ^ 2 * ‖M.brokenPolyFieldToL2 v‖ ^ 2) := by rw [mul_pow, mul_pow]
      _ ≤ 2 ^ 2 * (R ^ 2 * (((d : ℝ) + 1) / d ^ 2 * S)) := by gcongr
      _ = _ := by ring
  · exact (le_of_not_gt hS).trans (by positivity)

/-- **Cellwise pressure jump estimate.** In dimension at least two on a shape-regular
mesh, each cell can use its own volume and diameter to weight all its jumps.
The bound is uniform in the polynomial order and the mesh size. -/
theorem sum_volume_div_cellDiam_sq_mul_sub_setAverage_sq_le (hd : 2 ≤ d) {σ : ℝ}
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    (hR : ∀ v g, (v, g) ∈ M.rtDivergenceGraph k → ⟪q, g⟫ ≤ R * ‖v‖) :
    let m := fun i ↦ ⨍ x in (M.cell i).closedInterior, q x
    (∑ i, ∑ a, (M.cell i).volume / (M.cell i).cellDiam ^ 2 *
      (m i - (M.neighbor i a).elim 0 m) ^ 2) ≤
        σ ^ 2 * (4 * (((d : ℝ) + 1) / d ^ 2) * R ^ 2) := by
  intro m
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (M.sum_min_mul_sub_setAverage_sq_le hR)
    (sq_nonneg σ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hi := (M.cell i).one_le_of_cellDiam_le_mul_cellInball (hσ i)
  have hself := le_mul_of_one_le_left
    (div_nonneg (M.cell i).volume_pos.le (sq_nonneg (M.cell i).cellDiam))
    (one_le_pow₀ hi (n := 2))
  rw [neighbor_def]
  cases h : M.neighborFacet i a with
  | none => exact hself
  | some p =>
    obtain ⟨j, b⟩ := p
    have hij := M.sharesFacet_iff_exists_neighborFacet_eq_some.mpr ⟨a, b, h⟩
    rw [Option.map_some, Option.elim_some, mul_min_of_nonneg _ _ (sq_nonneg σ)]
    exact le_min hself (hij.volume_div_cellDiam_sq_le hd (hσ j))

end TauCeti.SimplicialMesh
