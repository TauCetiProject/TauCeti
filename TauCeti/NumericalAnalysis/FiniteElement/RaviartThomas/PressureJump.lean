/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Algebra.Order.Chebyshev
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

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

/-- The lowest-order Raviart–Thomas field with prescribed total outward facet fluxes
on a positive-dimensional simplex. Each flux is indexed by the opposite vertex.
In dimension zero the map is zero. -/
def raviartThomasOfFlux : (Fin (d + 1) → ℝ) →ₗ[ℝ] (ι → MvPolynomial ι ℝ) where
  toFun t := ∑ a, (t a / (d * K.volume)) • (fun l ↦ X l - C (K.points a l))
  map_add' t u := by simp [add_div, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by simp [Finset.smul_sum, mul_div_assoc, smul_smul]

variable (t : Fin (d + 1) → ℝ)

/-- The explicit formula in terms of the vertices and the cell volume. -/
theorem raviartThomasOfFlux_apply :
    K.raviartThomasOfFlux t = ∑ a, (t a / (d * K.volume)) •
      (fun l ↦ X l - C (K.points a l)) := (rfl)

/-- The flux field belongs to every Raviart–Thomas space, including order zero. -/
@[simp] theorem raviartThomasOfFlux_mem (k : ℕ) :
    K.raviartThomasOfFlux t ∈ raviartThomas ι ℝ k := by
  rw [raviartThomasOfFlux_apply]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
  have hx : (fun l : ι ↦ X l) ∈ raviartThomas ι ℝ k := by
    simpa [funext (xMul_apply (1 : MvPolynomial ι ℝ))] using
      xMul_mem_raviartThomas_of_totalDegree_le (q := (1 : MvPolynomial ι ℝ)) (k := k) (by simp)
  exact sub_mem hx (polyFieldsTotalDegreeLE_le_raviartThomas k
    (mem_polyFieldsTotalDegreeLE.mpr fun l ↦ by simp))

/-- The value of the flux field is a linear combination of displacements from vertices. -/
theorem polynomialEvalₗ_raviartThomasOfFlux (x : EuclideanSpace ℝ ι) :
    (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (K.raviartThomasOfFlux t l) x) =
      ∑ a, (t a / (d * K.volume)) • (x - K.points a) := by
  apply WithLp.ofLp_injective
  ext l
  simp [raviartThomasOfFlux_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eval]

variable [NeZero d]

/-- The outward normal component is constant on each facet, with the prescribed flux
divided by the facet volume. -/
@[simp] theorem normalComp_raviartThomasOfFlux (a : Fin (d + 1)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ (K.faceOpposite a).closedInterior) :
    normalComp (K.raviartThomasOfFlux t) (K.facetNormal a) x =
      t a / (K.faceOpposite a).volume := by
  have hx' := (K.faceOpposite a).closedInterior_subset_affineSpan hx
  rw [range_faceOpposite_points] at hx'
  rw [normalComp_eq_inner, polynomialEvalₗ_raviartThomasOfFlux, sum_inner,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · have he := K.inner_points_vsub_facetNormal hx'
    rw [vsub_eq_sub] at he
    rw [real_inner_smul_left, ← neg_sub (K.points a), inner_neg_left, he,
      neg_neg, K.volume_eq a]
    field_simp [(K.height_pos a).ne', NeZero.ne (d : ℝ)]
  · intro b _ hb
    have he := K.inner_vsub_facetNormal_eq_zero hx' (K.mem_affineSpan_image_iff.mpr hb)
    rw [vsub_eq_sub] at he
    rw [real_inner_smul_left, he, mul_zero]

/-- The divergence on a full cell is the sum of its outward fluxes divided by its volume. -/
@[simp high] theorem polyDivergence_raviartThomasOfFlux (hd : Fintype.card ι = d) :
    polyDivergence (K.raviartThomasOfFlux t) = C ((∑ a, t a) / K.volume) := by
  rw [raviartThomasOfFlux_apply, map_sum, Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul]
  simp only [polyDivergence_apply, map_sub, pderiv_X_self, pderiv_C, sub_zero,
    Finset.sum_const, Finset.card_univ, hd, nsmul_eq_mul, mul_one, smul_eq_C_mul]
  rw [← map_natCast (C : ℝ →+* MvPolynomial ι ℝ), ← map_mul]
  congr 1
  field_simp [NeZero.ne (d : ℝ)]

omit [NeZero d] in
/-- A cellwise L² bound for flux synthesis. Its constant depends only on the dimension
when the squared fluxes are weighted by diameter squared over volume. -/
theorem integral_sq_raviartThomasOfFlux_le (hd : Fintype.card ι = d) :
    (∫ x in K.closedInterior, ∑ l, (polynomialEvalₗ ι (K.raviartThomasOfFlux t l) x) ^ 2) ≤
      ((d : ℝ) + 1) / d ^ 2 * ∑ a, t a ^ 2 / (K.volume / K.cellDiam ^ 2) := by
  let c := fun a ↦ t a / (d * K.volume)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C :=
    ((d : ℝ) + 1) * ∑ a, (‖c a‖ * K.cellDiam) ^ 2)
    K.isCompact_closedInterior.measure_lt_top ?_).trans ?_
  · intro x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have he := PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ)
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (K.raviartThomasOfFlux t l) x)
    simp only [Real.norm_eq_abs, sq_abs] at he
    rw [← he, polynomialEvalₗ_raviartThomasOfFlux]
    calc
      _ ≤ (∑ a, ‖c a‖ * K.cellDiam) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_smul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (K.dist_le_cellDiam hx (K.point_mem_closedInterior a))
          (norm_nonneg _)
      _ ≤ _ := by
        simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun a ↦ ‖c a‖ * K.cellDiam))
  · rw [← K.volume_eq_volume_real_closedInterior (by simp [hd]), mul_assoc, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    dsimp only [c]
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow]
    apply le_of_eq
    field_simp

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "μ" => volume.restrict (M.domainOpens : Set E)

variable (t : Fin M.numCells → Fin (d + 1) → ℝ)

/-- Flux synthesis is conforming exactly when the outward fluxes on the two sides
of each interior facet cancel. Boundary fluxes are free. -/
theorem raviartThomasOfFlux_mem_rtFamilies_iff (k : ℕ) :
    (fun i ↦ (M.cell i).raviartThomasOfFlux (t i)) ∈ M.rtFamilies k ↔
      ∀ i a j b, M.neighborFacet i a = some (j, b) → t j b = -t i a := by
  have he {i j : Fin M.numCells} {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b))
      {x : E} (hx : x ∈ ((M.cell i).faceOpposite a).closedInterior) :
      normalComp ((M.cell i).raviartThomasOfFlux (t i)) ((M.cell i).facetNormal a) x =
        normalComp ((M.cell j).raviartThomasOfFlux (t j)) ((M.cell i).facetNormal a) x ↔
        t j b = -t i a := by
    have hf := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h
    have hv := M.volume_faceOpposite_eq_of_neighborFacet_eq_some h
    have hn := neg_eq_iff_eq_neg.mpr (M.facetNormal_eq_neg_of_neighborFacet_eq_some h)
    rw [(M.cell i).normalComp_raviartThomasOfFlux _ _ hx, ← hn, normalComp_neg_dir,
      (M.cell j).normalComp_raviartThomasOfFlux _ b (hf.symm ▸ hx), hv, ← neg_div,
      div_left_inj₀ ((M.cell i).faceOpposite a).volume_pos.ne']
    rw [← neg_eq_iff_eq_neg, eq_comm]
  rw [mem_rtFamilies]
  constructor
  · rintro ⟨-, ht⟩ i a j b h
    obtain ⟨x, hx⟩ := ((M.cell i).faceOpposite a).nonempty_closedInterior
    exact (he h hx).mp (ht i a j (M.neighbor_eq_some_of_neighborFacet_eq_some h) hx)
  · refine fun ht ↦ ⟨fun i ↦ (M.cell i).raviartThomasOfFlux_mem _ k, ?_⟩
    intro i a j hj x hx
    rw [neighbor_def, Option.map_eq_some_iff] at hj
    obtain ⟨⟨j, b⟩, h, rfl⟩ := hj
    exact (he h hx).mpr (ht _ _ _ _ h)

/-- Pairing a pressure with the divergence of a field synthesized from facet fluxes
uses only its cell averages. -/
theorem inner_polyDivergence_raviartThomasOfFlux (q : Lp ℝ 2 μ) :
    ⟪q, M.brokenPolyToLp 2 (fun i ↦ polyDivergence ((M.cell i).raviartThomasOfFlux (t i)))⟫ =
      ∑ i, ∑ a, (⨍ x in (M.cell i).closedInterior, q x) * t i a := by
  rw [M.inner_eq_sum_setIntegral_mul (fun _ ↦ .rfl) (M.coeFn_brokenPolyToLp 2 _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Affine.Simplex.polyDivergence_raviartThomasOfFlux _ _ (Fintype.card_fin d),
    polynomialEvalₗ_apply, eval_C]
  rw [integral_mul_const, ← measure_smul_setAverage _
    (M.cell i).isCompact_closedInterior.measure_lt_top.ne, smul_eq_mul,
    ← (M.cell i).volume_eq_volume_real_closedInterior (by simp), ← Finset.mul_sum]
  field_simp

/-- The assembled field has a squared L² bound in terms of its prescribed fluxes.
The bound holds even before imposing normal continuity. -/
theorem norm_brokenPolyFieldToL2_raviartThomasOfFlux_sq_le :
    ‖M.brokenPolyFieldToL2 (fun i ↦ (M.cell i).raviartThomasOfFlux (t i))‖ ^ 2 ≤
      ((d : ℝ) + 1) / d ^ 2 * ∑ i, ∑ a,
        t i a ^ 2 / ((M.cell i).volume / (M.cell i).cellDiam ^ 2) := by
  rw [M.norm_brokenPolyFieldToL2_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    (M.cell i).integral_sq_raviartThomasOfFlux_le _ (Fintype.card_fin d)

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
