/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Field
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Basic

/-!
# Lowest-order Raviart–Thomas fields from facet fluxes

Prescribing the total outward flux on each facet determines a lowest-order
Raviart–Thomas field on a full-dimensional cell. The explicit formula gives
its divergence and a cellwise L² bound. On a mesh, the fields are conforming
exactly when the two outward fluxes on each interior facet cancel.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, §14.1 (Raviart–Thomas degrees of freedom).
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
def raviartThomasOfFlux : (Fin (d + 1) → ℝ) →ₗ[ℝ] (ι → MvPolynomial ι ℝ) :=
  Fintype.linearCombination ℝ fun a ↦
    ((d : ℝ) * K.volume)⁻¹ • (fun l ↦ X l - C (K.points a l))

variable (t : Fin (d + 1) → ℝ)

/-- The explicit formula in terms of the vertices and the cell volume. -/
theorem raviartThomasOfFlux_apply :
    K.raviartThomasOfFlux t = ∑ a, (t a / (d * K.volume)) •
      (fun l ↦ X l - C (K.points a l)) := by
  simp only [raviartThomasOfFlux, Fintype.linearCombination_apply, smul_smul, div_eq_mul_inv]

/-- The flux field belongs to every Raviart–Thomas space, including order zero. -/
@[simp] theorem raviartThomasOfFlux_mem (k : ℕ) :
    K.raviartThomasOfFlux t ∈ raviartThomas ι ℝ k := by
  rw [raviartThomasOfFlux_apply]
  refine Submodule.sum_smul_mem _ _ fun a _ ↦ ?_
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

/-- The outward normal component is constant on the entire affine span of a facet. -/
@[simp] theorem normalComp_raviartThomasOfFlux_of_mem_affineSpan (a : Fin (d + 1))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ affineSpan ℝ (K.points '' {a}ᶜ)) :
    normalComp (K.raviartThomasOfFlux t) (K.facetNormal a) x =
      t a / (K.faceOpposite a).volume := by
  rw [normalComp_eq_inner, polynomialEvalₗ_raviartThomasOfFlux, sum_inner,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · have he := K.inner_points_vsub_facetNormal hx
    rw [vsub_eq_sub] at he
    rw [real_inner_smul_left, ← neg_sub (K.points a), inner_neg_left, he,
      neg_neg, K.volume_eq a]
    field_simp [(K.height_pos a).ne', NeZero.ne (d : ℝ)]
  · intro b _ hb
    have he := K.inner_vsub_facetNormal_eq_zero hx (K.mem_affineSpan_image_iff.mpr hb)
    rw [vsub_eq_sub] at he
    rw [real_inner_smul_left, he, mul_zero]

/-- On each closed facet the normal component is the prescribed flux divided by its volume. -/
@[simp] theorem normalComp_raviartThomasOfFlux (a : Fin (d + 1)) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ (K.faceOpposite a).closedInterior) :
    normalComp (K.raviartThomasOfFlux t) (K.facetNormal a) x =
      t a / (K.faceOpposite a).volume := by
  apply K.normalComp_raviartThomasOfFlux_of_mem_affineSpan
  rw [← range_faceOpposite_points]
  exact (K.faceOpposite a).closedInterior_subset_affineSpan hx

/-- Integrating the outward normal component recovers the prescribed total facet flux. -/
@[simp] theorem integral_normalComp_raviartThomasOfFlux (a : Fin (d + 1)) :
    (∫ x in (K.faceOpposite a).closedInterior,
      normalComp (K.raviartThomasOfFlux t) (K.facetNormal a) x ∂μHE[d - 1]) = t a := by
  calc
    _ = ∫ _ in (K.faceOpposite a).closedInterior, t a / (K.faceOpposite a).volume ∂μHE[d - 1] :=
      setIntegral_congr_fun (K.faceOpposite a).isCompact_closedInterior.measurableSet
        fun _ hx ↦ K.normalComp_raviartThomasOfFlux t a hx
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul,
        ← volume_eq_euclideanHausdorffMeasure_real_closedInterior,
        mul_div_cancel₀ _ (K.faceOpposite a).volume_pos.ne']

/-- On a full-dimensional cell the total facet fluxes determine a lowest-order
Raviart–Thomas field uniquely. -/
theorem raviartThomasOfFlux_eq_iff (hd : Fintype.card ι = d) {v : ι → MvPolynomial ι ℝ}
    (hv : v ∈ raviartThomas ι ℝ 0) :
    K.raviartThomasOfFlux t = v ↔ ∀ a, (∫ x in (K.faceOpposite a).closedInterior,
      normalComp v (K.facetNormal a) x ∂μHE[d - 1]) = t a := by
  constructor
  · rintro rfl
    exact K.integral_normalComp_raviartThomasOfFlux t
  intro h
  rw [← sub_eq_zero]
  apply K.eq_zero_of_raviartThomas_moments (K.affineSpan_eq_top (by simp [hd]))
    (μ := MeasureTheory.volume) (sub_mem (K.raviartThomasOfFlux_mem t 0) hv)
  · intro a r hr
    have hi (u : ι → MvPolynomial ι ℝ) :=
      (K.faceOpposite a).integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        (continuous_normalComp u (K.facetNormal a)).continuousOn
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero
      ((mem_restrictTotalDegree _ _ _).mp hr))]
    simp only [polynomialEvalₗ_apply, eval_C, normalComp_sub]
    rw [integral_mul_const, integral_sub (hi _) (hi _), integral_normalComp_raviartThomasOfFlux,
      h, sub_self, zero_mul]
  · intro w hw
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp (hd.symm ▸ NeZero.pos d)
    exact (Nat.not_lt_zero _ (hw l)).elim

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
    rw [← EuclideanSpace.real_norm_sq_eq
      (WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (K.raviartThomasOfFlux t l) x),
      polynomialEvalₗ_raviartThomasOfFlux]
    calc
      _ ≤ (∑ a, ‖c a‖ * K.cellDiam) ^ 2 := by
        rw [← Finset.sum_mul]
        refine pow_le_pow_left₀ (norm_nonneg _) (norm_sum_smul_le_sum_norm_mul ?_) _
        intro a _
        rw [← dist_eq_norm]
        exact K.dist_le_cellDiam hx (K.point_mem_closedInterior a)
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
@[simp high] theorem raviartThomasOfFlux_mem_rtFamilies_iff (k : ℕ) :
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

end TauCeti.SimplicialMesh
