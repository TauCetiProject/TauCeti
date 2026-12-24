/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial

/-!
# Facet errors of broken polynomial approximations

Cellwise approximation estimates control the trace and the outward normal derivative
on each side of a facet separately. The symmetric interior penalty method instead uses
jumps of values and averages of normal derivatives, counting each facet once.

For matching value traces with zero boundary data, `jumpForm_le_sum_trace_error`
bounds the jump penalty by twice the sum of the inverse-diameter weighted trace errors.
For opposite outward fluxes, `sum_avgNormalDeriv_error_le` bounds the diameter-weighted
error of the averages by the corresponding one-sided errors. All errors are squared
surface L² errors. The trace data need only agree almost everywhere on shared facets.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.15) and Theorem 38.10, pp. 205–206.
-/

public section

open MeasureTheory MvPolynomial

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "F" => Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ
local notation "face(" i ", " a ")" =>
  Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a)
local notation "μF(" i ", " a ")" => Measure.restrict (μHE[d - 1] : Measure 𝔼) face(i, a)

/-- To bound a sum of facet integrals by a sum of local contributions, it suffices
to dominate the integrand by the local contribution on the boundary and by the
mean of the two local contributions on the interior. -/
theorem sum_setIntegral_le_of_neighborFacet {f g : F}
    (hf : ∀ i a, Integrable (f i a) μF(i, a))
    (hg : ∀ i a, Integrable (g i a) μF(i, a))
    (hb : ∀ i a, M.IsBoundaryFacet i a → f i a ≤ᵐ[μF(i, a)] g i a)
    (hi : ∀ i a j b, M.neighborFacet i a = some (j, b) →
      ∀ᵐ x ∂μF(i, a), 2 * f i a x ≤ g i a x + g j b x) :
    ∑ i, ∑ a, ∫ x in face(i, a), f i a x ∂μHE[d - 1] ≤
      ∑ i, ∑ a, ∫ x in face(i, a), g i a x ∂μHE[d - 1] := by
  -- Moving half the local contribution to the other side preserves the total.
  let T := fun (p : Fin M.numCells × Fin (d + 1)) ↦
    (∫ x in face(p.1, p.2), g p.1 p.2 x ∂μHE[d - 1]) / 2
  have h := M.sum_elim_neighborFacet_comm fun p _ ↦ T p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [← sub_nonpos, ← sub_eq_zero.mpr h.symm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  cases hn : M.neighborFacet i a with
  | none =>
    simpa only [Option.elim_none, sub_zero, sub_nonpos] using
      integral_mono_ae (hf i a) (hg i a) (hb i a (M.neighborFacet_eq_none_iff.mp hn))
  | some q =>
    obtain ⟨j, b⟩ := q
    have he := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn
    have hj := hg j b
    rw [he] at hj
    have hle := integral_mono_ae ((hf i a).const_mul 2) ((hg i a).add hj) (hi i a j b hn)
    rw [integral_const_mul, integral_add' (hg i a) hj] at hle
    simp only [Option.elim_some, T, he]
    linarith only [hle]

/-- If the target traces agree across each interior facet and vanish on the boundary,
the jump penalty of any broken polynomial is at most twice the sum of its one-sided
squared trace errors weighted by the inverse facet diameters. -/
theorem jumpForm_le_sum_trace_error {τ : F} (v : M.CellPolynomials)
    (hτ : ∀ i a, MemLp (τ i a) 2 μF(i, a))
    (hb : ∀ i a, M.IsBoundaryFacet i a → τ i a =ᵐ[μF(i, a)] 0)
    (hi : ∀ i a j b, M.neighborFacet i a = some (j, b) →
      τ i a =ᵐ[μF(i, a)] τ j b) :
    M.jumpForm v v ≤ 2 * ∑ i, ∑ a, ((M.cell i).faceOpposite a).cellDiam⁻¹ *
      ∫ x in face(i, a), (τ i a x - polynomialEvalₗ _ (v i) x) ^ 2 ∂μHE[d - 1] := by
  rw [jumpForm_apply]
  simp only [Affine.Simplex.polynomialL2_apply, ← sq, Finset.mul_sum, ← integral_const_mul]
  apply M.sum_setIntegral_le_of_neighborFacet
  · exact fun i a ↦ (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
      _ 2).integrable_sq.const_mul _
  · exact fun i a ↦ (((hτ i a).sub
      (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
        _ 2)).integrable_sq.const_mul _).const_mul _
  · intro i a h
    filter_upwards [hb i a h] with x hx
    simp only [M.jumpPoly_of_isBoundaryFacet v h, M.faceWeight_of_isBoundaryFacet h,
      hx, Pi.zero_apply, zero_sub, neg_sq, one_div]
    exact le_mul_of_one_le_left
      (mul_nonneg (inv_nonneg.mpr ((M.cell i).faceOpposite a).cellDiam_nonneg) (sq_nonneg _))
      (by norm_num)
  · intro i a j b h
    have hn := M.neighbor_eq_some_of_neighborFacet_eq_some h
    filter_upwards [hi i a j b h] with x hx
    simp only [M.jumpPoly_of_neighbor_eq_some v hn, M.faceWeight_of_neighbor_eq_some hn,
      map_sub, Pi.sub_apply, Affine.Simplex.cellDiam_def,
      M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h, hx, div_eq_mul_inv]
    linear_combination (Metric.diam face(i, a))⁻¹ *
      sq_nonneg (2 * τ j b x - polynomialEvalₗ _ (v i) x - polynomialEvalₗ _ (v j) x)

/-- For target fluxes with opposite signs on the two sides of each interior facet,
the squared error of the averaged normal derivative, weighted by facet diameter,
is bounded by the sum of the weighted one-sided squared errors. Boundary fluxes
are unrestricted. -/
theorem sum_avgNormalDeriv_error_le {τ : F} (v : M.CellPolynomials)
    (hτ : ∀ i a, MemLp (τ i a) 2 μF(i, a))
    (hi : ∀ i a j b, M.neighborFacet i a = some (j, b) →
      τ i a =ᵐ[μF(i, a)] -τ j b) :
    ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
      ∫ x in face(i, a), (τ i a x - polynomialEvalₗ _ (M.avgNormalDeriv i a v) x) ^ 2
        ∂μHE[d - 1] ≤
    ∑ i, ∑ a, ((M.cell i).faceOpposite a).cellDiam *
      ∫ x in face(i, a),
        (τ i a x - normalComp (polyGradient (v i)) ((M.cell i).facetNormal a) x) ^ 2
        ∂μHE[d - 1] := by
  simp only [← Affine.Simplex.polynomialEvalₗ_normalDerivPoly, ← integral_const_mul]
  apply M.sum_setIntegral_le_of_neighborFacet
  case hf | hg =>
    exact fun i a ↦ ((hτ i a).sub
      (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
        _ 2)).integrable_sq.const_mul _
  · intro i a h
    rw [M.avgNormalDeriv_of_isBoundaryFacet v h, M.faceWeight_of_isBoundaryFacet h, one_mul]
  · intro i a j b h
    have hn := M.neighbor_eq_some_of_neighborFacet_eq_some h
    filter_upwards [hi i a j b h] with x hx
    simp only [M.avgNormalDeriv_of_neighbor_eq_some v hn, M.faceWeight_of_neighbor_eq_some hn,
      M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, map_smul, map_add, map_neg,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, hx, Pi.neg_apply, Affine.Simplex.cellDiam_def,
      M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]
    let p := fun l ↦ polynomialEvalₗ _ ((M.cell i).normalDerivPoly a (v l)) x
    linear_combination Metric.diam face(i, a) / 2 * sq_nonneg (p i - p j) +
      Metric.diam face(i, a) * sq_nonneg (τ j b x + (p i + p j) / 2)

end TauCeti.SimplicialMesh
