/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Geometry.Euclidean.Volume.SurfaceArea
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Green's formula on a simplex for Sobolev functions

Let `K` be a full-dimensional simplex of a real inner product space `F` of dimension `n + 1`, with
closed facets `Fᵢ`, outward unit normals `νᵢ = K.facetNormal i` and normalized surface measure
`μHE[n]`. For a vector field `w` that is `C¹` near the closed simplex and a Sobolev function
`v ∈ W^{1,p}(int K)`, `1 ≤ p < ∞`, Green's formula

`∫_K (div w) v = ∑ᵢ ∫_{Fᵢ} ⟪w, νᵢ⟫ Trᵢ v dHⁿ - ∫_K ⟪w, ∇v⟫`

holds, where `Trᵢ v = K.facetTrace hF hp i v` is the trace of `v` on `Fᵢ`
(`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub`). For `v` smooth up to the
boundary this is the classical Green formula
`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_sub`.
Both sides are continuous in `v`: the cell integrals pair the value and the gradient of `v` with
bounded functions on a set of finite measure, and the facet integrals pair the bounded traces with
bounded functions on facets of finite surface measure. Restrictions of
test functions on the whole space are dense in `W^{1,p}(int K)`, so the formula extends from them.

Green's formula on the cells of a mesh, with the facet terms of neighbouring cells compared, is the
integration by parts behind residual a posteriori error estimates for finite element methods.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, 2021,
  Lemma 4.4 and Theorem 3.10 (traces and Green's formula on Lipschitz domains).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.3.1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace TauCeti
open scoped Distributions ENNReal RealInnerProductSpace Gradient

namespace Affine.Simplex

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ}

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Green's formula on a simplex for the restriction of a test function on the whole space: the
classical formula, with the boundary values of the test function replaced by its traces. -/
private theorem setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub_restrictL_ofTestFunctionₗ
    (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) {w : F → F}
    (hw : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 w x) (φ : 𝓓((⊤ : Opens F), ℝ)) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) *
        W1p.value (W1p.restrictL (le_top : K.cellOpen ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) x =
      ∑ i, (∫ x in (K.faceOpposite i).closedInterior, ⟪w x, K.facetNormal i⟫ *
          K.facetTrace hF hp i
            (W1p.restrictL (le_top : K.cellOpen ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) x
          ∂μHE[n]) -
        ∫ x in K.closedInterior, ⟪w x, W1p.gradient
          (W1p.restrictL (le_top : K.cellOpen ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) x⟫ := by
  let _ := nontrivial_of_finrank_eq_succ hF
  have hcell : (volume : Measure F).restrict K.closedInterior = volume.restrict K.cellOpen := by
    rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, coe_cellOpen]
  have hφ : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 (φ : F → ℝ) x := fun x _ ↦
    (φ.contDiff.of_le (by simp)).contDiffAt
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : K.cellOpen ≤ ⊤) φ
  have hgrad := W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : K.cellOpen ≤ ⊤) φ
  have hGreen := K.setIntegral_trace_fderiv_mul_eq_sum_sub hF hw hφ
  simp only [Nat.add_sub_cancel] at hGreen
  rw [hcell] at hGreen ⊢
  rw [integral_congr_ae (hval.mono fun x hx ↦ by rw [hx]), hGreen,
    integral_congr_ae (hgrad.mono fun x hx ↦ by rw [hx]: ∀ᵐ x ∂volume.restrict K.cellOpen,
      ⟪w x, W1p.gradient _ x⟫ = ⟪w x, ∇ (φ : F → ℝ) x⟫)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [K.facetTrace_ae_eq_of_continuousOn hF hp i φ.continuous.continuousOn hval]
      with x hx
    rw [hx]
  · exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [← inner_gradient_left, real_inner_comm])

/-- The normal component `⟪w, νᵢ⟫` of a vector field `w` continuous on the closed simplex lies in
every `Lᵠ` space on each closed facet, since the facet has finite surface measure. -/
private theorem memLp_inner_facetNormal (K : Simplex ℝ F (n + 1)) (hF : finrank ℝ F = n + 1)
    {w : F → F} (hwc : ContinuousOn w K.closedInterior) (i : Fin (n + 2)) (q : ℝ≥0∞) :
    MemLp (fun x ↦ ⟪w x, K.facetNormal i⟫) q
      ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior) := by
  let _ := nontrivial_of_finrank_eq_succ hF
  -- A closed facet lies in the frontier of the convex cell, of finite surface measure.
  have : IsFiniteMeasure ((μHE[n] : Measure F).restrict (K.faceOpposite i).closedInterior) :=
    ⟨(Measure.le_iff'.1 (K.restrict_euclideanHausdorffMeasure_faceOpposite_le_frontier hF i)
      univ).trans_lt <| by
        rw [Measure.restrict_apply_univ, coe_cellOpen]
        exact K.convex_closedInterior.interior.euclideanHausdorffMeasure_frontier_lt_top
          K.isBounded_interior_closedInterior⟩
  exact ((hwc.inner continuousOn_const).memLp_top_restrict_of_subset_isCompact
    K.isCompact_closedInterior (K.faceOpposite i).isClosed_closedInterior.measurableSet
    (K.closedInterior_faceOpposite_subset_closedInterior i)).mono_exponent le_top

/-- **Green's formula on a simplex for Sobolev functions.** Let `K` be a simplex of dimension
`n + 1` in a real inner product space `F` of dimension `n + 1`, with outward unit facet normals
`νᵢ = K.facetNormal i`, and let `1 ≤ p < ∞`. For a vector field `w` that is `C¹` at every point of
the closed simplex and every `v ∈ W^{1,p}(int K)`,

`∫_K (div w) v = ∑ᵢ ∫_{Fᵢ} ⟪w, νᵢ⟫ Trᵢ v dHⁿ - ∫_K ⟪w, ∇v⟫`,

where `Trᵢ v` is the trace of `v` on the closed facet `Fᵢ` opposite the vertex `i`. -/
theorem setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub (K : Simplex ℝ F (n + 1))
    (hF : finrank ℝ F = n + 1) (hp : p ≠ ⊤) {w : F → F}
    (hw : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 w x) (v : W1p volume K.cellOpen p) :
    ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x =
      ∑ i, (∫ x in (K.faceOpposite i).closedInterior,
          ⟪w x, K.facetNormal i⟫ * K.facetTrace hF hp i v x ∂μHE[n]) -
        ∫ x in K.closedInterior, ⟪w x, W1p.gradient v x⟫ := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let _ := nontrivial_of_finrank_eq_succ hF
  have hK := K.isCompact_closedInterior
  have hcell : (volume : Measure F).restrict K.closedInterior = volume.restrict K.cellOpen := by
    rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, coe_cellOpen]
  have hsub : (K.cellOpen : Set F) ⊆ K.closedInterior := by
    rw [coe_cellOpen]
    exact interior_subset
  have hmeas : MeasurableSet (K.cellOpen : Set F) := K.cellOpen.isOpen.measurableSet
  have hwc : ContinuousOn w K.closedInterior := fun x hx ↦
    (hw x hx).continuousAt.continuousWithinAt
  -- The fixed factors lie in the conjugate exponent space on the cell and on each facet.
  have hD : MemLp (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F)) p.conjExponent
      (volume.restrict K.cellOpen) :=
    (continuousOn_trace_fderiv hw).memLp_restrict_of_subset_isCompact hK hmeas hsub _
  have hW : MemLp w p.conjExponent (volume.restrict K.cellOpen) :=
    hwc.memLp_restrict_of_subset_isCompact hK hmeas hsub _
  -- Both sides are continuous in `v`.
  have hcL : Continuous fun v : W1p volume K.cellOpen p ↦
      ∫ x in K.closedInterior, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x := by
    simp_rw [hcell, mul_comm (LinearMap.trace ℝ F _)]
    exact W1p.value.continuous_integral_apply_mul hD
  have hcG : Continuous fun v : W1p volume K.cellOpen p ↦
      ∫ x in K.closedInterior, ⟪w x, W1p.gradient v x⟫ := by
    let G := (innerSL ℝ).lpPairing (volume.restrict (K.cellOpen : Set F)) p.conjExponent p
      (hW.toLp _)
    refine (G.continuous.comp W1p.gradient.continuous).congr fun v ↦ ?_
    simp only [Function.comp_apply, G, ContinuousLinearMap.lpPairing_eq_integral, hcell]
    refine integral_congr_ae ?_
    filter_upwards [hW.coeFn_toLp] with x hx
    rw [hx, innerSL_apply_apply]
  have hcR : Continuous fun v : W1p volume K.cellOpen p ↦
      ∑ i, (∫ x in (K.faceOpposite i).closedInterior,
          ⟪w x, K.facetNormal i⟫ * K.facetTrace hF hp i v x ∂μHE[n]) -
        ∫ x in K.closedInterior, ⟪w x, W1p.gradient v x⟫ := by
    refine (continuous_finsetSum _ fun i _ ↦ ?_).sub hcG
    simp_rw [mul_comm ⟪w _, K.facetNormal i⟫]
    exact (K.facetTrace hF hp i).continuous_integral_apply_mul
      (K.memLp_inner_facetNormal hF hwc i _)
  -- Restrictions of test functions on the whole space are dense.
  exact (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (E := EuclideanSpace ℝ (Fin n)) (mu := volume) hp
    (by simpa only [coe_cellOpen] using K.isLipschitzDomain_interior_closedInterior hF)
    (by simpa only [coe_cellOpen] using K.isBounded_interior_closedInterior)).induction_on v
    (isClosed_eq hcL hcR)
    (K.setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub_restrictL_ofTestFunctionₗ hF hp hw)

end Affine.Simplex
