/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Green
public import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumericalAnalysis.FiniteElement.Cell

/-!
# Green's formula on a simplicial mesh

Let `M` be a conforming simplicial mesh of `ℝⁿ⁺¹` with open mesh domain `Ω`, and let `w i` be a
vector field that is `C¹` near the closed cell `K_i`, for each cell `i`; the fields of
neighbouring cells need not agree. For `v ∈ W^{1,p}_0(Ω)`, `1 ≤ p < ∞`, summing Green's formula
over the cells gives

`∑_i ∫_{K_i} (div w_i) v = ½ ∑_{(i, a)} ∫_{F_{i,a}} [w]_{i,a} Tr_{i,a} v - ∑_i ∫_{K_i} ⟪w_i, ∇v⟫`
(`TauCeti.SimplicialMesh.sum_setIntegral_trace_fderiv_mul_eq_sub`),

where `(i, a)` runs over the oriented facets, the facet `F_{i,a}` of the cell `i` opposite its
vertex `a`, `Tr_{i,a} v` is the trace on `F_{i,a}` of the restriction of `v` to `K_i`, and the
normal jump `[w]_{i,a} = ⟪w_i - w_j, ν_{i,a}⟫` is taken with the outward unit normal `ν_{i,a}` of
`K_i` and the cell `j` across the facet, and is `0` on a boundary facet. Each interior facet is
seen from both of its cells with the same jump, whence the factor `½`.

Two facts about the traces of `v` make the boundary terms of the cellwise formulas combine:

* on a boundary facet the trace of `v` vanishes
  (`TauCeti.SimplicialMesh.facetTrace_restrictL_eq_zero_of_isBoundaryFacet`);
* on an interior facet the traces from its two cells agree almost everywhere
  (`TauCeti.SimplicialMesh.facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some`).

Both hold for test functions supported in `Ω`, and extend to their closure `W^{1,p}_0(Ω)` because
the traces are continuous. With `w_i = A ∇u_h` for a piecewise polynomial `u_h`, the formula
expresses the Galerkin error of a finite element method through cell and facet residuals.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, (34.10)–(34.11), p. 146.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, §1.4.3, (1.10), p. 13.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {n : ℕ} (M : SimplicialMesh (n + 1)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Zero trace on boundary facets.** On a boundary facet of a mesh, the trace of the restriction
to the cell of a function in `W^{1,p}_0` of the open mesh domain vanishes. -/
theorem facetTrace_restrictL_eq_zero_of_isBoundaryFacet (hp : p ≠ ⊤) {i : Fin M.numCells}
    {a : Fin (n + 2)} (h : M.IsBoundaryFacet i a) {v : W1p volume M.domainOpens p}
    (hv : v ∈ w1p0Submodule volume M.domainOpens p) :
    (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
      (W1p.restrictL (M.cellOpen_le_domainOpens i) v) = 0 :=
  (M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule finrank_euclideanSpace_fin hp a
    (M.cellOpen_le_domainOpens i)
    (by rw [coe_domainOpens, frontier_interior_domain]; exact h.closedInterior_subset_frontier) hv

/-- If the facet of the cell `i` opposite `a` is the facet of the cell `j` opposite `b`, then for a
function in `W^{1,p}_0` of the open mesh domain the traces from the two cells have the same
moments against every weight of the conjugate exponent on the facet. -/
private theorem setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    {i j : Fin M.numCells} {a b : Fin (n + 2)} (h : M.neighborFacet i a = some (j, b))
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : MemLp g p.conjExponent ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell i).faceOpposite a).closedInterior))
    {v : W1p volume M.domainOpens p} (hv : v ∈ w1p0Submodule volume M.domainOpens p) :
    ∫ x in ((M.cell j).faceOpposite b).closedInterior,
        g x * (M.cell j).facetTrace finrank_euclideanSpace_fin hp b
          (W1p.restrictL (M.cellOpen_le_domainOpens j) v) x ∂μHE[n] =
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        g x * (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
          (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] := by
  have hF := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h
  have hg' := hg
  rw [← hF] at hg'
  -- Both sides are continuous in `v`, so it suffices to compare them on test functions.
  have hc (k : Fin M.numCells) (c : Fin (n + 2))
      (hk : MemLp g p.conjExponent ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell k).faceOpposite c).closedInterior)) :
      Continuous fun v : W1p volume M.domainOpens p ↦
        ∫ x in ((M.cell k).faceOpposite c).closedInterior,
          g x * (M.cell k).facetTrace finrank_euclideanSpace_fin hp c
            (W1p.restrictL (M.cellOpen_le_domainOpens k) v) x ∂μHE[n] := by
    simp_rw [mul_comm (g _)]
    exact (((M.cell k).facetTrace finrank_euclideanSpace_fin hp c).comp
      (W1p.restrictL (M.cellOpen_le_domainOpens k))).continuous_integral_apply_mul hk
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq (hc j b hg') (hc i a hg)) (fun φ ↦ ?_) hv
  -- For a test function both traces are the test function itself.
  have htr (k : Fin M.numCells) (c : Fin (n + 2)) :
      (M.cell k).facetTrace finrank_euclideanSpace_fin hp c
          (W1p.restrictL (M.cellOpen_le_domainOpens k) (W1p.ofTestFunctionₗ volume _ p φ)) =ᵐ[
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
          ((M.cell k).faceOpposite c).closedInterior] φ :=
    (M.cell k).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin hp c
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae _ φ)
  simp only [mem_ofPred_eq]
  rw [integral_congr_ae ((htr j b).mono fun x hx ↦ by rw [hx]),
    integral_congr_ae ((htr i a).mono fun x hx ↦ by rw [hx]), hF]

/-- **Equal traces across an interior facet.** If the facet of the cell `i` opposite `a` is the
facet of the cell `j` opposite `b`, then for a function in `W^{1,p}_0` of the open mesh domain the
traces on that facet of its restrictions to the two cells agree almost everywhere. -/
theorem facetTrace_restrictL_ae_eq_of_neighborFacet_eq_some (hp : p ≠ ⊤)
    {i j : Fin M.numCells} {a b : Fin (n + 2)} (h : M.neighborFacet i a = some (j, b))
    {v : W1p volume M.domainOpens p} (hv : v ∈ w1p0Submodule volume M.domainOpens p) :
    ⇑((M.cell j).facetTrace finrank_euclideanSpace_fin hp b
        (W1p.restrictL (M.cellOpen_le_domainOpens j) v)) =ᵐ[
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior]
      (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) v) := by
  have hF := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h
  have : IsFiniteMeasure ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      ((M.cell i).faceOpposite a).closedInterior) :=
    isFiniteMeasure_restrict.2 (Measure.euclideanHausdorffMeasure_lt_top_iff.2
      (((M.cell i).faceOpposite a).hausdorffMeasure_closedInterior_lt_top le_rfl)).ne
  have hj : MemLp ((M.cell j).facetTrace finrank_euclideanSpace_fin hp b
      (W1p.restrictL (M.cellOpen_le_domainOpens j) v)) p
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior) := by
    rw [← hF]
    exact Lp.memLp _
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hj.integrable Fact.out)
    ((Lp.memLp _).integrable Fact.out) fun s hs _ ↦ ?_
  -- Compare the moments against the indicator function of `s`.
  have hind (ν : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
      ∫ x in s, f x ∂ν = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x * f x ∂ν := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hind, hind]
  conv_lhs => rw [← hF]
  exact M.setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some hp h
    (((memLp_top_const (1 : ℝ)).indicator hs.nullMeasurableSet).mono_exponent le_top) hv

variable {w : Fin M.numCells → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}

/-- The facet term of the cell `i` in Green's formula: the flux of `w i` through the facet
opposite `a`, weighted by the trace of `v`. -/
private def facetFlux (hp : p ≠ ⊤) (v : W1p volume M.domainOpens p)
    (k : Fin M.numCells × Fin (n + 2)) (u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ x in ((M.cell k.1).faceOpposite k.2).closedInterior,
    ⟪u x, (M.cell k.1).facetNormal k.2⟫ * (M.cell k.1).facetTrace finrank_euclideanSpace_fin hp
      k.2 (W1p.restrictL (M.cellOpen_le_domainOpens k.1) v) x ∂μHE[n]

/-- Green's formula on the cell `i` for the restriction of `v`, with the facet terms written as
fluxes. -/
private theorem setIntegral_trace_fderiv_mul_eq_sum_facetFlux_sub (hp : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (i : Fin M.numCells)
    (hu : ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 u x) (v : W1p volume M.domainOpens p) :
    ∫ x in (M.cell i).closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ u x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
            W1p.value v x =
      ∑ a, M.facetFlux hp v (i, a) u -
        ∫ x in (M.cell i).closedInterior, ⟪u x, W1p.gradient v x⟫ := by
  have h := (M.cell i).setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub
    finrank_euclideanSpace_fin hp hu (W1p.restrictL (M.cellOpen_le_domainOpens i) v)
  have e₁ : ∫ x in ((M.cell i).cellOpen : Set _),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ u x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
          W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x =
      ∫ x in ((M.cell i).cellOpen : Set _),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ u x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
            W1p.value v x :=
    integral_congr_ae ((W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) v).mono
      fun x hx ↦ by simp only [hx])
  have e₂ : ∫ x in ((M.cell i).cellOpen : Set _),
        ⟪u x, W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x⟫ =
      ∫ x in ((M.cell i).cellOpen : Set _), ⟪u x, W1p.gradient v x⟫ :=
    integral_congr_ae ((W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) v).mono
      fun x hx ↦ by simp only [hx])
  have hcell :
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (M.cell i).closedInterior =
        volume.restrict (M.cell i).cellOpen := by
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      Affine.Simplex.coe_cellOpen]
  rw [hcell] at h ⊢
  rw [e₁, e₂] at h
  exact h

/-- On a boundary facet, every moment of the trace of a function in `W^{1,p}_0` vanishes. -/
private theorem setIntegral_mul_facetTrace_eq_zero (hp : p ≠ ⊤) {i : Fin M.numCells}
    {a : Fin (n + 2)} (h : M.IsBoundaryFacet i a) {v : W1p volume M.domainOpens p}
    (hv : v ∈ w1p0Submodule volume M.domainOpens p) (g : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) :
    ∫ x in ((M.cell i).faceOpposite a).closedInterior, g x *
      (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] = 0 := by
  rw [M.facetTrace_restrictL_eq_zero_of_isBoundaryFacet hp h hv]
  exact (integral_congr_ae ((Lp.coeFn_zero _ _ _).mono fun x hx ↦ by
    rw [hx, Pi.zero_apply, mul_zero])).trans (integral_zero _ _)

/-- Across an interior facet, the fluxes of `w₁` and `w₂` out of the cells on its two sides add up
to the moment of the normal jump `⟪w₁ - w₂, ν⟫` against the trace of `v`. -/
private theorem facetFlux_add_facetFlux (hp : p ≠ ⊤) {i j : Fin M.numCells} {a b : Fin (n + 2)}
    (h : M.neighborFacet i a = some (j, b))
    {w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw₁ : ContinuousOn w₁ (M.cell i).closedInterior)
    (hw₂ : ContinuousOn w₂ (M.cell j).closedInterior) {v : W1p volume M.domainOpens p}
    (hv : v ∈ w1p0Submodule volume M.domainOpens p) :
    M.facetFlux hp v (i, a) w₁ + M.facetFlux hp v (j, b) w₂ =
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        ⟪w₁ x - w₂ x, (M.cell i).facetNormal a⟫ * (M.cell i).facetTrace finrank_euclideanSpace_fin
          hp a (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let _ : p.conjExponent.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hF := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h
  have hc₂ : ContinuousOn (fun x ↦ ⟪w₂ x, -(M.cell i).facetNormal a⟫)
      ((M.cell i).faceOpposite a).closedInterior :=
    (hw₂.inner continuousOn_const).mono (hF ▸
      (M.cell j).closedInterior_faceOpposite_subset_closedInterior b)
  have hc₁ : ContinuousOn (fun x ↦ ⟪w₁ x, (M.cell i).facetNormal a⟫)
      ((M.cell i).faceOpposite a).closedInterior :=
    (hw₁.inner continuousOn_const).mono
      ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a)
  have htr := Lp.memLp ((M.cell i).facetTrace finrank_euclideanSpace_fin hp a
    (W1p.restrictL (M.cellOpen_le_domainOpens i) v))
  -- The flux of `w₂` seen from `j` is the flux of `-w₂` seen from `i`.
  have h₂ : M.facetFlux hp v (j, b) w₂ = ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      ⟪w₂ x, -(M.cell i).facetNormal a⟫ * (M.cell i).facetTrace finrank_euclideanSpace_fin hp
        a (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] := by
    rw [facetFlux, M.facetNormal_eq_neg_of_neighborFacet_eq_some h]
    exact M.setIntegral_mul_facetTrace_eq_of_neighborFacet_eq_some hp h
      (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        hc₂ _) hv
  have hI₁ : Integrable (fun x ↦ ⟪w₁ x, (M.cell i).facetNormal a⟫ *
      (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x)
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior) :=
    (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      hc₁ p.conjExponent).integrable_mul htr
  have hI₂ : Integrable (fun x ↦ ⟪w₂ x, -(M.cell i).facetNormal a⟫ *
      (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x)
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        ((M.cell i).faceOpposite a).closedInterior) :=
    (((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      hc₂ p.conjExponent).integrable_mul htr
  rw [h₂, facetFlux]
  dsimp only
  rw [← integral_add hI₁ hI₂]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [inner_neg_right, inner_sub_left]
  ring

/-- **Green's formula on a simplicial mesh.** Let `w i` be a vector field that is `C¹` at every
point of the closed cell `K_i`, for each cell `i` of a mesh of `ℝⁿ⁺¹`, and let
`v ∈ W^{1,p}_0(Ω)` on the open mesh domain `Ω`, `1 ≤ p < ∞`. Then

`∑_i ∫_{K_i} (div w_i) v = ½ ∑_{i, a} ∫_{F_{i,a}} [w]_{i,a} Tr_{i,a} v - ∑_i ∫_{K_i} ⟪w_i, ∇v⟫`,

where `F_{i,a}` is the facet of `K_i` opposite its vertex `a`, `Tr_{i,a} v` is the trace on it of
the restriction of `v` to `K_i`, and the normal jump `[w]_{i,a} = ⟪w_i - w_j, ν_{i,a}⟫` across
`F_{i,a}`, with `ν_{i,a}` the outward unit normal of `K_i` and `j` the cell across, is `0` on a
boundary facet. -/
theorem sum_setIntegral_trace_fderiv_mul_eq_sub (hp : p ≠ ⊤)
    (hw : ∀ i, ∀ x ∈ (M.cell i).closedInterior, ContDiffAt ℝ 1 (w i) x)
    {v : W1p volume M.domainOpens p} (hv : v ∈ w1p0Submodule volume M.domainOpens p) :
    ∑ i, ∫ x in (M.cell i).closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ (w i) x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
            W1p.value v x =
      1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (M.neighbor i a).elim 0 (fun j ↦ ⟪w i x - w j x, (M.cell i).facetNormal a⟫) *
            (M.cell i).facetTrace finrank_euclideanSpace_fin hp a
              (W1p.restrictL (M.cellOpen_le_domainOpens i) v) x ∂μHE[n] -
        ∑ i, ∫ x in (M.cell i).closedInterior, ⟪w i x, W1p.gradient v x⟫ := by
  have hwc (i : Fin M.numCells) : ContinuousOn (w i) (M.cell i).closedInterior := fun x hx ↦
    (hw i x hx).continuousAt.continuousWithinAt
  -- Each interior facet is seen from its two cells with the same normal jump.
  have hpair (k : Fin M.numCells × Fin (n + 2)) :
      (M.neighborFacet k.1 k.2).elim (M.facetFlux hp v k (w k.1))
          (fun l ↦ (M.facetFlux hp v k (w k.1) + M.facetFlux hp v l (w l.1)) / 2) =
        1 / 2 * ∫ x in ((M.cell k.1).faceOpposite k.2).closedInterior,
          (M.neighbor k.1 k.2).elim 0 (fun j ↦ ⟪w k.1 x - w j x, (M.cell k.1).facetNormal k.2⟫) *
            (M.cell k.1).facetTrace finrank_euclideanSpace_fin hp k.2
              (W1p.restrictL (M.cellOpen_le_domainOpens k.1) v) x ∂μHE[n] := by
    obtain ⟨i, a⟩ := k
    dsimp only
    cases hn : M.neighborFacet i a with
    | none =>
      have hb := M.neighborFacet_eq_none_iff.1 hn
      simp only [Option.elim_none, facetFlux]
      rw [M.setIntegral_mul_facetTrace_eq_zero hp hb hv,
        M.setIntegral_mul_facetTrace_eq_zero hp hb hv, mul_zero]
    | some l =>
      obtain ⟨j, b⟩ := l
      simp only [Option.elim_some, M.neighbor_eq_some_of_neighborFacet_eq_some hn]
      rw [M.facetFlux_add_facetFlux hp hn (hwc i) (hwc j) hv, one_div, inv_mul_eq_div]
  calc ∑ i, ∫ x in (M.cell i).closedInterior,
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (fderiv ℝ (w i) x : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) *
            W1p.value v x
      = ∑ k : Fin M.numCells × Fin (n + 2), M.facetFlux hp v k (w k.1) -
          ∑ i, ∫ x in (M.cell i).closedInterior, ⟪w i x, W1p.gradient v x⟫ := by
        rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          M.setIntegral_trace_fderiv_mul_eq_sum_facetFlux_sub hp i (hw i) v
    _ = _ := by
        rw [← M.sum_elim_neighborFacet_mean, Fintype.sum_prod_type, Finset.mul_sum]
        simp only [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ hpair (i, a)

end TauCeti.SimplicialMesh
