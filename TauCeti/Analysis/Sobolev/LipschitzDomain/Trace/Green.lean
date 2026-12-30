/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Simplex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Simplex
public import TauCeti.Analysis.Sobolev.Trace.Green
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.OuterNormal
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.Perimeter
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Data.ENNReal.Holder
import TauCeti.Geometry.Euclidean.Volume.SurfaceArea
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Green's formula on simplices and Lipschitz domains for Sobolev functions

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

The density argument for the Lipschitz-domain formula
`TauCeti.W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub` adapts the proof of
`Affine.Simplex.setIntegral_trace_fderiv_mul_eq_sum_facetTrace_sub` above, replacing the facet
sum by a single frontier integral. Taking the vector field to be a gradient gives Green's first
identity (`TauCeti.W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_mul_eq`).

For two first-order Sobolev functions with finite conjugate exponents, directional integration
by parts pairs their traces on the frontier of a bounded Lipschitz domain in dimension at least
two, or on the facets of a simplex in every positive dimension. Both formulas follow by density
from the respective divergence theorems.

For a function in `W^{2,p}` and a test in `W^{1,q}` with finite conjugate exponents, integration
by parts on a simplex gives one boundary term per facet. The normal derivative on each facet
is the Sobolev trace of the weak derivative in its outward normal direction. In particular,
the formula applies to a Poisson solution of class `H²` tested against a different polynomial
on each cell, as required for consistency of the symmetric interior penalty method.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, 2021,
  Lemma 4.4 and Theorem 3.10 (traces and Green's formula on Lipschitz domains).
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.3.1.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemma 38.2, pp. 201–202.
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
    simp_rw [hcell]
    refine ((hW.innerLpCLM ℝ (q' := p)).comp W1p.gradient).continuous.congr fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, MemLp.innerLpCLM_apply]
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

open InnerProductSpace Laplacian

namespace TauCeti

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens F}

variable [Nontrivial F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Integration by parts on a bounded Lipschitz domain** in dimension at least two. For a vector
field `w` that is `C¹` at every point of the closure of `Ω` and `v ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,

`∫_Ω (div w) v = ∫_{∂Ω} ⟪w, ν⟫ Tr v dσ - ∫_Ω ⟪w, ∇v⟫`,

where `ν` is the outer normal of `Ω` and `Tr v` the boundary trace of `v`. -/
theorem W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub
    (hn : 2 ≤ finrank ℝ F) (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Ω : Set F)) {w : F → F}
    (hw : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 1 w x)
    (v : W1p volume Ω p) :
    ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x =
      (∫ x in frontier (Ω : Set F), ⟪w x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1]) -
        ∫ x in Ω, ⟪w x, W1p.gradient v x⟫ := by
  have hK := hb.isCompact_closure
  have hm : MeasurableSet (Ω : Set F) := Ω.isOpen.measurableSet
  have hwc : ContinuousOn w (closure Ω) := fun x hx ↦ (hw x hx).continuousAt.continuousWithinAt
  have hD : MemLp (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F)) p.conjExponent
      (volume.restrict Ω) :=
    (continuousOn_trace_fderiv hw).memLp_restrict_of_subset_isCompact hK hm subset_closure _
  have hW : MemLp w p.conjExponent (volume.restrict Ω) :=
    hwc.memLp_restrict_of_subset_isCompact hK hm subset_closure _
  -- Both sides are continuous in `v`, so it is enough to take a test function on the whole space.
  have hcL : Continuous fun v : W1p volume Ω p ↦
      ∫ x in Ω, LinearMap.trace ℝ F (fderiv ℝ w x : F →ₗ[ℝ] F) * W1p.value v x := by
    simp_rw [mul_comm (LinearMap.trace ℝ F _)]
    exact W1p.value.continuous_integral_apply_mul hD
  have hcG : Continuous fun v : W1p volume Ω p ↦ ∫ x in Ω, ⟪w x, W1p.gradient v x⟫ := by
    refine ((hW.innerLpCLM ℝ (q' := p)).comp W1p.gradient).continuous.congr fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, MemLp.innerLpCLM_apply]
  have hcB : Continuous fun v : W1p volume Ω p ↦
      ∫ x in frontier (Ω : Set F), ⟪w x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
    simp_rw [mul_comm ⟪w _, _⟫]
    exact (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb).continuous_integral_apply_mul
      (hΩ.memLp_inner_outerNormal hb hwc _)
  refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain (mu := volume)
    hp hΩ hb).induction_on v (isClosed_eq hcL (hcB.sub hcG)) fun φ ↦ ?_
  have hval := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
  have hgrad := W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
    (le_top : Ω ≤ ⊤) φ
  have hφ : ContDiff ℝ 1 (φ : F → ℝ) := φ.contDiff.of_le (by simp)
  have htr := W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
    φ.continuous.continuousOn hval
  -- For a test function `φ` this is the divergence theorem for the field `φ w`.
  have hdiv := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded hn hb
    (φ := fun x ↦ φ x • w x) fun x hx ↦ hφ.contDiffAt.smul (hw x hx)
  rw [eq_sub_iff_add_eq]
  refine (integral_add (hD.integrable_mul (Lp.memLp _))
    (hW.integrable_inner_of_holderConjugate (Lp.memLp _))).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) (hdiv.trans (integral_congr_ae ?_))
  · filter_upwards [hval, hgrad, ae_restrict_mem hm] with x h₁ h₂ hx
    rw [Pi.mul_apply, h₁, h₂, trace_fderiv_smul (hφ.differentiable one_ne_zero x)
      ((hw x (subset_closure hx)).differentiableAt one_ne_zero), real_inner_comm,
      inner_gradient_left, mul_comm]
  · filter_upwards [htr] with x hx
    rw [hx, real_inner_smul_left, mul_comm]

/-- **Green's first identity on a bounded Lipschitz domain** in dimension at least two. For `U` of
class `C²` at every point of the closure of `Ω` and `v ∈ W^{1,p}(Ω)`, `1 ≤ p < ∞`,

`∫_Ω ⟪∇U, ∇v⟫ + ∫_Ω ΔU v = ∫_{∂Ω} ⟪∇U, ν⟫ Tr v dσ`,

where `ν` is the outer normal of `Ω` and `Tr v` the boundary trace of `v`. -/
theorem W1p.setIntegral_inner_gradient_add_setIntegral_laplacian_mul_eq
    (hn : 2 ≤ finrank ℝ F) (hp : p ≠ ⊤) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : Bornology.IsBounded (Ω : Set F)) {U : F → ℝ}
    (hU : ∀ x ∈ closure (Ω : Set F), ContDiffAt ℝ 2 U x)
    (v : W1p volume Ω p) :
    (∫ x in Ω, ⟪∇ U x, W1p.gradient v x⟫) + ∫ x in Ω, Δ U x * W1p.value v x =
      ∫ x in frontier (Ω : Set F), ⟪∇ U x, outerNormal volume ⊤ Ω x⟫ *
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v x ∂μHE[finrank ℝ F - 1] := by
  simp only [laplacian_eq_trace_fderiv_gradient]
  rw [W1p.setIntegral_trace_fderiv_mul_eq_setIntegral_frontierTrace_sub hn hp hΩ hb
    (fun x hx ↦ (hU x hx).gradient_right (by norm_num)) v, add_sub_cancel]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} (hΩ : (Ω : Set E).IsLipschitzDomain F) (hb : Bornology.IsBounded (Ω : Set E))
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤)

-- Both boundary formulas are continuous pairings agreeing with the divergence integral
-- on smooth restrictions. Only the evaluation of this integral depends on the boundary.
include hΩ hb hp hq in
private theorem integrationByParts_of_divergence [p.HolderConjugate q] (e : E)
    (R : W1p volume Ω p × W1p volume Ω q → ℝ) (hR : Continuous R)
    (u : W1p volume Ω p) (v : W1p volume Ω q)
    (hdiv : ∀ (φ ψ : 𝓓((⊤ : Opens E), ℝ)) (a : W1p volume Ω p) (b : W1p volume Ω q),
      W1p.value a =ᵐ[volume.restrict Ω] φ → W1p.value b =ᵐ[volume.restrict Ω] ψ →
      (∫ x in Ω, LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ (φ y * ψ y) • e) x : E →ₗ[ℝ] E)) = R (a, b)) :
    (∫ x in Ω, W1p.directionalProductIntegrand e u v x) = R (u, v) := by
  let M := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set E)) p q
  let L := fun z : W1p volume Ω p × W1p volume Ω q ↦
    M (W1p.value z.1) (W1p.directionalGradientL e z.2) +
      M (W1p.directionalGradientL e z.1) (W1p.value z.2)
  have hL (z : W1p volume Ω p × W1p volume Ω q) :
      L z = ∫ x in Ω, W1p.directionalProductIntegrand e z.1 z.2 x :=
    W1p.lpPairing_add_lpPairing_eq_integral_directionalProductIntegrand e z.1 z.2
  -- Both functions can be approximated independently by smooth restrictions.
  have hd := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) hp hΩ hb
  have hd' := W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomain
    (mu := volume) hq hΩ hb
  have heq : L = R := by
    refine (hd.prodMap hd').equalizer (by unfold L; fun_prop) hR ?_
    funext ⟨φ, ψ⟩
    simp only [Function.comp_apply, Prod.map_apply, hL]
    have hφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p)
      (le_top : Ω ≤ ⊤) φ
    have hψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
      (le_top : Ω ≤ ⊤) ψ
    refine Eq.trans ?_ (hdiv φ ψ _ _ hφ hψ)
    refine integral_congr_ae ?_
    filter_upwards [hφ, hψ, W1p.gradient_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ,
      W1p.gradient_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := q)
        (le_top : Ω ≤ ⊤) ψ] with x h₁ h₂ h₃ h₄
    have hdφ := φ.contDiff.differentiable (by simp) x
    have hdψ := ψ.contDiff.differentiable (by simp) x
    rw [W1p.directionalProductIntegrand_apply, h₁, h₂, h₃, h₄]
    simp only [inner_gradient_right, conj_trivial]
    rw [trace_fderiv_smul_const (hdφ.fun_mul hdψ), fderiv_fun_mul hdφ hdψ]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_comm]
  exact (hL (u, v)).symm.trans (congrFun heq (u, v))

/-- **Directional integration by parts on a bounded Lipschitz domain** in dimension at least
two. The boundary term pairs the traces of two first-order Sobolev functions with finite
conjugate exponents, weighted by the component of the outer normal in direction `e`. -/
theorem W1p.setIntegral_directionalProductIntegrand_eq_setIntegral_frontierTrace
    (hn : 2 ≤ finrank ℝ E) [p.HolderConjugate q] (e : E)
    (u : W1p volume Ω p) (v : W1p volume Ω q) :
    (∫ x in Ω, W1p.directionalProductIntegrand e u v x) =
      ∫ x in frontier (Ω : Set E), ⟪e, outerNormal volume ⊤ Ω x⟫ *
        (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb u x *
          W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb v x) ∂μHE[finrank ℝ E - 1] := by
  let σ := (μHE[finrank ℝ E - 1] : Measure E).restrict (frontier (Ω : Set E))
  have ha := hΩ.memLp_inner_outerNormal hb (w := fun _ ↦ e) continuousOn_const ∞
  let a := ha.toLp _
  let R := fun z : W1p volume Ω p × W1p volume Ω q ↦
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing σ p q
      (Lp.multiplicationOperator a (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1))
      (W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb z.2)
  have hR (z : W1p volume Ω p × W1p volume Ω q) : R z =
      ∫ x, ⟪e, outerNormal volume ⊤ Ω x⟫ *
        (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1 x *
          W1p.frontierTraceOfIsLipschitzDomain hq hΩ hb z.2 x) ∂σ := by
    unfold R
    rw [ContinuousLinearMap.lpPairing_mul_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae a
      (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb z.1),
      ha.coeFn_toLp] with x hx ha
    rw [hx, ha, smul_eq_mul, mul_assoc]
  refine Eq.trans ?_ (hR (u, v))
  refine integrationByParts_of_divergence hΩ hb hp hq e R (by unfold R; fun_prop) u v ?_
  intro φ ψ _ _ hφ hψ
  -- Apply the divergence theorem to the product times the constant direction.
  have hdiv := hΩ.setIntegral_trace_fderiv_eq_setIntegral_inner_outerNormal_of_isBounded hn hb
    (φ := fun x ↦ (φ x * ψ x) • e)
    (fun _ _ ↦ (((φ.contDiff.mul ψ.contDiff).smul contDiff_const).of_le (by simp)).contDiffAt)
  rw [hR, hdiv]
  refine integral_congr_ae ?_
  filter_upwards [W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
    φ.continuous.continuousOn hφ,
    W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hq hΩ hb
      ψ.continuous.continuousOn hψ] with x hx hy
  rw [hx, hy, real_inner_smul_left, mul_comm]

end TauCeti

namespace Affine.Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} (K : Simplex ℝ E (n + 1)) (hE : finrank ℝ E = n + 1)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (hp : p ≠ ⊤) (hq : q ≠ ⊤)

/-- **Directional integration by parts on a simplex** in every positive dimension. For two
first-order Sobolev functions with finite conjugate exponents, the boundary term pairs their
traces on each facet, weighted by the outward normal component of the direction `e`. -/
theorem setIntegral_directionalProductIntegrand_eq_sum_facetTrace
    [p.HolderConjugate q] (e : E)
    (u : W1p volume K.cellOpen p) (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, W1p.directionalProductIntegrand e u v x) =
      ∑ i, ⟪e, K.facetNormal i⟫ * ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i u x * K.facetTrace hE hq i v x ∂μHE[n] := by
  let := nontrivial_of_finrank_eq_succ hE
  have hΩ : (K.cellOpen : Set E).IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
    rw [coe_cellOpen]
    exact K.isLipschitzDomain_interior_closedInterior hE
  have hb : Bornology.IsBounded (K.cellOpen : Set E) := by
    rw [coe_cellOpen]
    exact K.isBounded_interior_closedInterior
  -- The simplex divergence theorem includes segments, with the two endpoints as facets.
  let R := fun z : W1p volume K.cellOpen p × W1p volume K.cellOpen q ↦
    ∑ i, ⟪e, K.facetNormal i⟫ * (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q
      (K.facetTrace hE hp i z.1) (K.facetTrace hE hq i z.2)
  have hR (z : W1p volume K.cellOpen p × W1p volume K.cellOpen q) : R z =
      ∑ i, ⟪e, K.facetNormal i⟫ * ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i z.1 x * K.facetTrace hE hq i z.2 x ∂μHE[n] := by
    simp only [R, ContinuousLinearMap.lpPairing_mul_eq_integral]
  refine Eq.trans ?_ (hR (u, v))
  refine integrationByParts_of_divergence hΩ hb hp hq e R (by unfold R; fun_prop) u v ?_
  intro φ ψ _ _ hφ hψ
  have hdiv := K.setIntegral_trace_fderiv_eq_sum_setIntegral_inner hE
    (u := fun x ↦ (φ x * ψ x) • e)
    (fun _ _ ↦ (((φ.contDiff.mul ψ.contDiff).smul contDiff_const).of_le (by simp)).contDiffAt)
  simp only [Nat.add_sub_cancel] at hdiv
  rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, ← coe_cellOpen] at hdiv
  rw [hdiv, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [K.facetTrace_ae_eq_of_continuousOn hE hp i φ.continuous.continuousOn hφ,
    K.facetTrace_ae_eq_of_continuousOn hE hq i ψ.continuous.continuousOn hψ] with x hx hy
  rw [hx, hy, real_inner_smul_left, mul_comm]

/-- **Green's first identity on a simplex** in every positive dimension. For finite conjugate
exponents, pairing the weak Laplacian of `u` with `v` and adding the gradient pairing gives
the sum of the pairings of the normal derivative of `u` with the trace of `v` on the facets.
Each normal derivative is taken in the outward direction of its own facet. -/
theorem setIntegral_inner_gradient_add_setIntegral_laplacian_eq_sum_facetTrace
    [p.HolderConjugate q]
    (u : Wkp volume K.cellOpen p 2) (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) +
        (∫ x in K.cellOpen, Wkp.value 0 (Wkp.laplacianL 0 u) x * W1p.value v x) =
      ∑ i, ∫ x in (K.faceOpposite i).closedInterior,
        K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 u) x *
          K.facetTrace hE hq i v x ∂μHE[n] := by
  let b := stdOrthonormalBasis ℝ E
  let D : Fin (finrank ℝ E) → W1p volume K.cellOpen p := fun j ↦ Wkp.lineDerivL (b j) 1 u
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦
    K.setIntegral_directionalProductIntegrand_eq_sum_facetTrace hE hp hq (b j) (D j) v)
  rw [Finset.sum_comm] at h
  refine Eq.trans ?_ (h.trans ?_)
  · -- Sum the product rule pointwise to obtain the gradient and Laplacian terms.
    rw [← integral_finsetSum _ fun j _ ↦ W1p.integrable_directionalProductIntegrand (b j) (D j) v,
      ← integral_add ((Lp.memLp _).integrable_inner_of_holderConjugate (Lp.memLp _))
        ((Lp.memLp _).integrable_mul (Lp.memLp _))]
    simp only [Wkp.laplacianL_eq_sum b, sum_apply, ContinuousLinearMap.comp_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j ↦ Wkp.value_lineDerivL_ae (b j) 1 u,
      Wkp.value_finsetSum_ae 0 Finset.univ fun j ↦ Wkp.lineDerivL (b j) 0 (D j),
      ae_all_iff.2 fun j ↦ Wkp.value_lineDerivL_ae (b j) 0 (D j)] with x hx hy hz
    simp only [W1p.directionalProductIntegrand_apply, Finset.sum_add_distrib]
    rw [← b.sum_inner_mul_inner, hy, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Wkp.value_one, hx, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz, Wkp.firstOrder_zero, real_inner_comm, mul_comm]
  · -- Each facet pairing is linear in the direction, so the basis sum recovers its normal.
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let F := ((ContinuousLinearMap.mul ℝ ℝ).lpPairing _ p q).flip (K.facetTrace hE hq i v)
    let d : E →L[ℝ] W1p volume K.cellOpen p := (Wkp.lineDerivBilinL 1).flip u
    have hd (w : E) : d w = Wkp.lineDerivL w 1 u := by
      have hw := ContinuousLinearMap.flip_apply (Wkp.lineDerivBilinL 1) w u
      rw [Wkp.lineDerivBilinL_apply] at hw
      exact hw
    have ht := congrArg (fun w ↦ F (K.facetTrace hE hp i (d w)))
      (b.sum_repr' (K.facetNormal i))
    simp only [map_sum, map_smul, smul_eq_mul] at ht
    simpa only [D, F, hd, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.mul_apply'] using ht

/-- **Cellwise consistency for Poisson's equation with Sobolev tests.** If `u ∈ W^{2,p}(Ω)`
solves `-Δu = f` distributionally, then the gradient pairing minus the outward flux equals
the load on the open cell for every `W^{1,q}` test, with finite conjugate exponents `p, q`.
Both the normal derivative and the test are traced from inside the cell. -/
theorem setIntegral_cellOpen_inner_gradient_sub_sum_facetTrace_of_poisson
    [p.HolderConjugate q] {Ω : Opens E} (hK : K.cellOpen ≤ Ω)
    (u : Wkp volume Ω p 2) {f : E → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), -∫ x in Ω, Δ (φ : E → ℝ) x * Wkp.value 2 u x =
      ∫ x in Ω, f x * φ x)
    (v : W1p volume K.cellOpen q) :
    (∫ x in K.cellOpen, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, W1p.gradient v x⟫) -
        (∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          K.facetTrace hE hp i (Wkp.lineDerivL (K.facetNormal i) 1 (Wkp.restrictL hK 2 u)) x *
            K.facetTrace hE hq i v x ∂μHE[n]) =
      ∫ x in K.cellOpen, f x * W1p.value v x := by
  -- The trace of the global weak Hessian represents the distributional Laplacian.
  have htr := (Wkp.forall_integral_laplacian_smul_value_eq_iff u hf.neg).1 (by
    intro φ
    simp_rw [← TestFunction.laplacianCLM_apply φ]
    rw [← setIntegral_smul_eq_integral_smul, ← setIntegral_smul_eq_integral_smul (w := -f)]
    simp only [TestFunction.laplacianCLM_apply, smul_eq_mul, Pi.neg_apply, neg_mul,
      integral_neg, mul_comm (φ _)]
    exact neg_eq_iff_eq_neg.mp (hu φ))
  have hΔ : Wkp.value 0 (Wkp.laplacianL 0 (Wkp.restrictL hK 2 u))
      =ᵐ[volume.restrict K.cellOpen] -f := by
    refine (Wkp.value_laplacianL_zero_ae_eq_trace _).trans ?_
    filter_upwards [Wkp.iteratedGradient_restrictL_ae hK 1 u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hK) htr] with x hx hy
    rw [hx, hy]
  have h := K.setIntegral_inner_gradient_add_setIntegral_laplacian_eq_sum_facetTrace
    hE hp hq (Wkp.restrictL hK 2 u) v
  -- Move the load to the left so that the volume terms match Green's identity.
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, sub_eq_add_neg, ← integral_neg]
  refine Eq.trans ?_ h
  congr 1
  · rw [Wkp.firstOrder_one, Wkp.firstOrder_one, Wkp.lowerOrder_restrictL, Wkp.restrictL_one]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hK (Wkp.lowerOrder 1 u)] with x hx
    exact congrArg (fun a ↦ ⟪a, W1p.gradient v x⟫) hx.symm
  · refine integral_congr_ae ?_
    filter_upwards [hΔ] with x hx
    rw [hx, Pi.neg_apply, neg_mul]

/-- **Cellwise consistency for Poisson's equation.** Let `u ∈ W^{2,p}(Ω)` with `1 < p < ∞`
solve `-Δu = f` distributionally on an open set containing the open cell. Then the gradient
pairing minus the outward flux equals the load on the closed cell. A test need only be `C¹`
near the cell and need not vanish on any facet.
The normal derivatives are traces from inside the cell, even when a facet lies on the
boundary of the domain. -/
theorem setIntegral_inner_gradient_sub_sum_facetTrace_of_poisson
    (hp₁ : 1 < p) {Ω : Opens E} (hK : K.cellOpen ≤ Ω) (u : Wkp volume Ω p 2)
    {f : E → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), -∫ x in Ω, Δ (φ : E → ℝ) x * Wkp.value 2 u x =
      ∫ x in Ω, f x * φ x)
    {v : E → ℝ} (hv : ∀ x ∈ K.closedInterior, ContDiffAt ℝ 1 v x) :
    (∫ x in K.closedInterior, ⟪W1p.gradient (Wkp.firstOrder 1 u) x, ∇ v x⟫) -
        (∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          K.facetTrace hE hp i
            (Wkp.lineDerivL (K.facetNormal i) 1 (Wkp.restrictL hK 2 u)) x * v x ∂μHE[n]) =
      ∫ x in K.closedInterior, f x * v x := by
  -- Realize the test in the conjugate Sobolev space on the cell.
  let : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  obtain ⟨U, hU, hKU, hvU⟩ := exists_isOpen_superset_contDiffOn (by simp) hv
  have hsub : (K.cellOpen : Set E) ⊆ K.closedInterior := by
    rw [coe_cellOpen]
    exact interior_subset
  obtain ⟨w, hw, hgw⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := p.conjExponent) hU hvU K.isCompact_closedInterior
    hsub hKU
  have hc : ContinuousOn v (closure (K.cellOpen : Set E)) :=
    hvU.continuousOn.mono ((closure_minimal hsub
      K.isCompact_closedInterior.isClosed).trans hKU)
  have hq := ENNReal.conjExponent_ne_top hp₁
  have h := K.setIntegral_cellOpen_inner_gradient_sub_sum_facetTrace_of_poisson
    hE hp hq hK u hf hu w
  have hcell : (volume : Measure E).restrict K.closedInterior = volume.restrict K.cellOpen := by
    rw [K.convex_closedInterior.restrict_eq_restrict_interior volume, coe_cellOpen]
  simp only [hcell]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hgw] with x hx
      rw [hx]
    · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
      filter_upwards [K.facetTrace_ae_eq_of_continuousOn hE hq i hc hw] with x hx
      rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]

end Affine.Simplex
