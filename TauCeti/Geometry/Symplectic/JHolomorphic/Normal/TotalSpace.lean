/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.ProductModel
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The normal model structure on the total space of a line bundle

Let `V` be a line bundle with model fibre `ℂ` over a Riemann surface `M`, a complex manifold
modelled on `ℂ`, let `A` be a finite bundle atlas of `V`, and let `D` be a real Cauchy–Riemann
operator on `V`. In chart `i` of `A`, with holomorphic coordinate `z`, a section `s` reads as
`sᵢ = A.coord i s` and `D s` as `∂bar sᵢ + Zᵢ sᵢ`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
The zeroth-order term takes values in the `(0,1)`-forms, `Zᵢ v ξ = conj ξ * Zᵢ v 1`
(`TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_apply_eq_conj_mul`), so with the coefficients
`ν i`, `μ i` of `Zᵢ v 1 = ν i z * v + μ i z * conj v` the operator reads
`∂bar sᵢ + ν i sᵢ + μ i conj sᵢ`, the form of the normal operator of an embedded curve in a
holomorphic chart and a frame of its normal line. Such coefficients exist and can be taken smooth
on all of `ℂ` (`TauCeti.FiniteBundleAtlas.exists_contDiff_chartZeroOrder_apply_one_eq`).

Taubes's limits of Seiberg–Witten solutions concentrating along an embedded pseudoholomorphic curve
`C` are pseudoholomorphic cycles in the total space of the normal line `N_C`, for the normal model
structure `J_N` assembled from the model structures `TauCeti.normalModelStructure (ν i) (μ i)` of
the charts (`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure`). This file provides that
atlas for every line bundle with model fibre `ℂ` and real Cauchy–Riemann operator, and identifies
the `J_N`-holomorphic graphs with the solutions of `D`.

* **Bundle charts.** `A.totalSpaceChart i (z, w)` is the point with fibre coordinate `w`, in the
  trivialization of chart `i`, over the point with coordinate `z` in chart `i`. Over the chart image
  it is the inverse of a chart of the total space
  (`TauCeti.FiniteBundleAtlas.totalSpaceChart_eq_chartAt_symm`), hence a local diffeomorphism
  (`TauCeti.FiniteBundleAtlas.isLocalDiffeomorphAt_totalSpaceChart`). For this the total space is
  charted over the product `ℂ × ℂ` (`FiberBundle.chartedSpaceProd`).
* **Changes of chart.** Two bundle charts differ by `(z', w') ↦ (τ z', g z' * w')`, where the
  chart transition `τ` is holomorphic (`TauCeti.FiniteBundleAtlas.hasDerivAt_transition`) and `g`
  is the coordinate change of `V`, multiplication by a complex number
  (`TauCeti.FiniteBundleAtlas.coordChangeL_apply_eq_mul`). The change of chart of the zeroth-order
  term (`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`),
  evaluated at `1` and split into its complex linear and antilinear parts in the fibre, is the
  transformation law `g ν_j - ∂bar g = conj τ' (ν_i ∘ τ) g`, `g μ_j = conj τ' (μ_i ∘ τ) conj g` of
  `TauCeti.IsNormalModelAtlas`, once written for the inverse coordinate change. So the bundle charts
  with these coefficients form a normal model atlas
  (`TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`).
* **Holomorphic graphs.** The graph `y ↦ (y, s y)` of a `C¹` section is `J_N`-holomorphic at `x`
  exactly when `D s` vanishes at `x`
  (`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_section_iff`), and it is a `J_N`-holomorphic
  curve exactly when `D s = 0`
  (`TauCeti.FiniteBundleAtlas.isPseudoholomorphic_section_iff`). In a bundle chart this is
  `TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_graph_iff` together with the chart formula of
  `D` (`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_totalSpaceChart_coord_iff`).

Applied to the normal line of an embedded curve, presented with model fibre `ℂ`, and its normal
operator `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`, this identifies a component of a
limiting `J_N`-cycle that is the graph of a section with a solution of the normal operator, as in
Taubes's analysis of curves of multiplicity one. That presentation of the normal line is not
constructed here.

## Main definitions

* `TauCeti.FiniteBundleAtlas.totalSpaceChart`: the bundle charts of the total space of a line
  bundle with model fibre `ℂ`.

## Main results

* `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`: the bundle charts, with the
  coefficients of `D`, are a normal model atlas.
* `TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_section_iff`,
  `TauCeti.FiniteBundleAtlas.isPseudoholomorphic_section_iff`: holomorphic graphs are the solutions
  of `D`.
* `TauCeti.FiniteBundleAtlas.exists_isNormalModelAtlas_totalSpaceChart`: for a smooth operator,
  smooth coefficients, the atlas and the graph criterion together.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Appendix C.1 (real Cauchy–Riemann operators in local
  coordinates and frames).
-/

public section

noncomputable section

open Bundle Set Filter Complex ComplexConjugate
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

/-! ### The bundle charts of the total space -/

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)

/-- The `i`th **bundle chart** of the total space of a line bundle `V` with model fibre `ℂ`:
`(z, w)` is the point with fibre coordinate `w`, in the trivialization of chart `i`, over the
point with coordinate `z` in chart `i`. -/
def totalSpaceChart (i : Fin A.n) (p : ℂ × ℂ) : TotalSpace ℂ V :=
  ⟨(A.chart i).symm p.1, (A.triv i).symm ((A.chart i).symm p.1) p.2⟩

theorem totalSpaceChart_def (i : Fin A.n) (p : ℂ × ℂ) :
    A.totalSpaceChart i p = ⟨(A.chart i).symm p.1, (A.triv i).symm ((A.chart i).symm p.1) p.2⟩ :=
  (rfl)

@[simp]
theorem totalSpaceChart_proj (i : Fin A.n) (p : ℂ × ℂ) :
    (A.totalSpaceChart i p).proj = (A.chart i).symm p.1 :=
  (rfl)

/-- Over the chart image, the trivialization of chart `i` reads the point `A.totalSpaceChart i p`
as `p.2`. -/
theorem triv_totalSpaceChart {i : Fin A.n} {p : ℂ × ℂ} (hp : p.1 ∈ A.image i) :
    A.triv i (A.totalSpaceChart i p) = ((A.chart i).symm p.1, p.2) :=
  (A.triv i).apply_mk_symm (A.dom_subset_baseSet i (A.symm_mem_dom hp)) p.2

/-- Over the chart image, the bundle chart `i` is the inverse of the chart of the total space at
the zero vector over the centre of chart `i`. -/
theorem totalSpaceChart_eq_chartAt_symm {i : Fin A.n} {p : ℂ × ℂ} (hp : p.1 ∈ A.image i) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    A.totalSpaceChart i p =
      (chartAt (ℂ × ℂ) (⟨A.center i, 0⟩ : TotalSpace ℂ V)).symm p := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hp)
  -- `FiberBundle.chartedSpaceProd` is `FiberBundle.chartedSpace`, whose charts Mathlib describes
  -- with the model `ModelProd ℂ ℂ`.
  change _ = (chartAt (ModelProd ℂ ℂ) (⟨A.center i, 0⟩ : TotalSpace ℂ V)).symm p
  rw [FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply]
  exact (A.triv i).mk_symm hb p.2

/-- The point `p` lies in the target of the chart of the total space at the zero vector over the
centre of chart `i` when `p.1` lies in the chart image. -/
theorem mem_chartAt_target_of_mem_image {i : Fin A.n} {p : ℂ × ℂ} (hp : p.1 ∈ A.image i) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    p ∈ (chartAt (ℂ × ℂ) (⟨A.center i, 0⟩ : TotalSpace ℂ V)).target := by
  have hs := A.image_subset_target_inter_preimage_baseSet i hp
  -- As in `TauCeti.FiniteBundleAtlas.totalSpaceChart_eq_chartAt_symm`, read the chart with the
  -- model `ModelProd ℂ ℂ` of `FiberBundle.chartedSpace`.
  change p ∈ (chartAt (ModelProd ℂ ℂ) (⟨A.center i, 0⟩ : TotalSpace ℂ V)).target
  rw [FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.refl_target, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
    Trivialization.target_eq]
  exact ⟨hs.1, hs.2⟩

/-- Over the domain of chart `i`, the bundle chart `i` carries the chart coordinate of the base
point and the fibre coordinate in the trivialization of chart `i` of a point back to that point. -/
theorem totalSpaceChart_chart_triv {i : Fin A.n} {y : TotalSpace ℂ V} (hy : y.proj ∈ A.dom i) :
    A.totalSpaceChart i (A.chart i y.proj, (A.triv i y).2) = y := by
  have hb := A.dom_subset_baseSet i hy
  have hy' : (A.triv i y).1 = y.proj := (A.triv i).coe_fst' hb
  rw [totalSpaceChart_def, (A.chart i).left_inv (A.dom_subset_chart_source i hy),
    (A.triv i).mk_symm hb, ← hy']
  exact (A.triv i).symm_apply_apply ((A.triv i).mem_source.2 hb)

/-- Over the domain of chart `i`, the bundle chart `i` carries the reading of a section in chart `i`
back to the section. -/
theorem totalSpaceChart_chart_coord {s : Π x, V x} {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    A.totalSpaceChart i (A.chart i x, A.coord i s (A.chart i x)) = ⟨x, s x⟩ := by
  rw [A.coord_chart s hx]
  exact A.totalSpaceChart_chart_triv (y := ⟨x, s x⟩) hx

omit [∀ x, AddCommGroup (V x)] in
/-- The inverse of chart `j` carries the overlap of charts `i` and `j` into the base sets of the
trivializations of both charts. -/
theorem symm_mem_baseSet_inter_of_mem_overlap {i j : Fin A.n} {y : ℂ} (hy : y ∈ A.overlap i j) :
    (A.chart j).symm y ∈ (A.triv i).baseSet ∩ (A.triv j).baseSet :=
  ⟨A.dom_subset_baseSet i (A.symm_mem_dom_of_mem_overlap hy).1,
    A.dom_subset_baseSet j (A.symm_mem_dom_of_mem_overlap hy).2⟩

end Chart

/-! ### Riemann surfaces and their line bundles -/

section Transition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)
  [IsManifold 𝓘(ℂ, ℂ) ∞ M]

omit [∀ x, AddCommGroup (V x)] in
/-- **The chart transitions are holomorphic.** -/
theorem hasDerivAt_transition {i j : Fin A.n} {z : ℂ} (hz : z ∈ A.overlap i j) :
    HasDerivAt (A.transition i j) (deriv (A.transition i j) z) z := by
  have hcd := contDiffOn_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ∞) (A.center i) (A.center j)
  have heq : extChartAt 𝓘(ℂ, ℂ) (A.center i) ∘ (extChartAt 𝓘(ℂ, ℂ) (A.center j)).symm =
      A.transition i j := by
    rw [transition_eq_symm_trans]
    ext y
    simp
  rw [heq] at hcd
  have hsub : A.overlap i j ⊆
      ((extChartAt 𝓘(ℂ, ℂ) (A.center j)).symm ≫ extChartAt 𝓘(ℂ, ℂ) (A.center i)).source := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := A.mem_overlap.1 hy
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff,
      mem_preimage, extChartAt_target, modelWithCornersSelf_coe, range_id, inter_univ,
      modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq, extChartAt_coe_symm,
      Function.comp_apply, extChartAt_source]
    refine ⟨(A.chart j).map_source (A.dom_subset_chart_source j hx.2), ?_⟩
    rw [(A.chart j).left_inv (A.dom_subset_chart_source j hx.2)]
    exact A.dom_subset_chart_source i hx.1
  have hd := hcd.contDiffAt (mem_of_superset ((A.isOpen_overlap i j).mem_nhds hz) hsub)
  exact (hd.differentiableAt (by simp)).hasDerivAt

end Transition

section CoordChange

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]

/-- The coordinate change between two trivializations of a line bundle with model fibre `ℂ` is
multiplication by its value at `1`. -/
theorem coordChangeL_apply_eq_mul {i j : Fin A.n} {x : M}
    (hx : x ∈ (A.triv i).baseSet ∩ (A.triv j).baseSet) (v : ℂ) :
    (A.triv i).coordChangeL ℝ (A.triv j) x v = (A.triv i).coordChangeL ℝ (A.triv j) x 1 * v := by
  -- The real and complex coordinate changes are the same map, and the complex one is scalar.
  have h (w : ℂ) := (A.triv i).coordChangeL_apply (R := ℂ) (A.triv j) hx w
  have hs := (A.triv i).apply_coordChangeL_eq_scalarCoordChange_mul (A.triv j)
    (ContinuousLinearEquiv.refl ℂ ℂ) (ContinuousLinearEquiv.refl ℂ ℂ) x v
  rw [Trivialization.scalarCoordChange_def] at hs
  rw [Trivialization.coordChangeL_apply _ _ hx, Trivialization.coordChangeL_apply _ _ hx, ← h, ← h]
  simpa using hs

/-- The coordinate changes of a line bundle in the two directions are inverse to each other. -/
theorem coordChangeL_one_mul_coordChangeL_one {i j : Fin A.n} {x : M}
    (hx : x ∈ (A.triv i).baseSet ∩ (A.triv j).baseSet) :
    (A.triv j).coordChangeL ℝ (A.triv i) x 1 * (A.triv i).coordChangeL ℝ (A.triv j) x 1 = 1 := by
  rw [← A.coordChangeL_apply_eq_mul ⟨hx.2, hx.1⟩, ← Trivialization.symm_coordChangeL _ _ hx,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Change of bundle chart.** On the overlap of charts `i` and `j`, the bundle chart `j` is the
bundle chart `i` composed with `(z, w) ↦ (τ z, g z * w)`, for the chart transition `τ` from chart
`j` to chart `i` and the coordinate change `g` from the trivialization of chart `j` to that of
chart `i`, read in chart `j`. -/
theorem totalSpaceChart_transition_mul {i j : Fin A.n} {p : ℂ × ℂ} (hp : p.1 ∈ A.overlap i j) :
    A.totalSpaceChart i (A.transition i j p.1,
        (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm p.1) 1 * p.2) =
      A.totalSpaceChart j p := by
  have hx := A.symm_mem_baseSet_inter_of_mem_overlap hp
  have hsymm : (A.chart i).symm (A.transition i j p.1) = (A.chart j).symm p.1 := by
    rw [transition_eq_symm_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (A.chart i).left_inv (A.dom_subset_chart_source i (A.symm_mem_dom_of_mem_overlap hp).1)]
  rw [totalSpaceChart_def, totalSpaceChart_def, hsymm, ← A.coordChangeL_apply_eq_mul ⟨hx.2, hx.1⟩,
    (A.triv j).coordChangeL_apply (R := ℝ) (A.triv i) ⟨hx.2, hx.1⟩,
    (A.triv i).symm_apply_apply_mk hx.1]

end CoordChange

section Smooth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)
  [IsManifold 𝓘(ℂ, ℂ) ∞ M] [∀ x, Module ℝ (V x)] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]

/-- The bundle charts are local diffeomorphisms over the chart images. -/
theorem isLocalDiffeomorphAt_totalSpaceChart {i : Fin A.n} {p : ℂ × ℂ} (hp : p.1 ∈ A.image i) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (A.totalSpaceChart i) p := by
  let _ := FiberBundle.chartedSpaceProd ℂ ℂ V
  have h := OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (chartAt (ModelProd ℂ ℂ) (⟨A.center i, 0⟩ : TotalSpace ℂ V)) (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (n := ∞) (IsManifold.chart_mem_maximalAtlas _) (A.mem_chartAt_target_of_mem_image hp)
  rw [modelWithCornersSelf_prod]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((A.image i).isOpen.prod isOpen_univ).mem_nhds
    (mem_prod.2 ⟨hp, mem_univ p.2⟩)] with p' hp'
  exact A.totalSpaceChart_eq_chartAt_symm hp'.1

/-- Read in chart `j` on the overlap of charts `i` and `j`, a coordinate change of the line bundle
between trivializations whose base sets contain the overlap is real differentiable. -/
private theorem differentiableAt_coordChangeL_one {i j a b : Fin A.n} {z : ℂ}
    (hz : z ∈ A.overlap i j)
    (hab : ∀ y ∈ A.overlap i j, (A.chart j).symm y ∈ (A.triv a).baseSet ∩ (A.triv b).baseSet) :
    DifferentiableAt ℝ (fun y ↦ (A.triv a).coordChangeL ℝ (A.triv b) ((A.chart j).symm y) 1) z := by
  have hS : A.overlap i j ⊆ (extChartAt 𝓘(ℝ, ℂ) (A.center j)).target := by
    intro y hy
    rw [extChartAt_target, modelWithCornersSelf_coe, range_id, inter_univ,
      modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq]
    exact (A.image_subset_target_inter_preimage_baseSet j (A.overlap_subset_image i j hy)).1
  have hcd := Bundle.Trivialization.contDiffOn_coordChangeL_comp_symm (A.triv a) (A.triv b)
    (I := 𝓘(ℝ, ℂ)) (n := ∞) (A.center j) hS (fun y hy ↦ by simpa using hab y hy)
  have hd := ((hcd.clm_apply (contDiffOn_const (c := (1 : ℂ)))).contDiffAt
    ((A.isOpen_overlap i j).mem_nhds hz)).differentiableAt (by simp)
  simpa using hd

end Smooth

/-! ### The normal model atlas of a real Cauchy–Riemann operator -/

section CauchyRiemann

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- On the image of chart `i`, the reading of a `(0,1)`-form with values in a line bundle with model
fibre `ℂ` is complex antilinear: `θᵢ ξ = conj ξ * θᵢ 1`. -/
theorem coord_tangentHom_apply_eq_conj_mul {θ : Π x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    {i : Fin A.n} {y : ℂ} (hy : y ∈ A.image i)
    (hθ : (ofComplexManifold ℂ M).IsZeroOneForm (θ ((A.chart i).symm y))) (ξ : ℂ) :
    A.tangentHom.coord i θ y ξ = conj ξ * A.tangentHom.coord i θ y 1 := by
  set L := A.tangentHom.coord i θ y
  have hL : complexAntilinearPartL L = L :=
    ContinuousLinearMap.complexAntilinearPartL_eq_self_iff.2
      ((A.isZeroOneForm_iff_coord_tangentHom i θ hy).1 hθ)
  -- For the real linear map `L`, the conjugate Wirtinger derivative at `0` is its antilinear part.
  have h := conjWirtingerDeriv_apply_eq_conj_smul_apply_one (f := ⇑L) 0 ξ
  rw [conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
    conjWirtingerDeriv_apply_eq_complexAntilinearPartL, L.fderiv, hL, smul_eq_mul] at h
  exact h

/-- In chart `i` of a finite bundle atlas, the zeroth-order term of a real Cauchy–Riemann operator
takes values in the complex antilinear forms: on the chart image,
`Zᵢ v ξ = conj ξ * Zᵢ v 1`. -/
theorem chartZeroOrder_apply_apply_eq_conj_mul
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.image i) (v ξ : ℂ) :
    A.chartZeroOrder D i z v ξ = conj ξ * A.chartZeroOrder D i z v 1 := by
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz]
  exact A.coord_tangentHom_apply_eq_conj_mul hz (hD.isZeroOneForm _ _) ξ

/-- **The coefficients change as those of a real Cauchy–Riemann operator**, written with the
coordinate change `h` from the trivialization of chart `i` to that of chart `j`, read in chart `j`
on the overlap, and the holomorphic chart transition `τ` from chart `j` to chart `i`:
`∂bar h + ν_j h = conj τ' (ν_i ∘ τ) h` and `μ_j conj h = conj τ' (μ_i ∘ τ) h`. -/
private theorem coeff_law (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {i j : Fin A.n} {z : ℂ} (hz : z ∈ A.overlap i j) :
    conjWirtingerDeriv (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1) z 1 +
        ν j z * (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 =
      conj (deriv (A.transition i j) z) * ν i (A.transition i j z) *
        (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 ∧
    μ j z * conj ((A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1) =
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) *
        (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 := by
  set h : ℂ → ℂ := fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1
  set τ := A.transition i j z
  set φ' := deriv (A.transition i j) z
  have hz' : z ∈ A.image j := A.overlap_subset_image i j hz
  have hτ : τ ∈ A.image i := A.overlap_subset_image j i (A.transition_mem_overlap hz)
  have hx := A.symm_mem_baseSet_inter_of_mem_overlap hz
  have hφ : fderiv ℝ (A.transition i j) z 1 = φ' := by
    rw [((A.hasDerivAt_transition hz).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [φ']
  -- The chart formula for the coefficients, evaluated at `1`, for the vector `v`.
  have key (v : ℂ) : conjWirtingerDeriv h z 1 * v + (ν j z * (h z * v) + μ j z * conj (h z * v)) =
      h z * (conj φ' * (ν i τ * v + μ i τ * conj v)) := by
    have hev : (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) v) =ᶠ[𝓝 z]
        v • h := by
      filter_upwards [(A.isOpen_overlap i j).mem_nhds hz] with y hy
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact A.coordChangeL_apply_eq_mul (A.symm_mem_baseSet_inter_of_mem_overlap hy) v
    have hc := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1)
      (A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hz v)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
    rw [hev.fderiv_eq, ← conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
      conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, hφ,
      A.chartZeroOrder_apply_apply_eq_conj_mul hD hτ, hZ i τ hτ,
      A.coordChangeL_apply_eq_mul hx (conj φ' * _), A.coordChangeL_apply_eq_mul hx v,
      hZ j z hz'] at hc
    -- `h z` is the coordinate change at `z`, by the definition of `h`.
    have hzdef : (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 = h z := rfl
    rw [hzdef] at hc
    linear_combination hc
  have h1 := key 1
  have h2 := key I
  simp only [mul_one, map_one, map_mul, conj_I] at h1 h2
  have hzdef : (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 = h z := rfl
  rw [hzdef]
  set c := conjWirtingerDeriv h z 1
  constructor
  · linear_combination (1 / 2 : ℂ) * h1 + (-I / 2) * h2 +
      ((c + ν j z * h z + h z * conj φ' * μ i τ - h z * conj φ' * ν i τ - μ j z * conj (h z)) /
        2) * I_sq
  · linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * h2 -
      ((c + ν j z * h z + h z * conj φ' * μ i τ - h z * conj φ' * ν i τ - μ j z * conj (h z)) /
        2) * I_sq

/-- **The coefficients change as those of a real Cauchy–Riemann operator**, written with the
coordinate change `g` from the trivialization of chart `j` to that of chart `i`, read in chart `j`
on the overlap: `g ν_j - ∂bar g = conj τ' (ν_i ∘ τ) g` and `g μ_j = conj τ' (μ_i ∘ τ) conj g`.
This is `coeff_law` for the inverse `g = h⁻¹` of the coordinate change `h` there, since
`g ∂bar h + h ∂bar g = ∂bar (g h) = 0`. -/
private theorem coeff_law_symm (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {i j : Fin A.n} {z : ℂ} (hz : z ∈ A.overlap i j) :
    (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 * ν j z -
        conjWirtingerDeriv
          (fun y ↦ (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm y) 1) z 1 =
      conj (deriv (A.transition i j) z) * ν i (A.transition i j z) *
        (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 ∧
    (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 * μ j z =
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) *
        conj ((A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1) := by
  set g : ℂ → ℂ := fun y ↦ (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm y) 1
  set h : ℂ → ℂ := fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1
  have hgd : DifferentiableAt ℝ g z := A.differentiableAt_coordChangeL_one hz fun y hy ↦
    (A.symm_mem_baseSet_inter_of_mem_overlap hy).symm
  have hhd : DifferentiableAt ℝ h z :=
    A.differentiableAt_coordChangeL_one hz fun y hy ↦ A.symm_mem_baseSet_inter_of_mem_overlap hy
  have hgh (y : ℂ) (hy : y ∈ A.overlap i j) : g y * h y = 1 :=
    A.coordChangeL_one_mul_coordChangeL_one (A.symm_mem_baseSet_inter_of_mem_overlap hy)
  -- The product `g h` is constant near `z`, so `g ∂bar h + h ∂bar g = 0` there.
  have hP : g z * conjWirtingerDeriv h z 1 + h z * conjWirtingerDeriv g z 1 = 0 := by
    have hc : (fun y ↦ g y * h y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem ((A.isOpen_overlap i j).mem_nhds hz) hgh
    have := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (conjWirtingerDeriv_fun_mul hgd hhd)
    simpa only [hc.conjWirtingerDeriv_eq,
      (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply, add_apply,
      smul_apply, smul_eq_mul, eq_comm] using this
  have e1 := hgh z hz
  have e1c : conj (g z) * conj (h z) = 1 := by rw [← map_mul, e1, map_one]
  obtain ⟨hl1, hl2⟩ := A.coeff_law hD hZ hz
  -- `h z` and `g z` are the coordinate changes at `z`, by the definitions of `h` and `g`.
  have hhz : (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 = h z := rfl
  have hgz : (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 = g z := rfl
  rw [hhz] at hl1 hl2
  rw [hgz]
  constructor
  · linear_combination (g z) ^ 2 * hl1 - g z * hP -
      (g z * ν j z - conjWirtingerDeriv g z 1 -
        conj (deriv (A.transition i j) z) * ν i (A.transition i j z) * g z) * e1
  · linear_combination (g z * conj (g z)) * hl2 - g z * μ j z * e1c +
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) * conj (g z) * e1

/-- **The total space of a line bundle with a real Cauchy–Riemann operator is a normal model
atlas.** Let `D` be a real Cauchy–Riemann operator on a line bundle `V` with model fibre `ℂ` over a
Riemann surface `M`, and let `ν i`, `μ i` be smooth functions on `ℂ` with which, on the image of
chart `i` of a finite bundle atlas `A`, the zeroth-order term of `D` in chart `i` reads as
`Zᵢ v = (ν i z * v + μ i z * conj v) dzbar`. Then the bundle charts
`A.totalSpaceChart i` on `A.image i × ℂ`, with the coefficients `ν i`, `μ i`, are a normal model
atlas of the total space of `V`. -/
theorem isNormalModelAtlas_totalSpaceChart
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ := by
  let _ := FiberBundle.chartedSpaceProd ℂ ℂ V
  refine ⟨fun i ↦ (A.image i).isOpen.prod isOpen_univ,
    fun i p ↦ A.isLocalDiffeomorphAt_totalSpaceChart p.property.1, fun y ↦ ?_, hνμ, ?_⟩
  · -- Every point lies over the domain of some chart.
    obtain ⟨i, hi⟩ := A.exists_mem_dom y.proj
    exact ⟨i, (A.chart i y.proj, (A.triv i y).2), ⟨A.mem_image.2 ⟨_, hi, rfl⟩, trivial⟩,
      A.totalSpaceChart_chart_triv hi⟩
  · intro i j p p' hp hp' hpp'
    -- Both charts sit over the same base point, which lies over the overlap.
    have hproj : (A.chart i).symm p.1 = (A.chart j).symm p'.1 := congrArg TotalSpace.proj hpp'
    have hxi : (A.chart j).symm p'.1 ∈ A.dom i := hproj ▸ A.symm_mem_dom hp.1
    have hz : p'.1 ∈ A.overlap i j := A.mem_overlap.2 ⟨_, ⟨hxi, A.symm_mem_dom hp'.1⟩,
      (A.chart j).right_inv (A.image_subset_target_inter_preimage_baseSet j hp'.1).1⟩
    have hτ : A.transition i j p'.1 = p.1 := by
      rw [transition_eq_symm_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hproj,
        (A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hp.1).1]
    obtain ⟨hl1, hl2⟩ := A.coeff_law_symm hD hZ hz
    refine ⟨A.transition i j, _, _, A.hasDerivAt_transition hz,
      A.differentiableAt_coordChangeL_one hz fun y hy ↦
        (A.symm_mem_baseSet_inter_of_mem_overlap hy).symm, Prod.ext hτ ?_, ?_, hl1, hl2⟩
    · -- The fibre coordinates in chart `i` of the two points agree.
      have hw := congrArg (fun y ↦ (A.triv i y).2)
        ((A.totalSpaceChart_transition_mul hz).trans hpp'.symm)
      rwa [A.triv_totalSpaceChart (p := (_, _)) (hτ ▸ hp.1), A.triv_totalSpaceChart hp.1] at hw
    · filter_upwards [((A.isOpen_overlap i j).prod isOpen_univ).mem_nhds
        (mem_prod.2 ⟨hz, mem_univ p'.2⟩)] with p'' hp''
      exact A.totalSpaceChart_transition_mul hp''.1

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V] in
/-- **Smooth coefficients of the zeroth-order term.** For a smooth real Cauchy–Riemann operator,
there are smooth functions `ν i`, `μ i` on `ℂ` with which, on the image of chart `i`, the
zeroth-order term of chart `i` evaluated at `1` reads `Zᵢ v 1 = ν i z * v + μ i z * conj v`. -/
theorem exists_contDiff_chartZeroOrder_apply_one_eq
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ) :
    ∃ ν μ : Fin A.n → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i)) ∧
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v := by
  have := A.t2Space
  -- In each chart, a cutoff equal to `1` near the closure of the chart image, supported where the
  -- zeroth-order term is smooth.
  have hU (i : Fin A.n) : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  choose θ hθ hθ1 _ hθs _ using fun i ↦
    (A.isCompact_closure_image i).exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, ℂ) (hU i)
      (A.closure_image_subset_target_inter_preimage_baseSet i)
  have hZ (i : Fin A.n) (v : ℂ) : ContDiffOn ℝ ∞ (fun z ↦ A.chartZeroOrder D i z v 1)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    ((A.contDiffOn_chartZeroOrder_of_univ hD hDs i).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  let F (i : Fin A.n) (z : ℂ) : ℂ :=
    (A.chartZeroOrder D i z 1 1 - I * A.chartZeroOrder D i z I 1) / 2
  let G (i : Fin A.n) (z : ℂ) : ℂ :=
    (A.chartZeroOrder D i z 1 1 + I * A.chartZeroOrder D i z I 1) / 2
  have hcut (i : Fin A.n) {H : ℂ → ℂ}
      (hH : ContDiffOn ℝ ∞ H ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
      ContDiff ℝ ∞ fun z ↦ θ i z • H z :=
    (((contMDiff_iff_contDiff.1 (hθ i)).contDiffOn).smul hH).contDiff_of_tsupport_subset (hU i)
      ((tsupport_smul_subset_left (θ i) H).trans (hθs i))
  refine ⟨fun i z ↦ θ i z • F i z, fun i z ↦ θ i z • G i z, fun i ↦ ⟨hcut i ?_, hcut i ?_⟩,
    fun i z hz v ↦ ?_⟩
  · exact (((hZ i 1).sub (contDiffOn_const.mul (hZ i I))).div_const 2)
  · exact (((hZ i 1).add (contDiffOn_const.mul (hZ i I))).div_const 2)
  · have h1 : θ i z = 1 := (hθ1 i).self_of_nhdsSet z (subset_closure hz)
    simp only [h1, one_smul, F, G]
    -- The real linear map `v ↦ Zᵢ v 1` is the sum of its complex linear and antilinear parts.
    set L := (A.chartZeroOrder D i z).flip 1
    have hL := congrArg (· v) (fderiv_eq_wirtingerPartsCLM (⇑L) 0)
    simp only [L.fderiv, wirtingerPartsCLM_apply, wirtingerDeriv_apply, conjWirtingerDeriv_apply,
      smul_eq_mul, mul_one, L, ContinuousLinearMap.flip_apply] at hL
    linear_combination hL

/-- **Holomorphic sections in a bundle chart are the solutions of the operator.** Under the
hypotheses of `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`, let `s` be a `C¹`
section of `V` and `x` a point of the domain of chart `i`. The section written in the bundle chart
`i` as `z ↦ A.totalSpaceChart i (z, sᵢ z)`, with `sᵢ = A.coord i s` the reading of `s`, is
pseudoholomorphic at the chart point `A.chart i x`, for the standard structure on `ℂ` and the
normal model structure, exactly when `D s` vanishes at `x`. -/
theorem isPseudoholomorphicAt_totalSpaceChart_coord_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x))
    {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    haveI := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun z ↦ A.totalSpaceChart i (z, A.coord i s z)) (A.chart i x) ↔ D s x = 0 := by
  let _ := FiberBundle.chartedSpaceProd ℂ ℂ V
  have _ := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
  have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  have hsym : (A.chart i).symm (A.chart i x) = x :=
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)
  have hsd : DifferentiableAt ℝ (A.coord i s) (A.chart i x) :=
    ((A.contDiffOn_coord_image hs i).contDiffAt ((A.image i).isOpen.mem_nhds hz)).differentiableAt
      one_ne_zero
  rw [(A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).isPseudoholomorphicAt_graph_iff hsd
    ⟨hz, trivial⟩]
  -- By the chart formula, the left side is the value at `1` of the reading of `D s`.
  have hcf := A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hs ((A.chart i).symm (A.chart i x))).mdifferentiableAt one_ne_zero)
  have h1 : conjWirtingerDeriv (A.coord i s) (A.chart i x) 1 + ν i (A.chart i x) *
      A.coord i s (A.chart i x) + μ i (A.chart i x) * conj (A.coord i s (A.chart i x)) =
      A.tangentHom.coord i (D s) (A.chart i x) 1 := by
    rw [hcf, add_apply, ← conjWirtingerDeriv_apply_eq_complexAntilinearPartL, hZ i _ hz,
      add_assoc]
  rw [h1]
  -- The reading of `D s` is a complex antilinear form, so it vanishes exactly at its value at `1`,
  -- and it vanishes exactly where `D s` does.
  have hz' : A.chart i x ∈ A.tangentHom.image i := by rwa [image_tangentHom]
  have hcoord : A.tangentHom.coord i (D s) (A.chart i x) = 0 ↔ D s x = 0 := by
    rw [← A.tangentHom.coord_zero i hz', A.tangentHom.coord_eq_coord_iff hz', chart_tangentHom,
      hsym, Pi.zero_apply]
  rw [← hcoord]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, zero_apply]⟩
  ext ξ
  rw [A.coord_tangentHom_apply_eq_conj_mul hz (hD.isZeroOneForm _ _) ξ, h0, mul_zero, zero_apply]

/-- **Holomorphic sections of the total space are the solutions of the operator.** Under the
hypotheses of `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`, the graph
`y ↦ (y, s y)` of a `C¹` section `s` of `V` is pseudoholomorphic at `x`, for the almost complex
structure of the Riemann surface and the normal model structure on the total space, exactly when
`D s` vanishes at `x`. -/
theorem isPseudoholomorphicAt_section_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x)) (x : M) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    haveI := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
    IsPseudoholomorphicAt (ofComplexManifold ℂ M)
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) x ↔ D s x = 0 := by
  let _ := FiberBundle.chartedSpaceProd ℂ ℂ V
  have _ := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hsrc := A.dom_subset_chart_source i hx
  -- The chart `i` is holomorphic at `x`, and its inverse at the chart point.
  have hc : IsPseudoholomorphicAt (ofComplexManifold ℂ M)
      (AlmostComplexStructure.ofComplexModule ℂ).constSmooth (A.chart i) x := by
    rw [← ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_ofComplexManifold_iff]
    exact ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ∞)).contMDiffAt
      ((A.chart i).open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hcs : IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      (ofComplexManifold ℂ M) (A.chart i).symm (A.chart i x) := by
    rw [← ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_ofComplexManifold_iff]
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ∞)).contMDiffAt
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hsrc))).mdifferentiableAt
        (by simp)
  rw [← A.isPseudoholomorphicAt_totalSpaceChart_coord_iff hD hνμ hZ hs hx]
  constructor
  · -- Near the chart point, the section read in chart `i` is the graph composed with the inverse
    -- chart.
    intro h
    have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
    rw [← (A.chart i).left_inv hsrc] at h
    refine (h.comp hcs).congr_of_eventuallyEq ?_
    filter_upwards [(A.image i).isOpen.mem_nhds hz] with z hz'
    obtain ⟨y, hy, rfl⟩ := A.mem_image.1 hz'
    rw [Function.comp_apply, (A.chart i).left_inv (A.dom_subset_chart_source i hy),
      A.totalSpaceChart_chart_coord hy]
  · intro h
    refine (h.comp hc).congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_dom i).mem_nhds hx] with y hy
    rw [Function.comp_apply, A.totalSpaceChart_chart_coord hy]

/-- **Holomorphic sections of the total space are the solutions of the operator**, globally:
under the hypotheses of `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`, the graph
of a `C¹` section `s` of `V` is a pseudoholomorphic curve for the normal model structure exactly
when `D s = 0`. -/
theorem isPseudoholomorphic_section_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 fun x ↦ TotalSpace.mk' ℂ x (s x)) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    haveI := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
    IsPseudoholomorphic (ofComplexManifold ℂ M)
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ D s = 0 := by
  let _ := FiberBundle.chartedSpaceProd ℂ ℂ V
  have _ := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
  rw [isPseudoholomorphic_iff, funext_iff]
  exact forall_congr' fun x ↦ A.isPseudoholomorphicAt_section_iff hD hνμ hZ hs x

/-- **The normal model structure on the total space of a line bundle.** Let `D` be a smooth real
Cauchy–Riemann operator on a line bundle `V` with model fibre `ℂ` over a Riemann surface, and `A` a
finite bundle atlas of `V`. There are smooth coefficients `ν i`, `μ i` reading the zeroth-order
term of `D` in the charts of `A`, they make the bundle charts of `A` a normal model atlas of the
total space of `V`, and for its normal model structure the graph of a `C¹` section `s` is a
pseudoholomorphic curve exactly when `D s = 0`. -/
theorem exists_isNormalModelAtlas_totalSpaceChart
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ) :
    letI := FiberBundle.chartedSpaceProd ℂ ℂ V
    haveI := FiberBundle.isManifold_chartedSpaceProd (𝕜 := ℝ) (EB := ℂ) (F := ℂ) (n := ∞) V
    ∃ (ν μ : Fin A.n → ℂ → ℂ)
      (h : IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ),
      (∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v) ∧
      ∀ s : Π x, V x,
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (s x)) →
        (IsPseudoholomorphic (ofComplexManifold ℂ M) h.smoothNormalModelStructure
          (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ D s = 0) := by
  obtain ⟨ν, μ, hνμ, hZ⟩ := A.exists_contDiff_chartZeroOrder_apply_one_eq hD hDs
  exact ⟨ν, μ, A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ, hZ,
    fun _ hs ↦ A.isPseudoholomorphic_section_iff hD hνμ hZ hs⟩

end CauchyRiemann

end FiniteBundleAtlas

end TauCeti
