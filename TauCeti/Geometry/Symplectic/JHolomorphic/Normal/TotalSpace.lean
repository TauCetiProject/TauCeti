/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Coefficients
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# The normal model structure on the total space of a line bundle

Let `V` be a line bundle with model fibre `ℂ` over a Riemann surface `M`, a complex manifold
modelled on `ℂ`, let `A` be a finite bundle atlas of `V`, and let `D` be a real Cauchy–Riemann
operator on `V`. In chart `i` of `A`, with holomorphic coordinate `z`, a section `s` reads as
`sᵢ = A.coord i s` and `D s` as `∂bar sᵢ + Zᵢ sᵢ`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
The zeroth-order term takes values in the `(0,1)`-forms, `Zᵢ v ξ = conj ξ • Zᵢ v 1`
(`TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_apply_eq_conj_smul`), so with the coefficients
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

* **Bundle charts.** The bundle chart `A.totalSpaceChart i (z, w)`
  (`TauCeti.FiniteBundleAtlas.totalSpaceChart`) is the point with fibre coordinate `w`, in the
  trivialization of chart `i`, over the point with coordinate `z` in chart `i`. Over the chart image
  it is the inverse of a chart of the total space
  (`TauCeti.FiniteBundleAtlas.totalSpaceChart_eq_chartAt_symm`), hence a local diffeomorphism
  (`TauCeti.FiniteBundleAtlas.isLocalDiffeomorphAt_totalSpaceChart`). For this the total space is
  charted over the product `ℂ × ℂ` (`TauCeti.chartedSpaceTotalSpaceProd`).
* **Changes of chart.** Two bundle charts differ by `(z', w') ↦ (τ z', g z' * w')`
  (`TauCeti.FiniteBundleAtlas.totalSpaceChart_transition_coordChangeL`), where the chart transition
  `τ` is holomorphic (`TauCeti.FiniteBundleAtlas.hasDerivAt_transition`) and `g` is the coordinate
  change of `V`, multiplication by a complex number
  (`Bundle.Trivialization.coordChangeL_apply_eq_mul`). The coefficients change by the
  transformation law `g ν_j - ∂bar g = conj τ' (ν_i ∘ τ) g`, `g μ_j = conj τ' (μ_i ∘ τ) conj g` of
  `TauCeti.IsNormalModelAtlas` (`TauCeti.FiniteBundleAtlas.chartZeroOrder_coeff_change`). So the
  bundle charts with these coefficients form a normal model atlas
  (`TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`).
* **Holomorphic graphs.** The graph `y ↦ (y, s y)` of a section differentiable at `x` is
  `J_N`-holomorphic at `x` exactly when `D s` vanishes at `x`
  (`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_section_iff`), and it is a `J_N`-holomorphic
  curve exactly when `D s = 0`
  (`TauCeti.FiniteBundleAtlas.isPseudoholomorphic_section_iff`). In a bundle chart this is
  `TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_graph_iff` together with the chart formula of
  `D` (`TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_totalSpaceChart_coord_iff`).
* **Curves of degree one.** The bundle projection is holomorphic from the normal model structure
  to the base (`TauCeti.FiniteBundleAtlas.isPseudoholomorphic_proj_smoothNormalModelStructure`), so
  a `J_N`-holomorphic curve `u : X → TotalSpace ℂ V` from a compact connected Riemann surface
  projects to a holomorphic map `X → M`. When that map has degree one it is a biholomorphism `φ`,
  and `u` is the graph of a section `s` with `J_N`-holomorphic graph, `u x = (φ x, s (φ x))`
  (`TauCeti.FiniteBundleAtlas.exists_diffeomorph_and_eq_mk_of_degree_eq_one`).
* **Vertical curves.** A closed `J_N`-curve lying in one fibre is constant
  (`TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`), so a nonconstant closed `J_N`-curve has
  nonconstant projection (`TauCeti.FiniteBundleAtlas.exists_proj_ne`).

Applied to the normal line of an embedded curve, presented with model fibre `ℂ`, and its normal
operator `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`, this identifies a component of a
limiting `J_N`-cycle that is the graph of a section with a solution of the normal operator, as in
Taubes's analysis of curves of multiplicity one; this is done in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.NormalLine`.

## Main results

* `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`: the bundle charts, with the
  coefficients of `D`, are a normal model atlas.
* `TauCeti.FiniteBundleAtlas.conjWirtingerDeriv_coord_add_add_eq_zero_iff`: the equation `D s = 0`
  at a point, in a bundle chart.
* `TauCeti.FiniteBundleAtlas.isPseudoholomorphicAt_section_iff`,
  `TauCeti.FiniteBundleAtlas.isPseudoholomorphic_section_iff`: holomorphic graphs are the solutions
  of `D`.
* `TauCeti.FiniteBundleAtlas.exists_isNormalModelAtlas_totalSpaceChart`: for a smooth operator,
  smooth coefficients, the atlas and the graph criterion together.
* `TauCeti.FiniteBundleAtlas.isPseudoholomorphic_proj_smoothNormalModelStructure`: the projection
  to the base is holomorphic.
* `TauCeti.FiniteBundleAtlas.exists_diffeomorph_and_eq_mk_of_degree_eq_one`: a curve whose
  projection has degree one is the graph of a section read through a biholomorphism.
* `TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`, `TauCeti.FiniteBundleAtlas.exists_proj_ne`:
  there are no nonconstant closed vertical curves.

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
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  refine ⟨fun i ↦ (A.image i).isOpen.prod isOpen_univ,
    fun i p ↦ A.isLocalDiffeomorphAt_totalSpaceChart p.property.1, fun y ↦ ?_, hνμ, ?_⟩
  · -- Every point lies over the domain of some chart.
    obtain ⟨i, hi⟩ := A.exists_mem_dom y.proj
    exact ⟨i, (A.chart i y.proj, (A.triv i y).2), ⟨A.mem_image.2 ⟨_, hi, rfl⟩, trivial⟩,
      A.totalSpaceChart_chart_triv hi⟩
  · intro i j p p' hp hp' hpp'
    -- Both charts sit over the same base point, which lies over the overlap.
    have hproj : (A.chart i).symm p.1 = (A.chart j).symm p'.1 := by
      simpa only [totalSpaceChart_proj] using congrArg TotalSpace.proj hpp'
    have hxi : (A.chart j).symm p'.1 ∈ A.dom i := hproj ▸ A.symm_mem_dom hp.1
    have hz : p'.1 ∈ A.overlap i j := A.mem_overlap.2 ⟨_, ⟨hxi, A.symm_mem_dom hp'.1⟩,
      (A.chart j).right_inv (A.image_subset_target_inter_preimage_baseSet j hp'.1).1⟩
    have hτ : A.transition i j p'.1 = p.1 := by
      rw [transition_eq_symm_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hproj,
        (A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hp.1).1]
    -- On the overlap, the change of bundle chart multiplies the fibre coordinate by the value at
    -- `1` of the coordinate change.
    have hmul {p'' : ℂ × ℂ} (hp'' : p''.1 ∈ A.overlap i j) :
        A.totalSpaceChart i (A.transition i j p''.1,
          (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm p''.1) 1 * p''.2) =
        A.totalSpaceChart j p'' := by
      have hx := A.symm_mem_baseSet_inter_of_mem_overlap hp''
      rw [← Trivialization.coordChangeL_apply_eq_mul ℝ _ _ ⟨hx.2, hx.1⟩]
      exact A.totalSpaceChart_transition_coordChangeL hp''
    obtain ⟨hl1, hl2⟩ := A.chartZeroOrder_coeff_change hD hZ hz
    refine ⟨A.transition i j, _, _, A.hasDerivAt_transition hz,
      A.differentiableAt_coordChangeL_apply
        (A.image_subset_target_inter_preimage_baseSet j (A.overlap_subset_image i j hz)).1
        (A.symm_mem_baseSet_inter_of_mem_overlap hz).symm 1, Prod.ext hτ ?_, ?_, hl1, hl2⟩
    · -- The fibre coordinates in chart `i` of the two points agree.
      have hw := congrArg (fun y ↦ (A.triv i y).2) ((hmul hz).trans hpp'.symm)
      rwa [A.triv_totalSpaceChart (p := (_, _)) (hτ ▸ hp.1), A.triv_totalSpaceChart hp.1] at hw
    · filter_upwards [((A.isOpen_overlap i j).prod isOpen_univ).mem_nhds
        (mem_prod.2 ⟨hz, mem_univ p'.2⟩)] with p'' hp''
      exact hmul hp''.1

/-- **The equation `D s = 0` in a bundle chart.** Let `D` be a real Cauchy–Riemann operator on a
line bundle `V` with model fibre `ℂ` over a Riemann surface, whose zeroth-order term reads in chart
`i` as `Zᵢ v = (ν i z * v + μ i z * conj v) dzbar`. Let `s` be a section of `V` differentiable at a
point `x` of the domain of chart `i`, with reading `sᵢ = A.coord i s`. Then
`∂bar sᵢ + ν i sᵢ + μ i conj sᵢ = 0` at the chart point of `x` exactly when `D s` vanishes at
`x`. -/
theorem conjWirtingerDeriv_coord_add_add_eq_zero_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) x)
    {i : Fin A.n} (hx : x ∈ A.dom i) :
    conjWirtingerDeriv (A.coord i s) (A.chart i x) 1 + ν i (A.chart i x) *
      A.coord i s (A.chart i x) + μ i (A.chart i x) * conj (A.coord i s (A.chart i x)) = 0 ↔
      D s x = 0 := by
  have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  have hsym : (A.chart i).symm (A.chart i x) = x :=
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)
  -- By the chart formula, the left side is the value at `1` of the reading of `D s`.
  have hcf := A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    (by rwa [hsym])
  have h1 : conjWirtingerDeriv (A.coord i s) (A.chart i x) 1 + ν i (A.chart i x) *
      A.coord i s (A.chart i x) + μ i (A.chart i x) * conj (A.coord i s (A.chart i x)) =
      A.tangentHom.coord i (D s) (A.chart i x) 1 := by
    rw [hcf, add_apply, ← conjWirtingerDeriv_apply_eq_complexAntilinearPartL, hZ i _ hz,
      add_assoc]
  rw [h1]
  -- `D s x` is a `(0,1)`-form, so it vanishes exactly when its reading vanishes at `1`.
  exact A.coord_tangentHom_apply_one_eq_zero_iff i (hD.isZeroOneForm s x)
    (A.mem_tangentHom_triv_baseSet_iff.2
      ⟨A.dom_subset_chart_source i hx, A.dom_subset_baseSet i hx⟩)

/-- **Holomorphic sections in a bundle chart are the solutions of the operator.** Under the
hypotheses of `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`, let `s` be a
section of `V` differentiable at a point `x` of the domain of chart `i`. The section written in
the bundle chart `i` as `z ↦ A.totalSpaceChart i (z, sᵢ z)`, with `sᵢ = A.coord i s` the reading
of `s`, is
pseudoholomorphic at the chart point `A.chart i x`, for the standard structure on `ℂ` and the
normal model structure, exactly when `D s` vanishes at `x`. -/
theorem isPseudoholomorphicAt_totalSpaceChart_coord_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) x)
    {i : Fin A.n} (hx : x ∈ A.dom i) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun z ↦ A.totalSpaceChart i (z, A.coord i s z)) (A.chart i x) ↔ D s x = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  rw [(A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).isPseudoholomorphicAt_graph_iff
    (A.differentiableAt_coord hs hx) ⟨hz, trivial⟩]
  exact A.conjWirtingerDeriv_coord_add_add_eq_zero_iff hD hZ hs hx

/-- **Holomorphic sections of the total space are the solutions of the operator.** Under the
hypotheses of `TauCeti.FiniteBundleAtlas.isNormalModelAtlas_totalSpaceChart`, the graph
`y ↦ (y, s y)` of a section `s` of `V` differentiable at `x` is pseudoholomorphic at `x`, for the
almost complex structure of the Riemann surface and the normal model structure on the total space,
exactly when `D s` vanishes at `x`. -/
theorem isPseudoholomorphicAt_section_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) x) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphicAt (ofComplexManifold ℂ M)
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) x ↔ D s x = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hsrc := A.dom_subset_chart_source i hx
  -- The chart `i` is holomorphic at `x`, and its inverse at the chart point.
  have hc := isPseudoholomorphicAt_chartAt hsrc
  have hcs := isPseudoholomorphicAt_chartAt_symm ((A.chart i).map_source hsrc)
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
of a differentiable section `s` of `V` is a pseudoholomorphic curve for the normal model structure
exactly when `D s = 0`. -/
theorem isPseudoholomorphic_section_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hνμ : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i))
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x}
    (hs : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) fun x ↦ TotalSpace.mk' ℂ x (s x)) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphic (ofComplexManifold ℂ M)
        (A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ).smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ D s = 0 := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  rw [isPseudoholomorphic_iff, funext_iff]
  exact forall_congr' fun x ↦
    A.isPseudoholomorphicAt_section_iff hD hνμ hZ (hs x)

/-- **The normal model structure on the total space of a line bundle.** Let `D` be a smooth real
Cauchy–Riemann operator on a line bundle `V` with model fibre `ℂ` over a Riemann surface, and `A` a
finite bundle atlas of `V`. There are smooth coefficients `ν i`, `μ i` reading the zeroth-order
term of `D` in the charts of `A`, they make the bundle charts of `A` a normal model atlas of the
total space of `V`, and for its normal model structure the graph of a differentiable section `s` is
a pseudoholomorphic curve exactly when `D s = 0`. -/
theorem exists_isNormalModelAtlas_totalSpaceChart
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    ∃ (ν μ : Fin A.n → ℂ → ℂ)
      (h : IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ),
      (∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v) ∧
      ∀ s : Π x, V x,
        MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) →
        (IsPseudoholomorphic (ofComplexManifold ℂ M) h.smoothNormalModelStructure
          (fun y ↦ TotalSpace.mk' ℂ y (s y)) ↔ D s = 0) := by
  obtain ⟨ν, μ, hνμ, hZ⟩ := A.exists_contDiff_chartZeroOrder_apply_one_eq hD hDs
  exact ⟨ν, μ, A.isNormalModelAtlas_totalSpaceChart hD hνμ hZ, hZ,
    fun _ hs ↦ A.isPseudoholomorphic_section_iff hD hνμ hZ hs⟩

end CauchyRiemann

/-! ### The projection to the base -/

section Projection

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {ν μ : Fin A.n → ℂ → ℂ}

/-- **The projection of the total space is holomorphic.** For a normal model atlas made of the
bundle charts of a finite bundle atlas `A` of a line bundle `V` over a Riemann surface `M`, the
bundle projection `TotalSpace ℂ V → M` is pseudoholomorphic from the normal model structure to
the complex structure of `M`. In the bundle chart `i` it is the first coordinate followed by the
inverse of the chart `i` of `M`. -/
theorem isPseudoholomorphic_proj_smoothNormalModelStructure
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    IsPseudoholomorphic h.smoothNormalModelStructure (ofComplexManifold ℂ M)
      (TotalSpace.proj : TotalSpace ℂ V → M) := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  refine isPseudoholomorphic_iff.2 fun y ↦ ?_
  -- Read `y` in a bundle chart `i` over whose domain it lies.
  obtain ⟨i, hi⟩ := A.exists_mem_dom y.proj
  have hp : ((A.chart i y.proj, (A.triv i y).2) : ℂ × ℂ) ∈ (A.image i : Set ℂ) ×ˢ univ :=
    ⟨A.mem_image.2 ⟨_, hi, rfl⟩, trivial⟩
  rw [← A.totalSpaceChart_chart_triv hi,
    ← (h.isLocalDiffeomorphOn i ⟨_, hp⟩).isPseudoholomorphicAt_comp_iff
      (h.isPseudoholomorphicAt_smoothNormalModelStructure hp)]
  -- In the chart, the projection is the first coordinate followed by the inverse chart of `M`.
  have hproj : TotalSpace.proj ∘ A.totalSpaceChart i = (A.chart i).symm ∘ Prod.fst :=
    funext fun p ↦ A.totalSpaceChart_proj i p
  have hfst := (isPseudoholomorphic_fst_smoothNormalModelStructure (h.contDiff_coeff i).1
    (h.contDiff_coeff i).2).isPseudoholomorphicAt (A.chart i y.proj, (A.triv i y).2)
  rw [← AlmostComplexStructure.constSmooth_eq_const] at hfst
  rw [hproj]
  exact (isPseudoholomorphicAt_chartAt_symm
    (A.image_subset_target_inter_preimage_baseSet i hp.1).1).comp hfst

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ∞ X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X]

/-! ### Vertical curves -/

/-- **Closed vertical curves are constant.** Let `u : X → TotalSpace ℂ V` be a `C¹` map from a
closed connected Riemann surface, pseudoholomorphic for the normal model structure. If its
projection to the base is constant, then `u` is constant: in a bundle chart it is a closed
holomorphic curve in one fibre `ℂ`. -/
theorem apply_eq_of_proj_eq
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hproj : ∀ x x', (u x).proj = (u x').proj) (x x' : X) : u x = u x' := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ M)
  have hu' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ u := by
    refine hhol.contMDiff ?_
    rwa [modelWithCornersSelf_prod]
  have hus : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u := by
    rwa [modelWithCornersSelf_prod] at hu'
  obtain ⟨i, hi⟩ := A.exists_mem_dom (u x).proj
  have hdom (y : X) : (u y).proj ∈ A.dom i := hproj x y ▸ hi
  -- The curve in the bundle chart `i`, where its base coordinate is constant.
  let v : X → ℂ × ℂ := fun y ↦ (A.chart i (u x).proj, (A.triv i (u y)).2)
  have huv : u = A.totalSpaceChart i ∘ v := funext fun y ↦ by
    have := A.totalSpaceChart_chart_triv (hdom y)
    rw [hproj y x] at this
    exact this.symm
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ v := fun y ↦ contMDiffAt_const.prodMk_space
    (((A.triv i).contMDiffAt_iff (IB := 𝓘(ℝ, ℂ))
      ((A.triv i).mem_source.2 (A.dom_subset_baseSet i (hdom y)))).1 (hus y)).2
  have hmem (y : X) : v y ∈ (A.image i : Set ℂ) ×ˢ (univ : Set ℂ) :=
    ⟨A.mem_image.2 ⟨_, hi, rfl⟩, trivial⟩
  have hvhol (y : X) : IsPseudoholomorphicAt (ofComplexManifold ℂ X) (h.chartStructure i) v y :=
    (h.isPseudoholomorphicAt_comp_iff ((hv y).mdifferentiableAt (by simp)) (hmem y)).1
      (huv ▸ hhol.isPseudoholomorphicAt y)
  have hvc := apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure
    (h.contDiff_coeff i).1 (h.contDiff_coeff i).2
    (o := (complexManifoldOrientation ℂ X).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    hv (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _) hvhol x x'
  rw [huv, Function.comp_apply, Function.comp_apply, hvc]

/-- A nonconstant closed `J_N`-curve in the total space has nonconstant projection to the base,
since a closed curve in one fibre is constant (`TauCeti.FiniteBundleAtlas.apply_eq_of_proj_eq`). -/
theorem exists_proj_ne
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {u : X → TotalSpace ℂ V} (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hne : ∃ x x', u x ≠ u x') : ∃ x x', (u x).proj ≠ (u x').proj := by
  by_contra! hc
  obtain ⟨x, x', hxx'⟩ := hne
  exact hxx' (A.apply_eq_of_proj_eq h hu hhol hc x x')

/-! ### Curves of degree one over the base -/

variable [T2Space M] [PreconnectedSpace M]

/-- **A curve of degree one over the base is the graph of a section.** Let `A` be a finite bundle
atlas of a line bundle `V` over a connected Riemann surface `M`, whose bundle charts form a normal
model atlas, and let `u : X → TotalSpace ℂ V` be a `Cⁿ` map from a compact connected Riemann
surface, pseudoholomorphic for the normal model structure, whose projection `X → M` has degree
one. Then the projection is a biholomorphism `φ : X ≃ M`, and `u` is the graph of a `Cⁿ` section
`s` of `V` read through `φ`, `u x = (φ x, s (φ x))`, whose graph is pseudoholomorphic for the
normal model structure. -/
theorem exists_diffeomorph_and_eq_mk_of_degree_eq_one
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {n : WithTop ℕ∞} {u : X → TotalSpace ℂ V}
    (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n u)
    (hhol : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
        (M := TotalSpace ℂ V)
      IsPseudoholomorphic (ofComplexManifold ℂ X) h.smoothNormalModelStructure u)
    (hdeg : RiemannSurface.degree (TotalSpace.proj ∘ u) = 1) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    ∃ (φ : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ M) (s : Π x, V x),
      (∀ x, φ x = (u x).proj) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun y ↦ TotalSpace.mk' ℂ y (s y)) ∧
      IsPseudoholomorphic (ofComplexManifold ℂ M) h.smoothNormalModelStructure
        (fun y ↦ TotalSpace.mk' ℂ y (s y)) ∧
      ∀ x, u x = TotalSpace.mk' ℂ (φ x) (s (φ x)) := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  -- The projection `p` of `u` is holomorphic, and not constant since its degree is one.
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TotalSpace.proj ∘ u) :=
    isPseudoholomorphic_ofComplexManifold_iff.1
      ((A.isPseudoholomorphic_proj_smoothNormalModelStructure h).comp hhol)
  have hne : ∃ x x', (TotalSpace.proj ∘ u) x ≠ (TotalSpace.proj ∘ u) x' := by
    by_contra! hc
    cases isEmpty_or_nonempty X with
    | inl _ => exact zero_ne_one ((RiemannSurface.degree_eq_zero_of_isEmpty _).symm.trans hdeg)
    | inr hX =>
      obtain ⟨x₀⟩ := hX
      rw [show TotalSpace.proj ∘ u = fun _ ↦ (u x₀).proj from funext fun x ↦ hc x x₀,
        RiemannSurface.degree_const] at hdeg
      exact zero_ne_one hdeg
  -- A finite holomorphic map of degree one is a biholomorphism.
  let P := RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hp hne
  have hP : ⇑P = TotalSpace.proj ∘ u :=
    RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable _ _
  let φ := RiemannSurface.biholomorphOfDegreeEqOne P (hP ▸ hdeg)
  have hφ (x : X) : φ x = (u x).proj := by
    rw [RiemannSurface.biholomorphOfDegreeEqOne_toFun, hP, Function.comp_apply]
  have hproj (y : M) : (u (φ.symm y)).proj = y := by rw [← hφ, φ.apply_symm_apply]
  -- The section `s` reads `u` through the inverse of `φ`.
  let s : Π y, V y := fun y ↦ cast (congrArg V (hproj y)) (u (φ.symm y)).snd
  have hs : (fun y ↦ TotalSpace.mk' ℂ y (s y)) = u ∘ φ.symm :=
    funext fun y ↦ (TotalSpace.mk_cast (hproj y) _).trans (TotalSpace.eta _)
  have hφs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm := φ.symm.mdifferentiable (by simp)
  refine ⟨φ, s, hφ, ?_, ?_, fun x ↦ ?_⟩
  · rw [hs]
    exact hu.comp hφs.contMDiff_real
  · rw [hs]
    exact hhol.comp (isPseudoholomorphic_ofComplexManifold_iff.2 hφs)
  · have := congrFun hs (φ x)
    rw [Function.comp_apply, φ.symm_apply_apply] at this
    exact this.symm

end Projection

end FiniteBundleAtlas

end TauCeti
