/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.FiberBundle.ChartedSpaceProd
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The bundle charts of the total space of a finite bundle atlas

Let `A` be a finite bundle atlas of a fibre bundle `V` with model fibre `F` over a manifold `M`
modelled on `E`. Chart `i` of `M` and the trivialization of chart `i` of `V` together parametrize
the part of the total space of `V` over the domain of chart `i` by `E × F`: the **bundle chart**
`A.totalSpaceChart i (z, w)` is the point with fibre coordinate `w`, in the trivialization of chart
`i`, over the point with coordinate `z` in chart `i`.

* Over the chart image, the bundle chart is the inverse of a chart of the total space charted over
  the product `E × F` (`TauCeti.chartedSpaceTotalSpaceProd`), so for a smooth vector bundle over a
  smooth manifold it is a local diffeomorphism
  (`TauCeti.FiniteBundleAtlas.isLocalDiffeomorphAt_totalSpaceChart`).
* On the overlap of two charts, two bundle charts differ by `(z, w) ↦ (τ z, g z w)`, for the chart
  transition `τ` and the coordinate change `g` of the vector bundle read in a chart
  (`TauCeti.FiniteBundleAtlas.totalSpaceChart_transition_coordChangeL`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.totalSpaceChart`: the bundle charts of the total space.

## Main results

* `TauCeti.FiniteBundleAtlas.injOn_totalSpaceChart`: a bundle chart is injective over the chart
  image.
* `TauCeti.FiniteBundleAtlas.chartTangentHom_mfderiv_mk`: in a bundle chart, the differential of a
  section whose reading has the derivative `D` is `(id, D)`.
* `TauCeti.FiniteBundleAtlas.totalSpaceChart_eq_chartAt_symm`: over the chart image, a bundle chart
  is the inverse of a chart of the total space.
* `TauCeti.FiniteBundleAtlas.totalSpaceChart_transition_coordChangeL`: the change of bundle chart.
* `TauCeti.FiniteBundleAtlas.isLocalDiffeomorphAt_totalSpaceChart`: the bundle charts are local
  diffeomorphisms over the chart images.
* `TauCeti.FiniteBundleAtlas.totalSpaceChart_coord`,
  `TauCeti.FiniteBundleAtlas.continuousOn_totalSpaceChart`,
  `TauCeti.FiniteBundleAtlas.contMDiffAt_totalSpaceChart`: the bundle charts carry the readings of
  sections back to the sections, and are continuous and `C^n`, over the part of the chart target
  over which the bundle is trivialized.
* `TauCeti.FiniteBundleAtlas.extend_chartAt_mk_chart_symm`,
  `TauCeti.FiniteBundleAtlas.extend_chartAt_comp_mk_comp_extend_symm`,
  `TauCeti.FiniteBundleAtlas.mk_mem_chartAt_source`,
  `TauCeti.FiniteBundleAtlas.mk_extend_symm_mem_chartAt_source`: a section read in the chart of the
  total space over chart `i`, and the vectors in the source of that chart.
* `TauCeti.FiniteBundleAtlas.fderivWithin_extChartAt_mk_chart_symm`: the differential of a section
  read in the preferred charts.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace FiniteBundleAtlas

/-! ### The bundle charts -/

section Chart

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, Zero (V x)] [FiberBundle F V]
  (A : FiniteBundleAtlas E M F V)

/-- The `i`th **bundle chart** of the total space of `V`: `(z, w)` is the point with fibre
coordinate `w`, in the trivialization of chart `i`, over the point with coordinate `z` in chart
`i`. -/
def totalSpaceChart (i : Fin A.n) (p : E × F) : TotalSpace F V :=
  ⟨(A.chart i).symm p.1, (A.triv i).symm ((A.chart i).symm p.1) p.2⟩

theorem totalSpaceChart_def (i : Fin A.n) (p : E × F) :
    A.totalSpaceChart i p = ⟨(A.chart i).symm p.1, (A.triv i).symm ((A.chart i).symm p.1) p.2⟩ :=
  (rfl)

@[simp]
theorem totalSpaceChart_proj (i : Fin A.n) (p : E × F) :
    (A.totalSpaceChart i p).proj = (A.chart i).symm p.1 :=
  (rfl)

/-- Over the chart image, the trivialization of chart `i` reads the point `A.totalSpaceChart i p`
as `p.2`. -/
@[simp]
theorem triv_totalSpaceChart {i : Fin A.n} {p : E × F} (hp : p.1 ∈ A.image i) :
    A.triv i (A.totalSpaceChart i p) = ((A.chart i).symm p.1, p.2) :=
  (A.triv i).apply_mk_symm (A.dom_subset_baseSet i (A.symm_mem_dom hp)) p.2

/-- A bundle chart is injective over the chart image. -/
theorem injOn_totalSpaceChart (i : Fin A.n) :
    InjOn (A.totalSpaceChart i) ((A.image i : Set E) ×ˢ univ) := by
  rintro ⟨z, w⟩ ⟨hz, -⟩ ⟨z', w'⟩ ⟨hz', -⟩ h
  have h' := congrArg (A.triv i) h
  rw [A.triv_totalSpaceChart hz, A.triv_totalSpaceChart hz', Prod.mk.injEq] at h'
  have ht := (A.image_subset_target_inter_preimage_baseSet i hz).1
  have ht' := (A.image_subset_target_inter_preimage_baseSet i hz').1
  rw [Prod.mk.injEq]
  exact ⟨(A.chart i).symm.injOn ht ht' h'.1, h'.2⟩

/-- Over the chart image, the bundle chart `i` is the inverse of the chart of the total space at
the zero vector over the centre of chart `i`. -/
theorem totalSpaceChart_eq_chartAt_symm {i : Fin A.n} {p : E × F} (hp : p.1 ∈ A.image i) :
    letI := chartedSpaceTotalSpaceProd E F V
    A.totalSpaceChart i p =
      (chartAt (E × F) (⟨A.center i, 0⟩ : TotalSpace F V)).symm p := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hp)
  rw [chartedSpaceTotalSpaceProd_chartAt]
  simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply]
  exact (A.triv i).mk_symm hb p.2

/-- The point `p` lies in the target of the chart of the total space at the zero vector over the
centre of chart `i` when `p.1` lies in the chart image. -/
theorem mem_chartAt_target_of_mem_image {i : Fin A.n} {p : E × F} (hp : p.1 ∈ A.image i) :
    letI := chartedSpaceTotalSpaceProd E F V
    p ∈ (chartAt (E × F) (⟨A.center i, 0⟩ : TotalSpace F V)).target := by
  have hs := A.image_subset_target_inter_preimage_baseSet i hp
  rw [chartedSpaceTotalSpaceProd_chartAt]
  simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.refl_target, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
    Trivialization.target_eq]
  exact ⟨hs.1, hs.2⟩

/-- Over the domain of chart `i`, the bundle chart `i` carries the chart coordinate of the base
point and the fibre coordinate in the trivialization of chart `i` of a point back to that point. -/
@[simp]
theorem totalSpaceChart_chart_triv {i : Fin A.n} {y : TotalSpace F V} (hy : y.proj ∈ A.dom i) :
    A.totalSpaceChart i (A.chart i y.proj, (A.triv i y).2) = y := by
  have hb := A.dom_subset_baseSet i hy
  have hy' : (A.triv i y).1 = y.proj := (A.triv i).coe_fst' hb
  rw [totalSpaceChart_def, (A.chart i).left_inv (A.dom_subset_chart_source i hy),
    (A.triv i).mk_symm hb, ← hy']
  exact (A.triv i).symm_apply_apply ((A.triv i).mem_source.2 hb)

/-- Over the domain of chart `i`, the bundle chart `i` carries the reading of a section in chart `i`
back to the section. -/
@[simp]
theorem totalSpaceChart_chart_coord {s : Π x, V x} {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    A.totalSpaceChart i (A.chart i x, A.coord i s (A.chart i x)) = ⟨x, s x⟩ := by
  rw [A.coord_chart s hx]
  exact A.totalSpaceChart_chart_triv (y := ⟨x, s x⟩) hx

/-- The bundle chart `i` carries the reading of a section at `y` back to the section, at every `y`
over which `V` is trivialized in chart `i`. -/
theorem totalSpaceChart_coord {i : Fin A.n} (s : ∀ x, V x) {y : E}
    (hy : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    A.totalSpaceChart i (y, A.coord i s y) = ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩ := by
  rw [totalSpaceChart_def, A.coord_def, (A.triv i).symm_apply_apply_mk hy]

/-- The bundle chart `i` is continuous over the part of the target of chart `i` over which `V` is
trivialized. -/
theorem continuousOn_totalSpaceChart (i : Fin A.n) :
    ContinuousOn (A.totalSpaceChart i)
      (((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) ×ˢ univ) := by
  have h : ContinuousOn (fun z : E × F ↦ ((A.chart i).symm z.1, z.2))
      (((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) ×ˢ univ) :=
    ((A.chart i).continuousOn_symm.comp continuousOn_fst
      (mapsTo_fst_prod.mono_right inter_subset_left)).prodMk continuousOn_snd
  exact ((A.triv i).continuousOn_symm.comp h fun z hz ↦ ⟨hz.1.2, mem_univ _⟩).congr
    fun z _ ↦ A.totalSpaceChart_def i z

/-- The vectors over the points of the source of chart `i` over which `V` is trivialized lie in the
source of the chart of the total space at the zero vector over the centre of chart `i`, for the
model `ModelProd E F`. -/
theorem mk_mem_chartAt_source (i : Fin A.n) {x : M} (hx : x ∈ (A.chart i).source)
    (hxb : x ∈ (A.triv i).baseSet) (v : V x) :
    TotalSpace.mk' F x v ∈
      (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).source := by
  have h₁ := (A.triv i).coe_fst' (x := ⟨x, v⟩) hxb
  simp only [FiberBundle.chartedSpace_chartAt, mfld_simps]
  exact ⟨(A.triv i).mem_source.2 hxb, by rwa [h₁]⟩

end Chart

section ExtendedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [∀ x, Zero (V x)]
  [FiberBundle F V] (A : FiniteBundleAtlas E M F V)

/-- The extended chart of the total space at the zero vector over the centre of chart `i` reads the
section `s` over the point with coordinate `y` in chart `i` as `(y, A.coord i s y)`, at every `y`
over which `V` is trivialized in chart `i`. -/
theorem extend_chartAt_mk_chart_symm (s : ∀ x, V x) (i : Fin A.n) {y : E}
    (hy : y ∈ (A.chart i).target) (hyb : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).extend (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (TotalSpace.mk' F ((A.chart i).symm y) (s ((A.chart i).symm y))) = (y, A.coord i s y) := by
  have h₁ := (A.triv i).coe_fst' (x := ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩) hyb
  refine Prod.ext ?_ ?_
  · simp only [FiberBundle.chartedSpace_chartAt, mfld_simps]
    rw [h₁, (A.chart i).right_inv hy]
  · simp only [FiberBundle.chartedSpace_chartAt, A.coord_def, mfld_simps]

omit [NormedSpace ℝ F] in
/-- Over the image of chart `i`, the values of a section lie in the source of the chart of the total
space at the zero vector over the centre of chart `i`. -/
theorem mk_extend_symm_mem_chartAt_source {i : Fin A.n} {y : E} (hy : y ∈ A.image i)
    (s : ∀ x, V x) : TotalSpace.mk' F (((A.chart i).extend 𝓘(ℝ, E)).symm y)
      (s (((A.chart i).extend 𝓘(ℝ, E)).symm y)) ∈
        (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).source := by
  obtain ⟨hyt, hyb⟩ := A.image_subset_target_inter_preimage_baseSet i hy
  simp only [mfld_simps]
  exact A.mk_mem_chartAt_source i ((A.chart i).map_target hyt) hyb _

/-- Over the image of chart `i`, a section `s`, as a map to the total space, reads as
`y ↦ (y, A.coord i s y)` in the extended chart `i` and the extended chart of the total space at the
zero vector over the centre of chart `i`. -/
theorem extend_chartAt_comp_mk_comp_extend_symm {i : Fin A.n} {y : E} (hy : y ∈ A.image i)
    (s : ∀ x, V x) :
    ((chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)).extend
      (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∘ (fun x ↦ TotalSpace.mk' F x (s x)) ∘
        ((A.chart i).extend 𝓘(ℝ, E)).symm) y = (y, A.coord i s y) := by
  obtain ⟨hyt, hyb⟩ := A.image_subset_target_inter_preimage_baseSet i hy
  simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, id_eq] using A.extend_chartAt_mk_chart_symm s i hyt hyb

/-- In the preferred charts at the centre of chart `i` and at the zero vector over it, the
differential of a section `s`, as a map to the total space, is `(id, d(A.coord i s))` at every point
over which `V` is trivialized in chart `i` and at which the reading of `s` is differentiable. -/
theorem fderivWithin_extChartAt_mk_chart_symm {s : ∀ x, V x} {i : Fin A.n} {y : E}
    (hy : y ∈ (A.chart i).target) (hyb : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (hs : DifferentiableAt ℝ (A.coord i s) y) :
    fderivWithin ℝ (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (⟨A.center i, 0⟩ : TotalSpace F V) ∘
        (fun x ↦ TotalSpace.mk' F x (s x)) ∘ (extChartAt 𝓘(ℝ, E) (A.center i)).symm)
        (extChartAt 𝓘(ℝ, E) (A.center i)).target y =
      (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (A.coord i s) y) := by
  rw [fderivWithin_of_mem_nhds ((isOpen_extChartAt_target _).mem_nhds (by simpa using hy))]
  refine (((hasFDerivAt_id y).prodMk hs.hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).mem_nhds
    ⟨hy, hyb⟩] with z hz
  exact A.extend_chartAt_mk_chart_symm s i hz.1 hz.2

/-- **The differential of a section in a bundle chart.** In chart `i`, the differential of a section
`s`, as a map to the total space, at the point with coordinate `y`, where its reading has the
derivative `D`, is `(id, D)`. In particular the section is differentiable at that point. -/
theorem chartTangentHom_mfderiv_mk [IsManifold 𝓘(ℝ, E) 1 M] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] (A : FiniteBundleAtlas E M F V) {i : Fin A.n} {y : E}
    (hy : y ∈ A.image i) {s : ∀ x, V x} {D : E →L[ℝ] F} (hD : HasFDerivAt (A.coord i s) D y) :
    chartTangentHom 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (A.chart i)
      (chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V))
        (fun x ↦ TotalSpace.mk' F x (s x))
        (fun x ↦ mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x) y =
          (ContinuousLinearMap.id ℝ E).prod D := by
  have : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1 (TotalSpace F V) :=
    Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ, E)) F V
  have hyt' : y ∈ ((A.chart i).extend 𝓘(ℝ, E)).target := by
    simpa only [mfld_simps] using (A.image_subset_target_inter_preimage_baseSet i hy).1
  have hex : ((A.chart i).extend 𝓘(ℝ, E)).symm y = (A.chart i).symm y := by
    simp only [mfld_simps]
  -- The section is differentiable at the point: near it, its reading in the trivialization of
  -- chart `i` is the reading `A.coord i s` composed with the chart.
  have hx := A.symm_mem_dom hy
  have hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x))
      ((A.chart i).symm y) := by
    refine ((A.triv i).mdifferentiableAt_section_iff 𝓘(ℝ, E) s (A.dom_subset_baseSet i hx)).2 ?_
    have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (A.coord i s ∘ A.chart i) ((A.chart i).symm y) :=
      hD.differentiableAt.mdifferentiableAt.comp_of_eq _
        (mdifferentiableAt_atlas (chart_mem_atlas E (A.center i))
          (A.dom_subset_chart_source i hx))
        ((A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hy).1)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(A.isOpen_dom i).mem_nhds hx] with z hz using (A.coord_chart s hz).symm
  rw [chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas (A.center i))
    (IsManifold.chart_mem_maximalAtlas (⟨A.center i, 0⟩ : TotalSpace F V))
    (mem_interior_iff_mem_nhds.2 (((A.chart i).isOpen_extend_target (I := 𝓘(ℝ, E))).mem_nhds hyt'))
    (A.mk_extend_symm_mem_chartAt_source hy s) (hex ▸ hs)]
  refine (HasFDerivAt.congr_of_eventuallyEq ((hasFDerivAt_id y).prodMk hD) ?_).fderiv
  filter_upwards [(A.image i).isOpen.mem_nhds hy] with z hz
  exact A.extend_chartAt_comp_mk_comp_extend_symm hz s

end ExtendedChart

/-! ### Changes of bundle chart -/

section CoordChange

variable {E : Type*} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- **Change of bundle chart.** On the overlap of charts `i` and `j`, the bundle chart `j` is the
bundle chart `i` composed with `(z, w) ↦ (τ z, g z w)`, for the chart transition `τ` from chart `j`
to chart `i` and the coordinate change `g` from the trivialization of chart `j` to that of chart
`i`, read in chart `j`. -/
theorem totalSpaceChart_transition_coordChangeL {i j : Fin A.n} {p : E × F}
    (hp : p.1 ∈ A.overlap i j) :
    A.totalSpaceChart i (A.transition i j p.1,
        (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm p.1) p.2) =
      A.totalSpaceChart j p := by
  have hx := A.symm_mem_baseSet_inter_of_mem_overlap hp
  have hsymm : (A.chart i).symm (A.transition i j p.1) = (A.chart j).symm p.1 := by
    rw [transition_eq_symm_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      (A.chart i).left_inv (A.dom_subset_chart_source i (A.symm_mem_dom_of_mem_overlap hp).1)]
  rw [totalSpaceChart_def, totalSpaceChart_def, hsymm,
    (A.triv j).coordChangeL_apply (R := ℝ) (A.triv i) ⟨hx.2, hx.1⟩,
    (A.triv i).symm_apply_apply_mk hx.1]

end CoordChange

/-! ### Smoothness -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (A : FiniteBundleAtlas E M F V)

/-- The bundle charts are local diffeomorphisms over the chart images. -/
theorem isLocalDiffeomorphAt_totalSpaceChart {i : Fin A.n} {p : E × F} (hp : p.1 ∈ A.image i) :
    letI := chartedSpaceTotalSpaceProd E F V
    IsLocalDiffeomorphAt 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) ∞ (A.totalSpaceChart i) p := by
  let _ := chartedSpaceTotalSpaceProd E F V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := E) (E' := F) (n := ∞)
    (M := TotalSpace F V)
  have h := OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    (chartAt (E × F) (⟨A.center i, 0⟩ : TotalSpace F V)) (I := 𝓘(ℝ, E × F))
    (n := ∞) (IsManifold.chart_mem_maximalAtlas _) (A.mem_chartAt_target_of_mem_image hp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((A.image i).isOpen.prod isOpen_univ).mem_nhds
    (mem_prod.2 ⟨hp, mem_univ p.2⟩)] with p' hp'
  exact A.totalSpaceChart_eq_chartAt_symm hp'.1

end Smooth

section ContMDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The bundle chart `i` of a `C^n` vector bundle is `C^n` at the points over the part of the target
of chart `i` over which `V` is trivialized. -/
theorem contMDiffAt_totalSpaceChart {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]
    [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] {i : Fin A.n} {z : E × F}
    (hz : z.1 ∈ (A.chart i).target) (hzb : (A.chart i).symm z.1 ∈ (A.triv i).baseSet) :
    ContMDiffAt 𝓘(ℝ, E × F) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (A.totalSpaceChart i) z := by
  have h₁ : ContMDiffAt 𝓘(ℝ, E × F) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      (fun z : E × F ↦ ((A.chart i).symm z.1, z.2)) z :=
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := n) (x := A.center i)).contMDiffAt
      ((A.chart i).open_target.mem_nhds hz)).comp _ contDiff_fst.contMDiff.contMDiffAt).prodMk
        contDiff_snd.contMDiff.contMDiffAt
  have h₂ := (((A.triv i).contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := n)).contMDiffAt
    ((A.triv i).open_target.mem_nhds ((A.triv i).mem_target.2 hzb))).comp z h₁
  refine h₂.congr_of_eventuallyEq ?_
  have ho := (((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).prod
    (isOpen_univ (X := F))).mem_nhds (x := z) ⟨⟨hz, hzb⟩, mem_univ _⟩
  filter_upwards [ho] with z' hz'
  exact (A.totalSpaceChart_def i z').trans ((A.triv i).mk_symm hz'.1.2 z'.2)

end ContMDiff

end FiniteBundleAtlas

end TauCeti
