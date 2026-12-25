/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
import TauCeti.Analysis.Sobolev.GraphStep.Local
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Examples
import TauCeti.Analysis.Sobolev.Wkp.IteratedGraph
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Represents

/-!
# Continuous `W^{1,p}` sections are Sobolev maps into the total space

Let `V → M` be a `C¹` real vector bundle with finite-dimensional fibre over a manifold `M` with a
finite bundle atlas `A`. A section `s` of `V` can be measured in two ways: it may represent an
element of the Banach space `W^{1,p}(V)`, the space `TauCeti.SobolevSection A volume p 1` built from
the charts of `A`, and the map `x ↦ (x, s x)` from `M` to the total space of `V` may lie in the
class `W^{1,p}_loc(M, V)` of Sobolev maps between manifolds, `TauCeti.IsSobolevMap`. For a
continuous section the two conditions agree
(`TauCeti.isSobolevMap_mk_iff_exists_represents`). So composing sections of a bundle with smooth
maps from its total space gives Sobolev maps, and conversely. The exponential charts of spaces of
Sobolev maps are obtained in this way.

The local condition on the chart images `A.image i`, on which `W^{1,p}(V)` is defined, gives the
global integrability because the reading of `s` in chart `i` is Sobolev on an open set containing
the compact closure of `A.image i`.

## Main results

* `TauCeti.isSobolevMap_mk_iff_forall_memW1pLoc_coord`: `x ↦ (x, s x)` is a Sobolev map if and only
  if it is continuous and the chart readings of `s` are in `W^{1,p}_loc` of the chart images.
* `TauCeti.isSobolevMap_mk_iff_exists_represents`: this holds if and only if `s` is continuous and
  represents an element of `W^{1,p}(V)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (Sobolev spaces of sections and of maps).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ENNReal Topology

universe u

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V) {p : ℝ≥0∞} {s : ∀ x, V x}

/-- The chart of the total space over chart `i` of the atlas. -/
private def totalChart (i : Fin A.n) : OpenPartialHomeomorph (TotalSpace F V) (ModelProd E F) :=
  chartAt (ModelProd E F) (⟨A.center i, 0⟩ : TotalSpace F V)

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] in
/-- On an open set of chart `i` of `M` over which `V` is trivialized, the reading of the map
`x ↦ (x, s x)` in the charts of `M` and of the total space is `y ↦ (y, A.coord i s y)`. -/
private theorem totalChart_comp (i : Fin A.n) {y : E} (hy : y ∈ (A.chart i).target)
    (hyb : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    (totalChart A i).extend (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (TotalSpace.mk' F ((A.chart i).symm y) (s ((A.chart i).symm y))) = (y, A.coord i s y) := by
  have h₁ := (A.triv i).coe_fst' (x := ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩) hyb
  refine Prod.ext ?_ ?_
  · simp only [totalChart, FiberBundle.chartedSpace_chartAt, mfld_simps]
    rw [h₁, (A.chart i).right_inv hy]
  · simp only [totalChart, FiberBundle.chartedSpace_chartAt, A.coord_def, mfld_simps]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] in
private theorem mk_mem_totalChart_source (i : Fin A.n) {x : M} (hx : x ∈ (A.chart i).source)
    (hxb : x ∈ (A.triv i).baseSet) (v : V x) :
    TotalSpace.mk' F x v ∈ (totalChart A i).source := by
  have h₁ := (A.triv i).coe_fst' (x := ⟨x, v⟩) hxb
  simp only [totalChart, FiberBundle.chartedSpace_chartAt, mfld_simps]
  exact ⟨(A.triv i).mem_source.2 hxb, by rwa [h₁]⟩

/-- The reading in chart `i` of a section which is a Sobolev map into the total space is in the
Euclidean class on the part of the chart target over which the bundle is trivialized. -/
private theorem memW1pLoc_coord_of_isSobolevMap
    (hs : IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) :
    MemW1pLoc p ⟨(A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet,
      (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet⟩ (A.coord i s) := by
  have h := hs.memW1pLoc_extend_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas (A.center i)) (e' := totalChart A i)
    (IsManifold.chart_mem_maximalAtlas _)
  refine (h.clm_comp (ContinuousLinearMap.snd ℝ E F)).congr_mono (fun y hy ↦ ?_) ?_
  · have := totalChart_comp A (s := s) i hy.1 hy.2
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, id_eq]
    exact (congrArg Prod.snd this).symm
  · refine interior_maximal (fun y hy ↦ ?_)
      ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    simp only [mfld_simps]
    exact ⟨hy.1, mk_mem_totalChart_source A i ((A.chart i).map_target hy.1) hy.2 _⟩

/-- **Sobolev maps into the total space, in charts.** The map `x ↦ (x, s x)` defined by a section
`s` is in `W^{1,p}_loc(M, V)` if and only if it is continuous and the reading of `s` in each chart
`i` is in `W^{1,p}_loc` of the chart image. -/
theorem isSobolevMap_mk_iff_forall_memW1pLoc_coord :
    IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p (fun x ↦ TotalSpace.mk' F x (s x)) ↔
      Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        ∀ i, MemW1pLoc p (A.image i) (A.coord i s) := by
  have := A.t2Space
  refine ⟨fun hs ↦ ⟨hs.continuous, fun i ↦ (memW1pLoc_coord_of_isSobolevMap A hs i).mono
    fun y hy ↦ A.closure_image_subset_target_inter_preimage_baseSet i (subset_closure hy)⟩,
    fun ⟨hc, hs⟩ ↦ isSobolevMap_iff_forall_mem_maximalAtlas.2 ⟨hc, fun e he e' he' ↦
      memW1pLoc_extend_comp_extend_symm_of_forall_exists hc he he' fun x _ ↦ ?_⟩⟩
  -- Near `x` use the chart `i` of `M`, restricted to its domain, and the chart over it.
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hint : interior (A.dom i) = A.dom i := (A.isOpen_dom i).interior_eq
  refine ⟨(A.chart i).restr (A.dom i),
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _) (A.isOpen_dom i),
    totalChart A i, IsManifold.chart_mem_maximalAtlas _, ?_, mk_mem_totalChart_source A i
      (A.dom_subset_chart_source i hx) (A.dom_subset_baseSet i hx) _, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hint]
    exact ⟨A.dom_subset_chart_source i hx, hx⟩
  · have hsub {y : E} (hy : y ∈ interior ((((A.chart i).restr (A.dom i)).extend 𝓘(ℝ, E)).target ∩
        (((A.chart i).restr (A.dom i)).extend 𝓘(ℝ, E)).symm ⁻¹'
          ((fun x ↦ TotalSpace.mk' F x (s x)) ⁻¹' (totalChart A i).source))) :
        y ∈ (A.chart i).target ∧ (A.chart i).symm y ∈ A.dom i := by
      have := (interior_subset hy).1
      simpa only [OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.restr_target, hint,
        mfld_simps] using this
    refine ((memW1pLoc_id p (A.image i)).prodMk (hs i)).congr_mono (fun y hy ↦ ?_) fun y hy ↦ ?_
    · have hy' := hsub hy
      simpa only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.restr_symm_apply, modelWithCornersSelf_coe_symm, id_eq] using
        totalChart_comp A (s := s) i hy'.1 (A.dom_subset_baseSet i hy'.2)
    · have hy' := hsub hy
      exact A.mem_image.2 ⟨_, hy'.2, (A.chart i).right_inv hy'.1⟩

variable [Fact (1 ≤ p)]

/-- **Continuous `W^{1,p}` sections are Sobolev maps into the total space.** The map `x ↦ (x, s x)`
defined by a section `s` is in `W^{1,p}_loc(M, V)` if and only if it is continuous and `s`
represents an element of the Banach space `W^{1,p}(V)` of the finite bundle atlas `A`. -/
theorem isSobolevMap_mk_iff_exists_represents :
    IsSobolevMap 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p (fun x ↦ TotalSpace.mk' F x (s x)) ↔
      Continuous (fun x ↦ TotalSpace.mk' F x (s x)) ∧
        ∃ w : SobolevSection A volume p 1, w.Represents s := by
  have := A.t2Space
  refine ⟨fun hs ↦ ⟨hs.continuous, ?_⟩, fun ⟨hc, w, hw⟩ ↦
    (isSobolevMap_mk_iff_forall_memW1pLoc_coord A).2 ⟨hc, fun i ↦ ?_⟩⟩
  · -- The components of the reading are Sobolev functions, since the reading is in the local class
    -- near the compact closure of the chart image.
    refine SobolevSection.exists_represents_iff_forall_exists_value_ae_eq.2 fun i j ↦
      memWkp_iff_exists_wkp_value_ae_eq.1 ?_
    exact ((memW1pLoc_coord_of_isSobolevMap A hs i).memWkp_one (A.isCompact_closure_image i)
      (A.closure_image_subset_target_inter_preimage_baseSet i)).clm_comp
        (LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j))
  · exact (memW1pLoc_iff.2 ⟨(Lp.memLp _).memLpLoc, _,
      A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i w,
      (Lp.memLp _).memLpLoc⟩).congr_ae (hw i)

end TauCeti
