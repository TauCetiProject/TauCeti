/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.PartitionOfUnity.ChartCutoffs
public import TauCeti.Geometry.Manifold.VectorBundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep

/-!
# Chart domains of a finite bundle atlas and the dual-density bundle

Let `A` be a finite bundle atlas of a vector bundle `V → M` over a manifold modelled on a real
normed space `E` without boundary. The distributional sections of `V` are read in the charts
`TauCeti.baseSetChart` of the dual-density bundle `V →L |Λ|`: the preferred chart restricted to
the base set of the preferred trivialization of `V →L |Λ|`. That base set is the base set of the
preferred trivialization of `V` inside the preferred chart source, so the domain of chart `i` of
`A` lies, with its closure, in the source of `baseSetChart` at the centre of chart `i`
(`TauCeti.FiniteBundleAtlas.dom_subset_baseSetChart_source`,
`TauCeti.FiniteBundleAtlas.closure_dom_subset_baseSetChart_source`). The center chart sends the
domain onto the image (`TauCeti.FiniteBundleAtlas.image_dualDensityCenterChart_dom`), which lies in
the center chart target (`TauCeti.FiniteBundleAtlas.image_subset_dualDensityCenterChart_target`),
where the two chart inverses agree (`TauCeti.FiniteBundleAtlas.dualDensityCenterChart_symm_apply`).
Restricted to the domain of chart `i`, the center chart has image exactly the image of chart `i`
(`TauCeti.FiniteBundleAtlas.dualDensityDomChart`), and a smooth partition of unity subordinate to
the chart domains gives chart cutoffs along these restricted charts
(`TauCeti.FiniteBundleAtlas.exists_chartCutoffs_dualDensityDomChart`).

A smooth partition of unity subordinate to the chart domains of `A` gives a square chart partition
of the dual-density bundle in these charts and preferred frames
(`TauCeti.FiniteBundleAtlas.dualDensitySquareChartPartition`), and one of `V` itself in the same
charts and the preferred frames of `V` (`TauCeti.FiniteBundleAtlas.squareChartPartition`).
-/

public section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V)

/-- The closure of the domain of chart `i` of `A` lies in the source of the chart `baseSetChart`
of the dual-density bundle at the centre of chart `i`. -/
theorem closure_dom_subset_baseSetChart_source (i : Fin A.n) :
    closure (A.dom i) ⊆ (baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)).source := fun x hx ↦ by
  rw [baseSetChart_source, hom_trivializationAt_baseSet, TauCeti.Density.trivializationAt_eq,
    Trivialization.density_baseSet, TangentBundle.trivializationAt_baseSet]
  exact ⟨A.closure_dom_subset_source i hx, A.closure_dom_subset_baseSet i hx,
    A.closure_dom_subset_source i hx⟩

/-- The domain of chart `i` of `A` lies in the source of the chart `baseSetChart` of the
dual-density bundle at the centre of chart `i`. -/
theorem dom_subset_baseSetChart_source (i : Fin A.n) :
    A.dom i ⊆ (baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)).source :=
  subset_closure.trans (A.closure_dom_subset_baseSetChart_source i)


/-- The preferred base-set chart of the dual-density bundle at the center of atlas chart `i`. -/
noncomputable abbrev dualDensityCenterChart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)

/-- The center chart has the same values as the preferred extended chart. -/
theorem dualDensityCenterChart_apply (i : Fin A.n) (x : M) :
    A.dualDensityCenterChart i x = extChartAt 𝓘(ℝ, E) (A.center i) x :=
  congrFun (coe_baseSetChart (F := F →L[ℝ] ℝ) (I := 𝓘(ℝ, E))
    (fun y ↦ V y →L[ℝ] DensityBundle 𝓘(ℝ, E) M y) (A.center i)) x

/-- The center chart has the same values as the atlas chart. -/
theorem dualDensityCenterChart_apply_eq_chart (i : Fin A.n) (x : M) :
    A.dualDensityCenterChart i x = A.chart i x := by
  simp [dualDensityCenterChart_apply]

/-- The dual-density center chart sends the atlas domain to the atlas image. -/
@[simp]
theorem image_dualDensityCenterChart_dom (i : Fin A.n) :
    A.dualDensityCenterChart i '' A.dom i = A.image i := by
  rw [← A.image_extChartAt_center (𝕜 := ℝ)]
  exact image_congr fun x _ ↦ A.dualDensityCenterChart_apply i x

/-- The atlas image lies in the target of the dual-density center chart. -/
theorem image_subset_dualDensityCenterChart_target (i : Fin A.n) :
    (A.image i : Set E) ⊆ (A.dualDensityCenterChart i).target :=
  A.image_dualDensityCenterChart_dom i ▸ image_subset_iff.2 fun _ hx ↦
    (A.dualDensityCenterChart i).map_source (A.dom_subset_baseSetChart_source i hx)

/-- The inverse of the dual-density center chart agrees with the atlas chart inverse on the
center chart target. -/
theorem dualDensityCenterChart_symm_apply (i : Fin A.n) {y : E}
    (hy : y ∈ (A.dualDensityCenterChart i).target) :
    (A.dualDensityCenterChart i).symm y = (A.chart i).symm y := by
  have hx := (A.dualDensityCenterChart i).map_target hy
  rw [dualDensityCenterChart, baseSetChart_source] at hx
  have hsrc : (A.dualDensityCenterChart i).symm y ∈
      (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
    rw [extChartAt_source]
    exact hx.1
  calc
    _ = (extChartAt 𝓘(ℝ, E) (A.center i)).symm
        (extChartAt 𝓘(ℝ, E) (A.center i) ((A.dualDensityCenterChart i).symm y)) :=
      ((extChartAt 𝓘(ℝ, E) (A.center i)).left_inv hsrc).symm
    _ = _ := by
      rw [extChartAt_baseSetChart_symm _ _ hy]
      simp

/-- The dual-density center chart at the center of chart `i`, restricted to the domain of chart
`i`: its source is `A.dom i` (`TauCeti.FiniteBundleAtlas.dualDensityDomChart_source`) and its
target `A.image i` (`TauCeti.FiniteBundleAtlas.dualDensityDomChart_target`). -/
noncomputable def dualDensityDomChart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  (A.dualDensityCenterChart i).restrOpen (A.dom i) (A.isOpen_dom i)

/-- The restricted center chart has source the domain of chart `i`. -/
@[simp]
theorem dualDensityDomChart_source (i : Fin A.n) :
    (A.dualDensityDomChart i).source = A.dom i := by
  rw [dualDensityDomChart, OpenPartialHomeomorph.restrOpen_source,
    inter_eq_right.2 (A.dom_subset_baseSetChart_source i)]

/-- The restricted center chart has the same values as the preferred extended chart. -/
theorem dualDensityDomChart_apply (i : Fin A.n) (x : M) :
    A.dualDensityDomChart i x = extChartAt 𝓘(ℝ, E) (A.center i) x := by
  rw [dualDensityDomChart, OpenPartialHomeomorph.coe_restrOpen, dualDensityCenterChart_apply]

/-- The restricted center chart has target the image of chart `i`. -/
@[simp]
theorem dualDensityDomChart_target (i : Fin A.n) :
    (A.dualDensityDomChart i).target = A.image i := by
  rw [← (A.dualDensityDomChart i).image_source_eq_target, dualDensityDomChart_source,
    dualDensityDomChart, OpenPartialHomeomorph.coe_restrOpen, image_dualDensityCenterChart_dom]

/-- The restricted center chart lies over the base set of the preferred frame of the dual-density
bundle at the center of chart `i`. -/
theorem dualDensityDomChart_source_subset_baseSet (i : Fin A.n) :
    (A.dualDensityDomChart i).source ⊆ (trivializationAt (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)).baseSet := by
  rw [dualDensityDomChart_source]
  exact (A.dom_subset_baseSetChart_source i).trans (baseSetChart_source_subset _ _)

/-- Chart cutoffs along the restricted center charts, from a smooth partition of unity subordinate
to the chart domains of `A`. Each chart lies over the base set of the preferred frame of the
dual-density bundle at the center of chart `i`, agrees there with the preferred extended chart, and
has target the image of chart `i`. -/
theorem exists_chartCutoffs_dualDensityDomChart [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] :
    ∃ C : ChartCutoffs 𝓘(ℝ, E) M ⊤ (Fin A.n), (∀ i, C.chart i = A.dualDensityDomChart i) ∧
      (∀ i, (C.chart i).source ⊆ (trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)).baseSet) ∧
      (∀ i, ∀ x ∈ (C.chart i).source, C.chart i x = extChartAt 𝓘(ℝ, E) (A.center i) x) ∧
      ∀ i, (C.chart i).target = A.image i := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ A.dom
    A.isOpen_dom fun x _ ↦ by rw [A.iUnion_dom]; exact mem_univ x
  exact ⟨{
    chart := A.dualDensityDomChart
    contMDiffOn_chart := fun i ↦ (contMDiffOn_baseSetChart _ _).mono fun x hx ↦ by
      rw [dualDensityDomChart_source] at hx
      exact A.dom_subset_baseSetChart_source i hx
    contMDiffOn_chart_symm := fun i ↦ (contMDiffOn_baseSetChart_symm _ _).mono fun y hy ↦ by
      rw [dualDensityDomChart_target] at hy
      exact A.image_subset_dualDensityCenterChart_target i hy
    cutoff := fun i ↦ ⟨ρ i, (ρ i).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩
    tsupport_subset := fun i ↦ by rw [dualDensityDomChart_source]; exact hρ i
    isCompact_tsupport := fun i ↦ (A.isCompact_closure_dom i).of_isClosed_subset
      (isClosed_tsupport _) ((hρ i).trans subset_closure)
    finite := fun _ _ ↦ toFinite _
    sum_eq_one := fun z ↦ ρ.sum_eq_one (mem_univ z) }, fun _ ↦ rfl,
    A.dualDensityDomChart_source_subset_baseSet, fun i x _ ↦ A.dualDensityDomChart_apply i x,
    A.dualDensityDomChart_target⟩

/-- The square chart partition of the dual-density bundle given by the dual-density center
charts and preferred frames at the centres of `A`, with cutoffs the normalized square roots of a
smooth partition of unity subordinate to the chart domains of `A`. -/
noncomputable def dualDensitySquareChartPartition [IsManifold 𝓘(ℝ, E) ∞ M]
    (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom) :
    SquareChartPartition (Fin A.n) 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) :=
  SquareChartPartition.ofIsSubordinate A ρ hρ
    (fun i ↦
      { chart := A.dualDensityCenterChart i
        trivialization := trivializationAt (F →L[ℝ] ℝ)
          (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
        contMDiffOn_chart := contMDiffOn_baseSetChart _ _
        source_subset := baseSetChart_source_subset _ _ })
    (fun _ ↦ contMDiffOn_baseSetChart_symm _ _) A.dom_subset_baseSetChart_source

/-- The source of the dual-density center chart lies in the base set of the preferred
trivialization of `V` at the centre. -/
theorem dualDensityCenterChart_source_subset_baseSet (i : Fin A.n) :
    (A.dualDensityCenterChart i).source ⊆ (trivializationAt F V (A.center i)).baseSet :=
  fun _ hx ↦ (baseSetChart_source_subset _ _ hx).1

/-- The square chart partition of `V` with the charts and cutoffs of
`A.dualDensitySquareChartPartition ρ hρ` and the preferred frames of `V` at the centres of `A`.
Its localizations of the tests of `V` pair with the localizations, along
`A.dualDensitySquareChartPartition ρ hρ`, of the distributional sections of `V`. -/
noncomputable def squareChartPartition [IsManifold 𝓘(ℝ, E) ∞ M]
    (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom) :
    SquareChartPartition (Fin A.n) 𝓘(ℝ, E) F V :=
  SquareChartPartition.ofIsSubordinate A ρ hρ
    (fun i ↦
      { chart := A.dualDensityCenterChart i
        trivialization := trivializationAt F V (A.center i)
        contMDiffOn_chart := contMDiffOn_baseSetChart _ _
        source_subset := A.dualDensityCenterChart_source_subset_baseSet i })
    (fun _ ↦ contMDiffOn_baseSetChart_symm _ _) A.dom_subset_baseSetChart_source

section DualDensitySquareChartPartition

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  (ρ : SmoothPartitionOfUnity (Fin A.n) 𝓘(ℝ, E) M univ) (hρ : ρ.IsSubordinate A.dom) (i : Fin A.n)

@[simp]
theorem dualDensitySquareChartPartition_chartData_chart :
    ((A.dualDensitySquareChartPartition ρ hρ).chartData i).chart = A.dualDensityCenterChart i := by
  rw [dualDensitySquareChartPartition, SquareChartPartition.ofIsSubordinate_chartData]

@[simp]
theorem dualDensitySquareChartPartition_chartData_trivialization :
    ((A.dualDensitySquareChartPartition ρ hρ).chartData i).trivialization =
      trivializationAt (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i) := by
  rw [dualDensitySquareChartPartition, SquareChartPartition.ofIsSubordinate_chartData]

@[simp]
theorem dualDensitySquareChartPartition_cutoff :
    (A.dualDensitySquareChartPartition ρ hρ).cutoff = ρ.sqrtNormalized := by
  rw [dualDensitySquareChartPartition, SquareChartPartition.ofIsSubordinate_cutoff]

/-- At a point of the target of the `i`-th chart of `A.dualDensitySquareChartPartition ρ hρ`
outside the image of chart `i` of `A`, the `i`-th cutoff of the partition, read in the chart,
vanishes: it is supported in the domain of chart `i`. -/
theorem dualDensitySquareChartPartition_cutoff_symm_eq_zero {y : E}
    (hyc : y ∈ ((A.dualDensitySquareChartPartition ρ hρ).chartData i).chart.target)
    (hy : y ∉ A.image i) :
    (A.dualDensitySquareChartPartition ρ hρ).cutoff i
      (((A.dualDensitySquareChartPartition ρ hρ).chartData i).chart.symm y) = 0 := by
  rw [dualDensitySquareChartPartition_chartData_chart] at hyc ⊢
  rw [dualDensitySquareChartPartition_cutoff]
  by_contra h
  have hx := hρ.tsupport_sqrtNormalized_subset i (subset_tsupport (ρ.sqrtNormalized i) h)
  have hc : A.chart i ((A.dualDensityCenterChart i).symm y) = y :=
    (A.dualDensityCenterChart_apply_eq_chart i _).symm.trans
      ((A.dualDensityCenterChart i).right_inv hyc)
  exact hy (A.mem_image.2 ⟨_, hx, hc⟩)

@[simp]
theorem squareChartPartition_chartData_chart :
    ((A.squareChartPartition ρ hρ).chartData i).chart = A.dualDensityCenterChart i := by
  rw [squareChartPartition, SquareChartPartition.ofIsSubordinate_chartData]

@[simp]
theorem squareChartPartition_chartData_trivialization :
    ((A.squareChartPartition ρ hρ).chartData i).trivialization =
      trivializationAt F V (A.center i) := by
  rw [squareChartPartition, SquareChartPartition.ofIsSubordinate_chartData]

@[simp]
theorem squareChartPartition_cutoff :
    (A.squareChartPartition ρ hρ).cutoff = ρ.sqrtNormalized := by
  rw [squareChartPartition, SquareChartPartition.ofIsSubordinate_cutoff]

/-- The partitions `A.squareChartPartition ρ hρ` and `A.dualDensitySquareChartPartition ρ hρ`
read their cutoffs in the same charts. -/
theorem chartCutoff_squareChartPartition_apply (y : E) :
    (A.squareChartPartition ρ hρ).chartCutoff i y =
      (A.dualDensitySquareChartPartition ρ hρ).chartCutoff i y := by
  by_cases hy : y ∈ (A.dualDensityCenterChart i).target
  · rw [SquareChartPartition.chartCutoff_apply_of_mem _ (by simpa using hy),
      SquareChartPartition.chartCutoff_apply_of_mem _ (by simpa using hy)]
    simp
  · rw [SquareChartPartition.chartCutoff_apply_of_notMem _ (by simpa using hy),
      SquareChartPartition.chartCutoff_apply_of_notMem _ (by simpa using hy)]

end DualDensitySquareChartPartition

end TauCeti.FiniteBundleAtlas
