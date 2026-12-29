/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartEstimates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Smooth extensions for rectification
-/

section

public section

open Function Set Filter Topology
open scoped ContDiff Manifold

/-- A smooth map on an open neighbourhood of a compact set can be represented near that
set by a globally smooth map with compact support contained in the same neighbourhood. -/
theorem IsCompact.exists_contMDiff_eq_nhds_tsupport_subset
    {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {f : M → V} (hf : ContMDiffOn I 𝓘(ℝ, V) ∞ f W) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ g =ᶠ[𝓝ˢ K] f ∧
      HasCompactSupport g ∧ tsupport g ⊆ W := by
  obtain ⟨χ, hχ, hone, hc, hs, _⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset I hW hKW
  let g : M → V := fun x => χ x • f x
  have hgs : tsupport g ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact mem_support.mpr fun hz => mem_support.mp hx (by simp [g, hz])
  refine ⟨g, hf.contMDiff_smul_of_tsupport_subset hW hχ.contMDiffOn hs, ?_,
    hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hgs, hgs.trans hs⟩
  filter_upwards [hone] with x hx
  simp [g, hx]

end

end

section

public section

open Set Filter Function Topology AbstractSimplicialComplex
open scoped ContDiff Manifold

namespace TauCeti

variable {ι E H M V : Type*} [Finite ι] [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K : AbstractSimplicialComplex ι}
  {f : Realization K → M} {x₀ : M}

/-- The extended chart admits a global smooth representative on the image of its chart
subcomplex. The compactly supported inverse-chart extension represents the ambient embedding
throughout the chart patch, and the extended cutoff is exactly zero off the active region. -/
theorem exists_extensions_for_chart_rectification (hf : Continuous f)
    {B U : Set E} (hBc : IsCompact (closure B)) (hBT : closure B ⊆ (extChartAt I x₀).target)
    (hUc : IsCompact U) (hUT : U ⊆ (extChartAt I x₀).target)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ01 : MapsTo θ univ (Icc 0 1)) (hθB : support θ ⊆ B)
    {e : M → V} (he : ContMDiff I 𝓘(ℝ, V) ∞ e) :
    Nonempty (AmbientChartData I ∞ f x₀ B U θ e) := by
  let φ := extChartAt I x₀
  have hO : IsOpen φ.source := isOpen_extChartAt_source x₀
  have hφ : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    simpa only [φ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞))
  have hcK : IsCompact (range (f ∘ (chartMap I f x₀).realizationMap)) :=
    isCompact_range (hf.comp (chartMap I f x₀).realizationMap.continuous)
  have hKsub : range (f ∘ (chartMap I f x₀).realizationMap) ⊆ φ.source := by
    rintro _ ⟨y, rfl⟩
    exact apply_realizationMap_chartMap_mem_extChartAt_source y
  obtain ⟨a, ha, haEq, _, _⟩ := hcK.exists_contMDiff_eq_nhds_tsupport_subset hO hKsub hφ
  have hpre : IsCompact (φ.symm '' closure B) :=
    hBc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hBT)
  have hpreO : φ.symm '' closure B ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hBT hy)
  obtain ⟨σ, hσ, hσone, _, hσO, hσ01⟩ := hpre.exists_contMDiff_one_nhds_tsupport_subset I hO hpreO
  let χ : M → ℝ := fun x => σ x • θ (φ x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (hθ.contMDiff.comp_contMDiffOn hφ).contMDiff_smul_of_tsupport_subset hO hσ.contMDiffOn hσO
  have hχ01 x : χ x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨ht₀, ht₁⟩ := hθ01 (mem_univ (φ x))
    refine ⟨mul_nonneg (hσ01 x).1 ht₀, ?_⟩
    change σ x * θ (φ x) ≤ 1
    calc
      _ ≤ 1 * θ (φ x) := mul_le_mul_of_nonneg_right (hσ01 x).2 ht₀
      _ = θ (φ x) := one_mul _
      _ ≤ 1 := ht₁
  have hχEq : EqOn χ (θ ∘ φ) (φ.source ∩ φ ⁻¹' B) := by
    intro x hx
    have hmem : x ∈ φ.symm '' closure B := ⟨φ x, subset_closure hx.2, φ.left_inv hx.1⟩
    have hone := ((eventually_nhdsSet_iff_forall.mp hσone) x hmem).self_of_nhds
    simp [χ, hone]
  have hχ₀ : EqOn χ (fun _ => 0) (φ.source ∩ φ ⁻¹' B)ᶜ := by
    intro x hx
    by_cases hxO : x ∈ φ.source
    · have hθ₀ : θ (φ x) = 0 := notMem_support.mp fun hy => hx ⟨hxO, hθB hy⟩
      simp [χ, hθ₀]
    · have hσ₀ := image_eq_zero_of_notMem_tsupport (f := σ) fun hy => hxO (hσO hy)
      simp [χ, hσ₀]
  obtain ⟨R, hR, hREq, hRc, _⟩ := hUc.exists_contMDiff_eq_nhds_tsupport_subset
    (I := 𝓘(ℝ, E)) (isOpen_extChartAt_target x₀) hUT
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  refine ⟨⟨a, χ, R, ha, hχ, hχ01, hR.contDiff.of_le (by norm_num), hRc,
    fun x hx => ?_, hχEq, hχ₀, fun z hz => ?_⟩⟩
  · exact ((eventually_nhdsSet_iff_forall.mp haEq) x hx).self_of_nhds
  · exact ((eventually_nhdsSet_iff_forall.mp hREq) z hz).self_of_nhds

end TauCeti

end

end
