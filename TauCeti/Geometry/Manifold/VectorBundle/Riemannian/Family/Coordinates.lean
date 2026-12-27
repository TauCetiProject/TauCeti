/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.ContDiff.Bilinear.Jet
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Coordinates of smooth and continuous Riemannian metric families

Joint smoothness and continuity of a Riemannian metric family pass to its native chart
coefficients. On compact time and chart domains, continuity gives uniform upper and lower
quadratic bounds for the metric.

## References

* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Bundle Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Cache the canonical nested operator-space instances used by the metric bundle.
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance familyMetricDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance familyMetricDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
/-- The canonical normed additive structure on the operator coefficient space. -/
local instance familyMetricBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
/-- The canonical real normed-space structure on the operator coefficient space. -/
local instance familyMetricBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

-- The dual tangent fibers carry their canonical continuous addition without a fiber norm.
/-- The canonical continuous addition on dual tangent fibers in the metric bundle. -/
local instance familyMetricFiberContinuousAdd :
    ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ ↦ inferInstance

variable {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {J : Set ℝ}

/-- Regularity of the coefficient field passes to its fixed tangent trivialization. -/
private theorem contMDiffOn_inCoordinates_of_coefficients {n : ℕ∞ω} [ENat.LEInfty n]
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        z.2 ((g z.1).inner z.2)) (J ×ˢ univ)) (x₀ : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun z : ℝ × M ↦ (g z.1).toNondegenerateMetric.inCoordinates x₀ z.2)
      (J ×ˢ (chartAt H x₀).source) := by
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
  have he : MapsTo (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      z.2 ((g z.1).inner z.2)) (J ×ˢ (chartAt H x₀).source) e.source := by
    intro z hz
    apply (Trivialization.mem_source e).mpr
    simp [e, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet, hz.2]
  have hsmooth := hg.mono
    (prod_mono (Subset.rfl : J ⊆ J) (subset_univ (chartAt H x₀).source))
  have hmetric (t : ℝ) (x : M) : (g t).toNondegenerateMetric x = (g t).inner x := by
    ext v w
    exact ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ _ _ _
  simp_rw [Manifold.ContMDiffNondegenerateMetric.inCoordinates_eq_tangentBilinFormInCoordinates,
    Manifold.tangentBilinFormInCoordinates_def, hmetric]
  simpa only [hom_trivializationAt_apply, e] using
    ((Trivialization.contMDiffOn_iff (e := e) he).mp hsmooth).2

/-- Passing to chart coordinates preserves the regularity of the trivialized coefficients. -/
private theorem contDiffOn_chartMetric_of_inCoordinates {n : ℕ∞ω} [ENat.LEInfty n] (x₀ : M)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n
      (fun z : ℝ × M ↦ (g z.1).toNondegenerateMetric.inCoordinates x₀ z.2)
      (J ×ˢ (chartAt H x₀).source)) :
    ContDiffOn ℝ n
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (J ×ˢ (extChartAt I x₀).target) := by
  have hpoint : ContMDiffOn 𝓘(ℝ, ℝ × E) I n
      (fun z : ℝ × E ↦ (extChartAt I x₀).symm z.2)
      (J ×ˢ (extChartAt I x₀).target) :=
    (contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  simpa only [Manifold.ContMDiffNondegenerateMetric.chartMetric_def, Function.comp_def] using
    (hg.comp (contDiff_fst.contMDiff.contMDiffOn.prodMk hpoint)
    (fun z hz ↦ ⟨hz.1, by simpa only [extChartAt_source] using
      (extChartAt I x₀).map_target hz.2⟩)).contDiffOn

/-- A smooth family of native metrics has jointly smooth coefficients in the fixed tangent
trivialization over the chart source. -/
theorem IsSmoothMetricFamilyOn.contMDiffOn_inCoordinates
    (hg : IsSmoothMetricFamilyOn g J) (x₀ : M) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun z : ℝ × M ↦ (g z.1).toNondegenerateMetric.inCoordinates x₀ z.2)
      (J ×ˢ (chartAt H x₀).source) :=
  contMDiffOn_inCoordinates_of_coefficients hg.contMDiffOn x₀

/-- A smooth metric family gives jointly smooth native chart metric coefficients. -/
theorem IsSmoothMetricFamilyOn.contDiffOn_chartMetric
    (hg : IsSmoothMetricFamilyOn g J) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (J ×ˢ (extChartAt I x₀).target) :=
  contDiffOn_chartMetric_of_inCoordinates x₀ (hg.contMDiffOn_inCoordinates x₀)

/-- For a smooth metric family, the matrix of the chart metric and its first two spatial
derivatives in a fixed basis are continuous jointly in time and the chart point. -/
theorem IsSmoothMetricFamilyOn.continuousAt_chartMetric_jets [I.Boundaryless]
    (hg : IsSmoothMetricFamilyOn g univ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (a : M) {t : ℝ} {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    let m (s : ℝ) := (g s).toNondegenerateMetric.chartMetric a
    ContinuousAt (fun q : ℝ × E ↦ LinearMap.toMatrix₂ b b (m q.1 q.2).toBilinForm) (t, z) ∧
    ContinuousAt (fun q : ℝ × E ↦ fun k i j ↦
      fderiv ℝ (fun x ↦ m q.1 x (b i) (b j)) q.2 (b k)) (t, z) ∧
    ContinuousAt (fun q : ℝ × E ↦ fun l k i j ↦ fderiv ℝ (fun x ↦ fderiv ℝ
      (fun y ↦ m q.1 y (b i) (b j)) x (b k)) q.2 (b l)) (t, z) := by
  let U : Set (ℝ × E) := univ ×ˢ (extChartAt I a).target
  let F (i j : ι) : ℝ × E → ℝ :=
    fun q ↦ (g q.1).toNondegenerateMetric.chartMetric a q.2 (b i) (b j)
  have hF (i j : ι) : ContDiffOn ℝ 2 (F i j) U :=
    (((hg.contDiffOn_chartMetric a).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).of_le (by simp)
  exact b.continuousAt_jets_of_eqOn_contDiffOn
    (fun s x ↦ (g s).toNondegenerateMetric.chartMetric a x) F
    (isOpen_univ.prod (isOpen_extChartAt_target a)) (⟨mem_univ _, hz⟩ : (t, z) ∈ U) hF
    (fun _ _ _ _ ↦ rfl)

/-- Jointly continuous coefficients give continuous chart metric coefficients on the
time domain times the chart target. -/
theorem IsContinuousMetricFamilyOn.continuousOn_chartMetric
    (hg : IsContinuousMetricFamilyOn g J) (x₀ : M) :
    ContinuousOn (fun z : ℝ × E ↦ (g z.1).toNondegenerateMetric.chartMetric x₀ z.2)
      (J ×ˢ (extChartAt I x₀).target) := by
  have hcoeff : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun z : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        z.2 ((g z.1).inner z.2)) (J ×ˢ univ) :=
    contMDiffOn_zero_iff.mpr (isContinuousMetricFamilyOn_iff.mp hg)
  exact (contDiffOn_chartMetric_of_inCoordinates x₀
    (contMDiffOn_inCoordinates_of_coefficients hcoeff x₀)).continuousOn

/-- A continuous Riemannian metric family has uniform quadratic bounds on compact time and
chart domains. -/
theorem IsContinuousMetricFamilyOn.exists_chartMetric_bounds [FiniteDimensional ℝ E]
    (hg : IsContinuousMetricFamilyOn g J) (p : M) (hJ : IsCompact J) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ c > (0 : ℝ), ∃ L : ℝ, ∀ t ∈ J, ∀ y ∈ K, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ (g t).toNondegenerateMetric.chartMetric p y v v ∧
        |(g t).toNondegenerateMetric.chartMetric p y v v| ≤ L * ‖v‖ ^ 2 := by
  have hc := (hg.continuousOn_chartMetric p).mono (prod_mono_right hKt)
  have hcompact : IsCompact (J ×ˢ K) := hJ.prod hK
  obtain ⟨c, hcpos, hlo⟩ := hcompact.exists_pos_forall_mul_norm_sq_le hc
    (fun z hz v hv ↦ (g z.1).chartMetric_pos (hKt hz.2) hv)
  obtain ⟨L, hL⟩ := hcompact.exists_forall_le_mul_norm_sq hc
  refine ⟨c, hcpos, L, fun t ht y hy v ↦ ?_⟩
  have hlow := hlo (t, y) ⟨ht, hy⟩ v
  have hnonneg : 0 ≤ (g t).toNondegenerateMetric.chartMetric p y v v :=
    (mul_nonneg hcpos.le (sq_nonneg _)).trans hlow
  refine ⟨hlow, ?_⟩
  rw [abs_of_nonneg hnonneg]
  exact hL (t, y) ⟨ht, hy⟩ v

end TauCeti
