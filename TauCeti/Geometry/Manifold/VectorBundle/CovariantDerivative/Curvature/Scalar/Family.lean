/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Analysis.Calculus.ContDiff.Bilinear.Jet
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Coordinates

/-!
# Scalar curvature of smooth metric families

The scalar curvature of a jointly smooth family of native Riemannian metrics is jointly
smooth at interior times and continuous on a closed slab. The smoothness follows from
the coordinate two-jet formula. Closed-slab continuity is used in scalar Ricci-flow comparison.

## References

* P. Topping, *Lectures on the Ricci Flow*, Section 2.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set TauCeti.Manifold
open Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.IsSmoothMetricFamilyOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Scalar curvature of a smooth metric family is jointly smooth near each interior time.
Only local joint regularity of the metric is needed; there is no flow equation assumption. -/
theorem contMDiffAt_scalarCurvature
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S) {t : ℝ} (ht : S ∈ 𝓝 t) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (t, x) := by
  classical
  let b := Module.finBasis ℝ E
  let U := interior S ×ˢ (extChartAt I x).target
  let K (s : ℝ) := (g s).toNondegenerateMetric.chartMetric x
  let F (i j : Fin (Module.finrank ℝ E)) (z : ℝ × E) := K z.1 z.2 (b i) (b j)
  have hU : IsOpen U := isOpen_interior.prod (isOpen_extChartAt_target x)
  have hmem : (t, extChartAt I x x) ∈ U :=
    ⟨mem_interior_iff_mem_nhds.mpr ht, mem_extChartAt_target x⟩
  have hF (i j) : ContDiffOn ℝ ∞ (F i j) U :=
    (((hg.contDiffOn_chartMetric x).mono (prod_mono_left interior_subset)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  obtain ⟨h₀, h₁, h₂⟩ := b.contDiffAt_jets_of_eqOn_contDiffOn K F (n := ∞) hU hmem
    (by simpa using hF) (fun _ _ _ _ ↦ rfl)
  have hdet := (g t).toNondegenerateMetric.det_toMatrix₂_chartMetric_ne_zero b hmem.2
  let φ (z : ℝ × M) := (z.1, extChartAt I x z.2)
  have hφ : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ φ (t, x) :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_extChartAt.comp (t, x) contMDiffAt_snd)
  have hR := ContDiffAt.scalarCurvatureOfJet h₀ hdet
    (fun k i j ↦ contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 h₁ k) i) j)
    (fun m k i j ↦ contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 (contDiffAt_pi.1 h₂ m) k) i) j)
  refine (hR.comp_contMDiffAt (f := φ) (x := (t, x)) hφ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source (I := I) x).mem_nhds
    (mem_extChartAt_source (I := I) x))] with z hz
  exact (g z.1).scalarCurvature_eq_scalarCurvatureOfJet b hz (by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, interior_univ]
    trivial)

/-- Scalar curvature of a smooth metric family is jointly continuous at interior times. -/
theorem continuousOn_scalarCurvature_interior
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {S : Set ℝ} (hg : IsSmoothMetricFamilyOn g S) :
    ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (interior S ×ˢ univ) := by
  intro z hz
  exact (hg.contMDiffAt_scalarCurvature (mem_interior_iff_mem_nhds.mp hz.1)
    z.2).continuousAt.continuousWithinAt

/-- Native scalar curvature is jointly continuous for a smooth positive metric family.
No compactness, connectedness, or flow equation is required. -/
theorem continuous_scalarCurvature
    {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hr : IsSmoothMetricFamilyOn r univ) :
    Continuous (fun q : ℝ × M ↦ (r q.1).scalarCurvature q.2) :=
  continuous_iff_continuousAt.2 fun ⟨t, x⟩ ↦
    (hr.contMDiffAt_scalarCurvature (t := t) univ_mem x).continuousAt

end TauCeti.IsSmoothMetricFamilyOn

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- Scalar curvature is continuous on a closed slab where the metric coefficients
are jointly smooth within the slab. -/
theorem continuousOn_scalarCurvature_Icc {a b : ℝ}
    (hr : IsSmoothMetricFamilyOn r (Icc a b)) :
    ContinuousOn (fun p : ℝ × M ↦ (r p.1).scalarCurvature p.2) (Icc a b ×ˢ univ) := by
  by_cases hab : a ≤ b
  · obtain ⟨f, k, hf, hmem, hk, hright⟩ := exists_contDiff_surjOn_Icc_of_le hab
    have hcomp : IsSmoothMetricFamilyOn (r ∘ f) univ :=
      hr.comp hf.contDiffOn (fun t _ ↦ hmem t)
    exact continuousOn_prod_of_comp_time hk.continuousOn
      (fun t ht ↦ hright t ht) Subset.rfl
      hcomp.continuous_scalarCurvature.continuousOn
  · have hempty : Icc a b = ∅ := Icc_eq_empty hab
    simp [hempty]

/-- Scalar curvature of a smooth metric family is uniformly bounded on a compact subset
of the manifold over a closed time interval. -/
theorem _root_.TauCeti.IsSmoothMetricFamilyOn.exists_uniform_scalarCurvature_bound
    {K : Set M} {a b : ℝ}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    (hg : IsSmoothMetricFamilyOn g (Icc a b)) (hK : IsCompact K) :
    ∃ C > 0, ∀ t ∈ Icc a b, ∀ x ∈ K, |(g t).scalarCurvature x| ≤ C := by
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((continuousOn_scalarCurvature_Icc g hg).mono (prod_mono Subset.rfl (subset_univ K)))
  exact ⟨max 1 N, one_pos.trans_le (le_max_left _ _), fun t ht x hx ↦
    (Real.norm_eq_abs _ ▸ hN (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)⟩

end TauCeti.Manifold
