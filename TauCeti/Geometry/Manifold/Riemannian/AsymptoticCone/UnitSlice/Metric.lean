/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SMulGroupoid.Basic
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Chart.UnitSlice
import TauCeti.Topology.MetricSpace.AsymptoticCone.Chart.Transition
import TauCeti.Topology.MetricSpace.AsymptoticCone.Chart.Basic
import TauCeti.Topology.OpenPartialHomeomorph.EMetric
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Round metrics on asymptotic cone unit slices

Isometric Euclidean charts of an asymptotic cone induce spherical charts of its
unit slice. Their transitions are locally round isometries, so the charts give
the slice a smooth Riemannian metric.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  [MetricSpace X] {p : X} {hc : RayComparison p}

local notation "S" => sphere (0 : E) 1
local notation "L" => AsymptoticConeUnitSlice p hc

private theorem exists_eventuallyEq_unitSlice_chart_trans
    {A B : OpenPartialHomeomorph E (AsymptoticCone p hc)}
    (hA : ∀ x ∈ A.source, ∀ y ∈ A.source, dist (A x) (A y) = dist x y)
    (hB : ∀ x ∈ B.source, ∀ y ∈ B.source, dist (B x) (B y) = dist x y)
    {a b : E}
    (ha : ∀ x ∈ A.source, (asymptoticConeRadius hc (A x) : ℝ) = ‖x - a‖)
    (hb : ∀ y ∈ B.source, (asymptoticConeRadius hc (B y) : ℝ) = ‖y - b‖)
    {C D : OpenPartialHomeomorph L S}
    (hCt : C.target = (fun u : S ↦ (u : E) + a) ⁻¹' A.source)
    (hCi : ∀ u ∈ C.target, (C.symm u).val = A ((u : E) + a))
    (hDs : D.source = Subtype.val ⁻¹' B.target)
    (hDf : ∀ z ∈ D.source, (D z : E) = B.symm z.val - b)
    {u : S} (hu : u ∈ (C.symm.trans D).source) :
    ∃ e : Isom (𝓡 n) S, (C.symm.trans D : S → S) =ᶠ[𝓝 u] (e • ·) := by
  have hmem {v : S} (hv : v ∈ (C.symm.trans D).source) :
      (v : E) + a ∈ (A.trans B.symm).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hv
    rcases hv with ⟨hvC, hvD⟩
    rw [Set.mem_preimage, hDs, Set.mem_preimage] at hvD
    rw [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
      OpenPartialHomeomorph.symm_source]
    refine ⟨?_, hCi v hvC ▸ hvD⟩
    rwa [hCt] at hvC
  obtain ⟨e, hl⟩ := exists_eventuallyEq_asymptoticCone_chart_trans_sub_center hc
    A B hA hB ha hb (hmem hu)
  refine ⟨e.unitSphereRiemannianIsometry, ?_⟩
  have ht : Tendsto (fun v : S ↦ (v : E) + a) (𝓝 u) (𝓝 ((u : E) + a)) :=
    (continuous_subtypeVal.add continuous_const).continuousAt
  filter_upwards [hl.comp_tendsto ht, (C.symm.trans D).open_source.mem_nhds hu] with v hv hv'
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hv'
  obtain ⟨hvC, hvD⟩ := hv'
  apply Subtype.ext
  rw [OpenPartialHomeomorph.trans_apply, hDf _ hvD, hCi _ hvC, RiemannianIsometry.smul_def,
    LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply]
  simpa only [Function.comp_apply, OpenPartialHomeomorph.trans_apply, add_sub_cancel_right] using hv

/-- A cover of the unit slice by distance-preserving Euclidean cone charts induces a spherical
atlas. Its charts `chartAt S z` use the given cone chart at `z`, centered at the chosen radial
center. The source, target, and both coordinate maps are exposed. Changes of chart are locally
round isometries, and each chart preserves the chord distance inherited from the cone. -/
theorem exists_asymptoticConeUnitSlice_sphericalAtlas
    (A : L → OpenPartialHomeomorph E (AsymptoticCone p hc))
    (hz : ∀ z : L, z.val ∈ (A z).target)
    (hA : ∀ z : L, ∀ x ∈ (A z).source, ∀ y ∈ (A z).source, dist (A z x) (A z y) = dist x y) :
    ∃ (a : L → E) (c : ChartedSpace S L), letI := c
      HasGroupoid L (smulGroupoid (Isom (𝓡 n) S) S) ∧
        (∀ z : L, (∀ x ∈ (A z).source, (asymptoticConeRadius hc (A z x) : ℝ) = ‖x - a z‖) ∧
          (chartAt S z).source = Subtype.val ⁻¹' (A z).target ∧
          (chartAt S z).target = (fun u : S ↦ (u : E) + a z) ⁻¹' (A z).source ∧
          (∀ x ∈ (chartAt S z).source, (chartAt S z x : E) = (A z).symm x.val - a z) ∧
          (∀ u ∈ (chartAt S z).target, ((chartAt S z).symm u).val = A z ((u : E) + a z))) ∧
        ∀ C ∈ atlas S L, ∀ x ∈ C.source, ∀ y ∈ C.source, dist (C x) (C y) = dist x y := by
  classical
  choose a ha using fun z ↦ exists_asymptoticConeRadius_eq_norm_sub hc (A z) (hA z)
  choose C hCs hCt hCf hCi using fun z ↦ exists_asymptoticConeUnitSlice_chart hc (A z) (ha z) (hz z)
  have hC (z : L) : z ∈ ((C z).symm).target := by
    rw [OpenPartialHomeomorph.symm_target, hCs z]
    exact hz z
  let c : ChartedSpace S L := chartedSpaceOfOpenParametrizations (fun z ↦ (C z).symm) id hC
  have hchart (D : OpenPartialHomeomorph L S) (hD : D ∈ atlas S L) : ∃ z, D = C z := by
    simpa only [OpenPartialHomeomorph.symm_symm] using
      (mem_atlas_chartedSpaceOfOpenParametrizations_iff (fun z ↦ (C z).symm) (id : L → L) hC D).1 hD
  refine ⟨a, c, hasGroupoid_smulGroupoid_iff.2 ?_, ?_, ?_⟩
  · intro D₁ hD₁ D₂ hD₂ u hu
    obtain ⟨z₁, rfl⟩ := hchart D₁ hD₁
    obtain ⟨z₂, rfl⟩ := hchart D₂ hD₂
    exact exists_eventuallyEq_unitSlice_chart_trans (hA z₁) (hA z₂) (ha z₁) (ha z₂)
      (hCt z₁) (hCi z₁) (hCs z₂) (hCf z₂) hu
  · intro z
    have hchartAt : chartAt S z = C z := by
      simp only [c, chartedSpaceOfOpenParametrizations_chartAt, id_eq,
        OpenPartialHomeomorph.symm_symm]
    rw [hchartAt]
    exact ⟨ha z, hCs z, hCt z, hCf z, hCi z⟩
  · intro D hD x hx y hy
    obtain ⟨z, rfl⟩ := hchart D hD
    have hx' : x.val ∈ (A z).target := by rwa [hCs z] at hx
    have hy' : y.val ∈ (A z).target := by rwa [hCs z] at hy
    calc
      dist (C z x) (C z y) = dist ((A z).symm x.val) ((A z).symm y.val) := by
        simp only [Subtype.dist_eq, hCf z x hx, hCf z y hy, dist_sub_right]
      _ = dist x y := by
        simpa only [Subtype.dist_eq] using (A z).dist_symm_eq_of_dist_eq (hA z) hx' hy'

end TauCeti
