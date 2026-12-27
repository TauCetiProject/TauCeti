/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.BallExterior
public import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# The boundary of a ball exterior in a manifold with boundary

If the image of a coordinate ball lies in the interior of a manifold with boundary, its exterior
has a natural atlas consisting of the original ambient charts away from the coordinate sphere and
radial collar charts on that sphere. Its intrinsic boundary is the disjoint union of the original
ambient boundary and the coordinate sphere.

## References

* `TauCeti/Geometry/Manifold/Boundary/BallExterior.lean`, especially the polar-coordinate
  construction `TauCeti.isLocalDiffeomorph_sphereBicollar`, used here with the half-space target
  model.
-/

public section

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff
open OpenPartialHomeomorph (mem_target_and_mem_source_of_mem_symm_trans_source)

namespace TauCeti.BallExteriorBoundarySum

variable {E X : Type*} {n : ℕ} [NormedAddCommGroup E] [TopologicalSpace X]
  [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {φ : E → X} {r : ℝ}

private abbrev C (φ : E → X) (r : ℝ) := TauCeti.ballExterior φ r

private abbrev S (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private abbrev f (φ : E → X) (r : ℝ) : S E → X := fun u ↦ φ (r • (u : E))

omit [T2Space X] in
private theorem preimage_bicollar (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    TauCeti.sphereBicollar φ r ⁻¹' C φ r = univ ×ˢ Ici 0 :=
  TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr

include n in
omit [ChartedSpace (EuclideanHalfSpace (n + 1)) X] in
private theorem isOpenEmbedding_inclusion_offSphere (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    IsOpenEmbedding (inclusion (sdiff_subset : C φ r \ range (f φ r) ⊆ C φ r)) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  exact IsOpenEmbedding.inclusion sdiff_subset
    ((hφ.isOpen_ballExterior_sdiff_range hr).preimage continuous_subtypeVal)

include n in
omit [ChartedSpace (EuclideanHalfSpace (n + 1)) X] in
private theorem inclusion_offSphere_symm_apply (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    [Nonempty ↥(C φ r \ range (f φ r))] {x : C φ r} (hx : (x : X) ∉ range (f φ r)) :
    ((isOpenEmbedding_inclusion_offSphere (n := n) hφ hr).toOpenPartialHomeomorph _).symm x =
      ⟨x, x.property, hx⟩ := by
  simpa only [inclusion_right] using
    (isOpenEmbedding_inclusion_offSphere (n := n) hφ hr).toOpenPartialHomeomorph_left_inv
      (x := (⟨x, x.property, hx⟩ : ↥(C φ r \ range (f φ r))))

private def ambientChart (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) : OpenPartialHomeomorph (C φ r)
      (EuclideanHalfSpace (n + 1)) :=
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  haveI : Nonempty ↥(C φ r \ range (f φ r)) := ⟨⟨x, x.property, hx⟩⟩
  ((isOpenEmbedding_inclusion_offSphere (n := n) hφ hr).toOpenPartialHomeomorph _).symm.trans
    (((hφ.isOpen_ballExterior_sdiff_range hr).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      _).trans (chartAt (EuclideanHalfSpace (n + 1)) (x : X)))

private theorem ambientChart_apply (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) {y : C φ r} (hy : (y : X) ∉ range (f φ r)) :
    ambientChart (n := n) hφ hr x hx y = chartAt (EuclideanHalfSpace (n + 1)) (x : X) y := by
  have : Nonempty ↥(C φ r \ range (f φ r)) := ⟨⟨x, x.property, hx⟩⟩
  have hsymm := inclusion_offSphere_symm_apply (n := n) hφ hr hy
  simp only [ambientChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

private theorem ambientChart_spec (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) :
    x ∈ (ambientChart (n := n) hφ hr x hx).source ∧
      ((ambientChart (n := n) hφ hr x hx x).val 0 = 0 ↔
        (x : X) ∈ (𝓡∂ (n + 1)).boundary X) := by
  have : Nonempty ↥(C φ r \ range (f φ r)) := ⟨⟨x, x.property, hx⟩⟩
  have hsymm := inclusion_offSphere_symm_apply (n := n) hφ hr hx
  have hsource : x ∈ (ambientChart (n := n) hφ hr x hx).source := by
    simp only [ambientChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, hsymm,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    simp only [range_inclusion, Set.mem_sdiff, Subtype.coe_prop, mem_range, Subtype.exists,
      mem_sphere_iff_norm, sub_zero, not_exists, true_and, mem_ofPred_eq, mem_univ,
      mem_chart_source, and_self, and_true]
    intro x₁ hx₁ heq
    exact hx ⟨⟨x₁, by simpa only [S, mem_sphere_zero_iff_norm] using hx₁⟩, heq⟩
  refine ⟨hsource, ?_⟩
  rw [ambientChart_apply hφ hr x hx hx]
  exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) (x : X)) (mem_chart_source _ _)).symm

open Classical in
private def exteriorChart (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r) :
    OpenPartialHomeomorph (C φ r) (EuclideanHalfSpace (n + 1)) :=
  if h : (x : X) ∈ range (f φ r) then
    IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
      (hφ.isBicollar_sphereBicollar hr) h.choose
  else ambientChart (n := n) hφ hr x h

private theorem exteriorChart_spec (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r) :
    x ∈ (exteriorChart (n := n) hφ hr x).source ∧
      ((exteriorChart (n := n) hφ hr x x).val 0 = 0 ↔
        (x : X) ∈ range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X) := by
  by_cases h : (x : X) ∈ range (f φ r)
  · rw [exteriorChart, dite_eq_left h]
    exact (IsBicollar.collarChart_spec (hφ.isBicollar_sphereBicollar hr)
      (preimage_bicollar hφ hr) _ h.choose_spec.symm).imp_right fun h0 ↦
      iff_of_true h0 (mem_union_left _ h)
  · rw [exteriorChart, dite_eq_right h]
    refine ⟨(ambientChart_spec hφ hr x h).1, (ambientChart_spec hφ hr x h).2.trans ?_⟩
    rw [mem_union]
    exact (or_iff_right h).symm

section Smooth

variable {k : WithTop ℕ∞}

private theorem mem_ambientChart_source (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) {y : C φ r}
    (hy : y ∈ (ambientChart (n := n) hφ hr x hx).source) :
    (y : X) ∉ range (f φ r) ∧
      (y : X) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (x : X)).source := by
  have : Nonempty ↥(C φ r \ range (f φ r)) := ⟨⟨x, x.property, hx⟩⟩
  simp only [ambientChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    mem_inter_iff, mem_preimage] at hy
  obtain ⟨⟨y', rfl⟩, hy'⟩ := hy
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hy'
  exact ⟨y'.property.2, hy'.2⟩

private theorem mem_ambientChart_target (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) {z : EuclideanHalfSpace (n + 1)}
    (hz : z ∈ (ambientChart (n := n) hφ hr x hx).target) :
    z ∈ (chartAt (EuclideanHalfSpace (n + 1)) (x : X)).target ∧
      ((ambientChart (n := n) hφ hr x hx).symm z : X) =
        (chartAt (EuclideanHalfSpace (n + 1)) (x : X)).symm z := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have : Nonempty ↥(C φ r \ range (f φ r)) := ⟨⟨x, x.property, hx⟩⟩
  simp only [ambientChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.coe_trans_symm,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage] at hz
  obtain ⟨⟨hzc, hval⟩, -⟩ := hz
  refine ⟨hzc, ?_⟩
  simp only [ambientChart, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Function.comp_apply, coe_inclusion]
  exact (hφ.isOpen_ballExterior_sdiff_range hr).isOpenEmbedding_subtypeVal
    |>.toOpenPartialHomeomorph_right_inv _ hval

omit [T2Space X] in
private theorem contMDiffAt_ambient_chartAt [IsManifold (𝓡∂ (n + 1)) k X] (x : X)
    {σ : EuclideanHalfSpace (n + 1) → X} {z : EuclideanHalfSpace (n + 1)}
    (hσ : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k σ z)
    (hσz : σ z ∈ (chartAt (EuclideanHalfSpace (n + 1)) x).source) :
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (fun z ↦ chartAt (EuclideanHalfSpace (n + 1)) x (σ z)) z :=
  (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hσz).comp z hσ

private theorem contMDiffOn_radial_symm_trans_ambient [IsManifold (𝓡∂ (n + 1)) k X]
    [IsManifold (𝓡 n) k (S E)] (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k
      (TauCeti.sphereBicollar φ r)) (u : S E) (x : C φ r)
    (hx : (x : X) ∉ range (f φ r)) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).symm ≫ₕ ambientChart (n := n) hφ hr x hx)
      ((IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).symm ≫ₕ ambientChart (n := n) hφ hr x hx).source := by
  have hF : ∀ w ∈ ((IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).symm ≫ₕ
      ambientChart (n := n) hφ hr x hx).source,
      ((IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).symm ≫ₕ ambientChart (n := n) hφ hr x hx) w =
        chartAt (EuclideanHalfSpace (n + 1)) (x : X) (TauCeti.sphereBicollar φ r
          ((chartAt (EuclideanSpace ℝ (Fin n)) u).symm
            ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1,
            ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2.val 0)) := by
    intro w hw
    replace hw := (mem_target_and_mem_source_of_mem_symm_trans_source hw).2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ambientChart_apply hφ hr x hx
      (mem_ambientChart_source hφ hr x hx hw).1, IsBicollar.collarChart_symm_apply,
      IsBicollar.coe_collarPiece]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzs' := (mem_ambientChart_source hφ hr x hx hzs).2
  rw [IsBicollar.collarChart_symm_apply, IsBicollar.coe_collarPiece] at hzs'
  exact (contMDiffAt_ambient_chartAt (x : X)
    (IsBicollar.contMDiffAt_collarChart_symm_coe hbd.contMDiff u
      (IsBicollar.mem_collarChart_target (hφ.isBicollar_sphereBicollar hr)
        (preimage_bicollar hφ hr) u hzt)) hzs').contMDiffWithinAt

private theorem contMDiffOn_ambient_symm_trans_ambient [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r) (hx : (x : X) ∉ range (f φ r))
    (x' : C φ r) (hx' : (x' : X) ∉ range (f φ r)) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ ambientChart (n := n) hφ hr x' hx')
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
        ambientChart (n := n) hφ hr x' hx').source := by
  have hF : ∀ w ∈ ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
      ambientChart (n := n) hφ hr x' hx').source,
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ ambientChart (n := n) hφ hr x' hx') w =
        chartAt (EuclideanHalfSpace (n + 1)) (x' : X)
          ((chartAt (EuclideanHalfSpace (n + 1)) (x : X)).symm w) := by
    intro w hw
    obtain ⟨hwt, hw⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ambientChart_apply hφ hr x' hx'
      (mem_ambientChart_source hφ hr x' hx' hw).1, (mem_ambientChart_target hφ hr x hx hwt).2]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  obtain ⟨hzt', hzeq⟩ := mem_ambientChart_target hφ hr x hx hzt
  have hzs' := (mem_ambientChart_source hφ hr x' hx' hzs).2
  rw [hzeq] at hzs'
  exact (contMDiffAt_ambient_chartAt (x' : X)
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (x : X)) hzt') hzs').contMDiffWithinAt

private theorem exists_collarPiece_eq_ambientChart_symm (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (x : C φ r) (hx : (x : X) ∉ range (f φ r)) (u : S E)
    {w : EuclideanHalfSpace (n + 1)}
    (hw : w ∈ ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
      IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).source) :
    ∃ q, IsBicollar.collarPiece (preimage_bicollar hφ hr) q =
      (ambientChart (n := n) hφ hr x hx).symm w ∧
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) u).source ∧ 0 < q.2.val 0 ∧
      (chartAt (EuclideanHalfSpace (n + 1)) (x : X)).symm w =
        TauCeti.sphereBicollar φ r (q.1, q.2.val 0) := by
  obtain ⟨hwt, hws⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
  obtain ⟨q, hq, hq1⟩ := IsBicollar.exists_of_mem_collarChart_source (n := n)
    (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr) u hws
  refine ⟨q, hq, hq1, lt_of_le_of_ne q.2.property fun h ↦ ?_, ?_⟩
  · refine (mem_ambientChart_source hφ hr x hx
      ((ambientChart (n := n) hφ hr x hx).map_target hwt)).1 ⟨q.1, ?_⟩
    rw [← hq, IsBicollar.coe_collarPiece, ← h, (hφ.isBicollar_sphereBicollar hr).apply_zero]
  · exact ((mem_ambientChart_target hφ hr x hx hwt).2.symm.trans (by
      rw [← hq, IsBicollar.coe_collarPiece]))

open Function in
private theorem contMDiffOn_ambient_symm_trans_radial [IsManifold (𝓡∂ (n + 1)) k X]
    [IsManifold (𝓡 n) k (S E)] (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k
      (TauCeti.sphereBicollar φ r)) (x : C φ r) (hx : (x : X) ∉ range (f φ r)) (u : S E) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
        IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u)
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
        IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).source := by
  have : Nonempty (S E × ℝ) := ⟨(u, 0)⟩
  let b := TauCeti.sphereBicollar φ r
  have hbinv (q : S E × ℝ) : invFunOn b univ (b q) = q :=
    (hφ.isBicollar_sphereBicollar hr).isOpenEmbedding.injective.injOn.leftInvOn_invFunOn
      (mem_univ q)
  let σ : EuclideanHalfSpace (n + 1) → X := fun w ↦
    (chartAt (EuclideanHalfSpace (n + 1)) (x : X)).symm w
  have hF : ∀ w ∈ ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
      IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).source,
      ((ambientChart (n := n) hφ hr x hx).symm ≫ₕ
        IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u) w =
        EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
          (chartAt (EuclideanSpace ℝ (Fin n)) u (invFunOn b univ (σ w)).1,
            EuclideanHalfSpace.normalRay (invFunOn b univ (σ w)).2) := by
    intro w hw
    obtain ⟨q, hq, -, -, hσ⟩ := exists_collarPiece_eq_ambientChart_symm hφ hr x hx u hw
    replace hσ : σ w = b (q.1, q.2.val 0) := hσ
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hq,
      IsBicollar.collarChart_apply_collarPiece, hσ, hbinv, EuclideanHalfSpace.normalRay_normalCoord]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨q, -, hq1, hq2, hσz⟩ := exists_collarPiece_eq_ambientChart_symm hφ hr x hx u hz
  replace hσz : σ z = b (q.1, q.2.val 0) := hσz
  obtain ⟨hzt, -⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzt' := (mem_ambientChart_target hφ hr x hx hzt).1
  have hB : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) k
      (fun w ↦ invFunOn b univ (σ w)) z := by
    refine ContMDiffAt.comp z ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn
      (hbd.isLocalDiffeomorphOn univ) isOpen_univ
      (hφ.isBicollar_sphereBicollar hr).isOpenEmbedding.injective.injOn).contMDiffAt ?_)
      (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (x : X)) hzt')
    simpa only [image_univ] using
      (hφ.isBicollar_sphereBicollar hr).isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hσz.symm⟩
  refine (IsBicollar.contMDiffAt_collarDiffeomorph_chartAt u (g := fun w ↦
    ((invFunOn b univ (σ w)).1, EuclideanHalfSpace.normalRay (invFunOn b univ (σ w)).2))
    ((contMDiffAt_fst.comp z hB).prodMk ?_) (by simpa [hσz, hbinv] using
      hq1)).contMDiffWithinAt
  refine (EuclideanHalfSpace.contMDiffOn_normalRay.contMDiffAt (Ici_mem_nhds ?_)).comp z
    (contMDiffAt_snd.comp z hB)
  simpa [hσz, hbinv] using hq2

end Smooth

/-- The direct atlas on a ball exterior in a manifold with boundary: radial charts on the
coordinate sphere and the original ambient half-space charts away from it. -/
@[instance_reducible]
def chartedSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (TauCeti.ballExterior φ r) where
  atlas := range (exteriorChart hφ hr)
  chartAt := exteriorChart hφ hr
  mem_chart_source x := (exteriorChart_spec hφ hr x).1
  chart_mem_atlas x := mem_range_self x

private theorem chartedSpace_chartAt (hφ : IsOpenEmbedding φ) (hr : 0 < r) (x : C φ r) :
    letI := chartedSpace (n := n) hφ hr
    chartAt (EuclideanHalfSpace (n + 1)) x = exteriorChart (n := n) hφ hr x := rfl

/-- The direct exterior atlas is a `C^k` atlas when the coordinate embedding is a `C^k` local
diffeomorphism. -/
theorem isManifold_chartedSpace {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) :
    letI := chartedSpace (n := n) hφ hr
    IsManifold (𝓡∂ (n + 1)) k (TauCeti.ballExterior φ r) := by
  let := chartedSpace (n := n) hφ hr
  have : IsManifold (𝓡 n) k (S E) := IsManifold.of_le le_top
  have hbd := TauCeti.isLocalDiffeomorph_sphereBicollar (n := n) hφd hk hr.ne'
  have key (x x' : C φ r) : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((exteriorChart (n := n) hφ hr x).symm ≫ₕ exteriorChart (n := n) hφ hr x')
      ((exteriorChart (n := n) hφ hr x).symm ≫ₕ exteriorChart (n := n) hφ hr x').source := by
    unfold exteriorChart
    split_ifs
    · exact IsBicollar.contMDiffOn_collarChart_symm_trans_collarChart
        (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr) _ _
    · exact contMDiffOn_radial_symm_trans_ambient hφ hr hbd _ _ _
    · exact contMDiffOn_ambient_symm_trans_radial hφ hr hbd _ _ _
    · exact contMDiffOn_ambient_symm_trans_ambient hφ hr _ _ _ _
  refine { compatible := ?_ }
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  have hsymm : ((exteriorChart (n := n) hφ hr x).symm ≫ₕ
      exteriorChart (n := n) hφ hr x').symm =
      (exteriorChart (n := n) hφ hr x').symm ≫ₕ exteriorChart (n := n) hφ hr x := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hrefl : OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1)) ∈
      IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (EuclideanHalfSpace (n + 1)) :=
    (contDiffGroupoid k (𝓡∂ (n + 1))).id_mem_maximalAtlas
  simpa using symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hrefl hrefl (key x x')
    (by rw [← OpenPartialHomeomorph.symm_source, hsymm]; exact key x' x)

/-- If the open embedding `φ : E → X` is a `C^k` local diffeomorphism, for some `k ≤ ∞`, then
the inclusion of the exterior of the ball of radius `r` into `X` is `C^k` for the direct atlas
`chartedSpace`. -/
theorem contMDiff_subtypeVal_chartedSpace {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) :
    letI := chartedSpace (n := n) hφ hr
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (Subtype.val : TauCeti.ballExterior φ r → X) := by
  let := chartedSpace (n := n) hφ hr
  have : IsManifold (𝓡 n) k (S E) := IsManifold.of_le le_top
  have hbd := (TauCeti.isLocalDiffeomorph_sphereBicollar (n := n) hφd hk hr.ne').contMDiff
  intro x
  have hx := (exteriorChart (n := n) hφ hr x).map_source (exteriorChart_spec hφ hr x).1
  have key : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (fun z ↦ ((exteriorChart (n := n) hφ hr x).symm z : X))
      (exteriorChart (n := n) hφ hr x x) := by
    revert hx
    unfold exteriorChart
    split_ifs
    · intro hx
      refine (IsBicollar.contMDiffAt_collarChart_symm_coe hbd _
        (IsBicollar.mem_collarChart_target (hφ.isBicollar_sphereBicollar hr)
          (preimage_bicollar hφ hr) _ hx)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [IsBicollar.collarChart_symm_apply, IsBicollar.coe_collarPiece]
    · intro hx
      obtain ⟨hzt, -⟩ := mem_ambientChart_target hφ hr x _ hx
      refine (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (x : X)) hzt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((OpenPartialHomeomorph.open_target _).mem_nhds hx)
          fun z hz ↦ ?_)
      exact (mem_ambientChart_target hφ hr x _ hz).2
  rw [contMDiffAt_iff_source]
  exact key.comp_contMDiffWithinAt_of_eq ((𝓡∂ (n + 1)).contMDiffOn_symm _ (mem_range_self _))
    ((𝓡∂ (n + 1)).left_inv _)

/-- The intrinsic boundary of the direct exterior atlas consists of the ambient boundary and the
radial sphere. -/
theorem boundary_chartedSpace (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    letI := chartedSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) =
      Subtype.val ⁻¹' (range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) ∪
        (𝓡∂ (n + 1)).boundary X) := by
  let := chartedSpace (n := n) hφ hr
  ext x
  simp only [mem_preimage]
  exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) x) (mem_chart_source _ _)).trans
      (exteriorChart_spec (n := n) hφ hr x).2

section BoundarySum

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem not_mem_boundary_of_mem_range (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ range φ) : x ∉ (𝓡∂ (n + 1)).boundary X := by
  have hi := hφi hx
  rw [← ModelWithCorners.compl_boundary] at hi
  exact hi

omit [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem mem_exterior_of_mem_boundary (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ (𝓡∂ (n + 1)).boundary X) : x ∈ C φ r := by
  rw [TauCeti.mem_ballExterior]
  rintro ⟨y, -, rfl⟩
  exact not_mem_boundary_of_mem_range hφi ⟨y, rfl⟩ hx

omit [T2Space X] in
private theorem mem_exterior_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    f φ r u ∈ C φ r := by
  have h := (IsBicollar.collarPiece (preimage_bicollar hφ hr) (u, 0)).property
  rwa [IsBicollar.collarPiece_apply_zero (hφ.isBicollar_sphereBicollar hr)
    (preimage_bicollar hφ hr)] at h

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
private theorem not_mem_radial_of_mem_boundary (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    {x : X} (hx : x ∈ (𝓡∂ (n + 1)).boundary X) : x ∉ range (f φ r) := by
  rintro ⟨u, rfl⟩
  exact not_mem_boundary_of_mem_range hφi ⟨r • (u : E), rfl⟩ hx

private theorem mem_boundary_ambientPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := chartedSpace (n := n) hφ hr
    (⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩ : C φ r) ∈
      (𝓡∂ (n + 1)).boundary (C φ r) := by
  let := chartedSpace (n := n) hφ hr
  rw [boundary_chartedSpace (n := n) hφ hr]
  exact mem_union_right _ x.property

private theorem mem_boundary_radialPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := chartedSpace (n := n) hφ hr
    (⟨f φ r u, mem_exterior_radial hφ hr u⟩ : C φ r) ∈
      (𝓡∂ (n + 1)).boundary (C φ r) := by
  let := chartedSpace (n := n) hφ hr
  rw [boundary_chartedSpace (n := n) hφ hr]
  exact mem_union_left _ ⟨u, rfl⟩

private def ambientPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := chartedSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := chartedSpace (n := n) hφ hr
  ⟨⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩,
    mem_boundary_ambientPoint (n := n) hφ hr hφi x⟩

private def radialPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := chartedSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := chartedSpace (n := n) hφ hr
  ⟨⟨f φ r u, mem_exterior_radial hφ hr u⟩, mem_boundary_radialPoint (n := n) hφ hr u⟩

private theorem boundary_of_not_mem_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (hq : (q.val.val : X) ∉ range (f φ r)) :
    (q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X := by
  let := chartedSpace (n := n) hφ hr
  have hb : q.val ∈ Subtype.val ⁻¹' (range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X) := by
    rw [← boundary_chartedSpace (n := n) hφ hr]
    exact q.property
  exact hb.resolve_left hq

open Classical in
private def boundarySplit (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r)) :
    (𝓡∂ (n + 1)).boundary X ⊕ S E :=
  let := chartedSpace (n := n) hφ hr
  if h : (q.val.val : X) ∈ range (f φ r) then .inr h.choose
    else .inl ⟨q.val.val, boundary_of_not_mem_radial hφ hr q h⟩

omit [T2Space X] in
private theorem injective_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r) :
    Function.Injective (f φ r) := fun _ _ h ↦
  Subtype.ext (smul_right_injective E hr.ne' (hφ.injective h))

private theorem boundarySplit_ambientPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := chartedSpace (n := n) hφ hr
    boundarySplit hφ hr (ambientPoint (n := n) hφ hr hφi x) = .inl x := by
  let := chartedSpace (n := n) hφ hr
  have h : (ambientPoint (n := n) hφ hr hφi x).val.val ∉ range (f φ r) :=
    not_mem_radial_of_mem_boundary hφi x.property
  rw [boundarySplit, dite_eq_right h]
  rfl

private theorem boundarySplit_radialPoint (hφ : IsOpenEmbedding φ) (hr : 0 < r) (u : S E) :
    letI := chartedSpace (n := n) hφ hr
    boundarySplit hφ hr (radialPoint (n := n) hφ hr u) =
      (Sum.inr u : (𝓡∂ (n + 1)).boundary X ⊕ S E) := by
  let := chartedSpace (n := n) hφ hr
  have h : (radialPoint (n := n) hφ hr u).val.val ∈ range (f φ r) := ⟨u, rfl⟩
  rw [boundarySplit, dite_eq_left h]
  congr 1
  exact injective_radial hφ hr h.choose_spec

private def boundaryEquiv (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    letI := chartedSpace (n := n) hφ hr
    ((𝓡∂ (n + 1)).boundary X ⊕ S E) ≃ (𝓡∂ (n + 1)).boundary (C φ r) :=
  let := chartedSpace (n := n) hφ hr
  { toFun := Sum.elim (ambientPoint (n := n) hφ hr hφi) (radialPoint (n := n) hφ hr)
    invFun := boundarySplit hφ hr
    left_inv x := by
      obtain x | x := x
      · exact boundarySplit_ambientPoint (n := n) hφ hr hφi x
      · exact boundarySplit_radialPoint (n := n) hφ hr x
    right_inv q := by
      by_cases h : (q.val.val : X) ∈ range (f φ r)
      · rw [boundarySplit, dite_eq_left h]
        exact Subtype.ext (Subtype.ext h.choose_spec)
      · rw [boundarySplit, dite_eq_right h]
        exact Subtype.ext (Subtype.ext rfl) }

private def boundarySumHomeomorph (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    letI := chartedSpace (n := n) hφ hr
    (𝓡∂ (n + 1)).boundary (C φ r) ≃ₜ ((𝓡∂ (n + 1)).boundary X ⊕ S E) := by
  let := chartedSpace (n := n) hφ hr
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hg : IsClosedEmbedding fun q : (𝓡∂ (n + 1)).boundary (C φ r) ↦ q.val.val :=
    hφ.isClosed_ballExterior.isClosedEmbedding_subtypeVal.comp
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional
        (C φ r)).isClosedEmbedding_subtypeVal
  have hia : IsClosedEmbedding (ambientPoint (n := n) hφ hr hφi) :=
    (IsClosedEmbedding.of_comp_iff hg).1
      ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional X).isClosedEmbedding_subtypeVal
  have hfc : Continuous (f φ r) := hφ.continuous.comp (by fun_prop)
  have hfe : IsClosedEmbedding (f φ r) := hfc.isClosedEmbedding (injective_radial hφ hr)
  have hir : IsClosedEmbedding (radialPoint (n := n) hφ hr) :=
    (IsClosedEmbedding.of_comp_iff hg).1 hfe
  exact (Equiv.toHomeomorphOfContinuousClosed (boundaryEquiv hφ hr hφi)
    (hia.continuous.sumElim hir.continuous) (hia.isClosedMap.sumElim hir.isClosedMap)).symm

@[simp] private theorem boundarySumHomeomorph_apply (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r)) :
    letI := chartedSpace (n := n) hφ hr
    boundarySumHomeomorph hφ hr hφi q = boundarySplit hφ hr q := rfl

@[simp] private theorem boundarySumHomeomorph_symm_apply_inl (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (x : (𝓡∂ (n + 1)).boundary X) :
    letI := chartedSpace (n := n) hφ hr
    (boundarySumHomeomorph hφ hr hφi).symm (.inl x) = ambientPoint (n := n) hφ hr hφi x := rfl

@[simp] private theorem boundarySumHomeomorph_symm_apply_inr (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) (u : S E) :
    letI := chartedSpace (n := n) hφ hr
    (boundarySumHomeomorph hφ hr hφi).symm (.inr u) = radialPoint (n := n) hφ hr u := rfl

end BoundarySum

section Charts

private theorem boundarySplit_of_mem_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (h : (q.val.val : X) ∈ range (f φ r)) : boundarySplit hφ hr q = .inr h.choose := by
  let := chartedSpace (n := n) hφ hr
  rw [boundarySplit, dite_eq_left h]

private theorem boundarySplit_of_not_mem_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (h : (q.val.val : X) ∉ range (f φ r)) :
    boundarySplit hφ hr q = .inl ⟨q.val.val, boundary_of_not_mem_radial hφ hr q h⟩ := by
  let := chartedSpace (n := n) hφ hr
  rw [boundarySplit, dite_eq_right h]

private theorem boundaryProj_collarDiffeomorph (u : S E) (q : S E × EuclideanHalfSpace 1) :
    EuclideanHalfSpace.boundaryProj n (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
      (chartAt (EuclideanSpace ℝ (Fin n)) u q.1, q.2)) =
        chartAt (EuclideanSpace ℝ (Fin n)) u q.1 := by
  ext i
  simp

private theorem radial_normal_eq_zero (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (u : S E) (v : S E × EuclideanHalfSpace 1)
    (hv : IsBicollar.collarPiece (preimage_bicollar hφ hr) v = q.val)
    (hu : q.val ∈ (IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u).source) : v.2 = 0 := by
  let := chartedSpace (n := n) hφ hr
  have hz := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (e := IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
        (hφ.isBicollar_sphereBicollar hr) u) (x := q.val) hu).1 q.property
  rw [← hv, IsBicollar.collarChart_apply_collarPiece,
    EuclideanHalfSpace.collarDiffeomorph_apply_zero] at hz
  apply EuclideanHalfSpace.ext_of_boundaryProj (n := 0) _ hz
  ext i
  exact Fin.elim0 i

private theorem chartAt_homeomorph_of_mem_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (hp : (p.val.val : X) ∈ range (f φ r))
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := chartedSpace (n := n) hφ hr
  rw [TauCeti.boundaryChartedSpace_chartAt_source, mem_preimage] at hq
  have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
      IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose := by
    rw [chartedSpace_chartAt, exteriorChart, dite_eq_left hp]
  rw [hpr] at hq
  obtain ⟨v, hv, -⟩ := IsBicollar.exists_of_mem_collarChart_source (n := n)
    (hφ.isBicollar_sphereBicollar hr) (preimage_bicollar hφ hr) hp.choose hq
  have hv0 := radial_normal_eq_zero hφ hr q hp.choose v hv hq
  have hqv : f φ r v.1 = q.val.val := by
    rw [← hv, show v = (v.1, 0) from Prod.ext rfl hv0,
      IsBicollar.collarPiece_apply_zero (hφ.isBicollar_sphereBicollar hr)
        (preimage_bicollar hφ hr)]
  have hqr : (q.val.val : X) ∈ range (f φ r) := ⟨v.1, hqv⟩
  have hformula : IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose q.val =
      EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
        (chartAt (EuclideanSpace ℝ (Fin n)) hp.choose v.1, v.2) := by
    rw [← hv, IsBicollar.collarChart_apply_collarPiece]
  have hvc : v.1 = hqr.choose := injective_radial hφ hr (hqv.trans hqr.choose_spec.symm)
  have hpmap : boundarySumHomeomorph hφ hr hφi p = .inr hp.choose := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_mem_radial hφ hr p hp]
  have hqmap : boundarySumHomeomorph hφ hr hφi q = .inr hqr.choose := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_mem_radial hφ hr q hqr]
  calc
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
        (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n))
          hp.choose hqr.choose := by rw [hpmap, hqmap, sum_chartAt_inr_apply]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) hp.choose v.1 := by rw [hvc]
    _ = EuclideanHalfSpace.boundaryProj n (IsBicollar.collarChart (n := n) (preimage_bicollar hφ hr)
    (hφ.isBicollar_sphereBicollar hr) hp.choose q.val) := by
      rw [hformula, boundaryProj_collarDiffeomorph]
    _ = EuclideanHalfSpace.boundaryProj n (chartAt (EuclideanHalfSpace (n + 1)) p.val q.val) := by
      rw [hpr]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]

private theorem chartAt_homeomorph_of_not_mem_radial (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p q : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r))
    (hp : (p.val.val : X) ∉ range (f φ r))
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := chartedSpace (n := n) hφ hr
  rw [TauCeti.boundaryChartedSpace_chartAt_source, mem_preimage] at hq
  have hpr : chartAt (EuclideanHalfSpace (n + 1)) p.val =
      ambientChart (n := n) hφ hr p.val hp := by
    rw [chartedSpace_chartAt, exteriorChart, dite_eq_right hp]
  rw [hpr] at hq
  have hqr := (mem_ambientChart_source hφ hr p.val hp hq).1
  have hpmap : boundarySumHomeomorph hφ hr hφi p =
      .inl ⟨p.val.val, boundary_of_not_mem_radial hφ hr p hp⟩ := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_not_mem_radial hφ hr p hp]
  have hqmap : boundarySumHomeomorph hφ hr hφi q =
      .inl ⟨q.val.val, boundary_of_not_mem_radial hφ hr q hqr⟩ := by
    rw [boundarySumHomeomorph_apply, boundarySplit_of_not_mem_radial hφ hr q hqr]
  calc
    chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
        (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n))
          (⟨p.val.val, boundary_of_not_mem_radial hφ hr p hp⟩ : (𝓡∂ (n + 1)).boundary X)
          ⟨q.val.val, boundary_of_not_mem_radial hφ hr q hqr⟩ := by
      rw [hpmap, hqmap, sum_chartAt_inl_apply]
    _ = EuclideanHalfSpace.boundaryProj n
        (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X) (q.val.val : X)) := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]
    _ = EuclideanHalfSpace.boundaryProj n (ambientChart (n := n) hφ hr p.val hp q.val) := by
      rw [ambientChart_apply hφ hr p.val hp hqr]
    _ = EuclideanHalfSpace.boundaryProj n (chartAt (EuclideanHalfSpace (n + 1)) p.val q.val) := by
      rw [hpr]
    _ = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
      rw [TauCeti.boundaryChartedSpace_chartAt_apply]

private theorem eventually_chartAt_homeomorph (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (p : letI := chartedSpace (n := n) hφ hr; (𝓡∂ (n + 1)).boundary (C φ r)) :
    ∀ᶠ q in 𝓝 p, chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p)
      (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q := by
  let := chartedSpace (n := n) hφ hr
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) p).open_source.mem_nhds
    (mem_chart_source _ p)] with q hq
  by_cases hp : (p.val.val : X) ∈ range (f φ r)
  · exact chartAt_homeomorph_of_mem_radial hφ hr hφi p q hp hq
  · exact chartAt_homeomorph_of_not_mem_radial hφ hr hφi p q hp hq

end Charts

/-- **The boundary of a coordinate-ball exterior is the ambient boundary plus the round
sphere.** The exterior atlas is `chartedSpace`, with ambient half-space charts away from the
coordinate sphere and radial charts on it. -/
def diffeomorph {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    letI := chartedSpace (n := n) hφ hr
    haveI := isManifold_chartedSpace hφ hφd hk hr
    (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (↥((𝓡∂ (n + 1)).boundary X) ⊕ Metric.sphere (0 : E) 1) := by
  let := chartedSpace (n := n) hφ hr
  have := isManifold_chartedSpace hφ hφd hk hr
  exact (boundarySumHomeomorph hφ hr hφi).toDiffeomorphOfChartAt
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
    (fun p ↦ (eventually_chartAt_homeomorph hφ hr hφi p).mono fun _ hq ↦ by simpa using hq) k

/-- The inverse on the ambient-boundary summand is the original point, viewed in the exterior. -/
@[simp]
theorem coe_diffeomorph_symm_apply_inl {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (x : (𝓡∂ (n + 1)).boundary X) :
    letI := chartedSpace (n := n) hφ hr
    haveI := isManifold_chartedSpace hφ hφd hk hr
    ((diffeomorph hφ hφd hk hr hφi).symm (.inl x)).val.val = x.val := by
  let := chartedSpace (n := n) hφ hr
  have := isManifold_chartedSpace hφ hφd hk hr
  rw [← Diffeomorph.coe_toHomeomorph_symm, diffeomorph,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt, boundarySumHomeomorph_symm_apply_inl]
  rfl

/-- The inverse on the sphere summand is the radial point `φ (r • u)`. -/
@[simp]
theorem coe_diffeomorph_symm_apply_inr {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (u : Metric.sphere (0 : E) 1) :
    letI := chartedSpace (n := n) hφ hr
    haveI := isManifold_chartedSpace hφ hφd hk hr
    ((diffeomorph hφ hφd hk hr hφi).symm (.inr u)).val.val = φ (r • (u : E)) := by
  let := chartedSpace (n := n) hφ hr
  have := isManifold_chartedSpace hφ hφd hk hr
  rw [← Diffeomorph.coe_toHomeomorph_symm, diffeomorph,
    Homeomorph.toHomeomorph_toDiffeomorphOfChartAt, boundarySumHomeomorph_symm_apply_inr]
  rfl

/-- On the radial component, the forward map returns the chosen sphere representative. -/
theorem diffeomorph_apply_of_mem_radial {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (q : letI := chartedSpace (n := n) hφ hr
      haveI := isManifold_chartedSpace hφ hφd hk hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (hq : (q.val.val : X) ∈ range (fun u : Metric.sphere (0 : E) 1 ↦ φ (r • (u : E)))) :
    diffeomorph hφ hφd hk hr hφi q = .inr hq.choose := by
  let := chartedSpace (n := n) hφ hr
  have := isManifold_chartedSpace hφ hφd hk hr
  rw [diffeomorph, Homeomorph.coe_toDiffeomorphOfChartAt, boundarySumHomeomorph_apply]
  exact boundarySplit_of_mem_radial hφ hr q hq

/-- Off the radial component, the forward map returns the original ambient boundary point. -/
theorem diffeomorph_apply_of_not_mem_radial {k : WithTop ℕ∞} [IsManifold (𝓡∂ (n + 1)) k X]
    (hφ : IsOpenEmbedding φ) (hφd : IsLocalDiffeomorph 𝓘(ℝ, E) (𝓡∂ (n + 1)) k φ)
    (hk : k ≤ ∞) (hr : 0 < r) (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (q : letI := chartedSpace (n := n) hφ hr
      haveI := isManifold_chartedSpace hφ hφd hk hr
      (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))
    (hq : (q.val.val : X) ∉ range (fun u : Metric.sphere (0 : E) 1 ↦ φ (r • (u : E)))) :
    ∃ hx : (q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X,
      diffeomorph hφ hφd hk hr hφi q = .inl ⟨q.val.val, hx⟩ := by
  let := chartedSpace (n := n) hφ hr
  have := isManifold_chartedSpace hφ hφd hk hr
  refine ⟨boundary_of_not_mem_radial hφ hr q hq, ?_⟩
  rw [diffeomorph, Homeomorph.coe_toDiffeomorphOfChartAt, boundarySumHomeomorph_apply]
  exact boundarySplit_of_not_mem_radial hφ hr q hq

/-- The exterior boundary is nonempty when the ambient boundary is nonempty. -/
theorem nonempty_boundary (hφ : IsOpenEmbedding φ) (hr : 0 < r)
    (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X)
    (hX : Nonempty ((𝓡∂ (n + 1)).boundary X)) :
    letI := chartedSpace (n := n) hφ hr
    Nonempty ((𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r)) := by
  let := chartedSpace (n := n) hφ hr
  exact hX.elim fun x ↦
    ⟨⟨⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩,
      mem_boundary_ambientPoint (n := n) hφ hr hφi x⟩⟩

omit [Fact (Module.finrank ℝ E = n + 1)] [T2Space X] in
/-- The ambient boundary and the radial sphere are disjoint. -/
theorem disjoint_ambient_radial (hφi : range φ ⊆ (𝓡∂ (n + 1)).interior X) :
    Disjoint ((𝓡∂ (n + 1)).boundary X)
      (range (fun u : Metric.sphere (0 : E) 1 ↦ φ (r • (u : E)))) := by
  rw [Set.disjoint_left]
  exact fun _ hx hxr ↦ not_mem_radial_of_mem_boundary hφi hx hxr

end TauCeti.BallExteriorBoundarySum
