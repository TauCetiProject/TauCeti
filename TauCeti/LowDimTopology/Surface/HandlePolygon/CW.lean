/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Surface.HandlePolygon.Basic
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.CWComplex.Classical.ClosedBall
import TauCeti.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Topology.Separation.InvFunOn

/-!
# CW structure of the canonical handle polygon

At positive genus the vertices coalesce into one cell. The first two sides in each block
parameterize the open edges, and the disk interior parameterizes the open face. The face's
characteristic map takes the closed sup-norm unit ball `[-1,1]²` onto the quotient and sends the
sup-norm unit sphere into the closed edges. At genus zero the quotient is homeomorphic to the
closed disk. The quotient has finite CW type for every genus.

## Main results

* `TauCeti.HandlePolygon.cwComplex` gives the CW structure on the positive-genus quotient.
* `TauCeti.HandlePolygon.finite_cwComplex` shows that this structure is finite.
* `TauCeti.HandlePolygon.cellOneEquiv` indexes the edges by `Fin g × Fin 2`.
* `TauCeti.HandlePolygon.openCell_zero`, `TauCeti.HandlePolygon.openCell_one`, and
  `TauCeti.HandlePolygon.openCell_two` identify the vertex, open edges and open face.
* `TauCeti.HandlePolygon.card_cell_zero` counts one vertex.
* `TauCeti.HandlePolygon.card_cell_one` counts two edges per handle.
* `TauCeti.HandlePolygon.card_cell_two` counts one face.
* `TauCeti.HandlePolygon.isEmpty_cell_of_three_le` rules out cells in dimensions three and higher.

## References

* The cell construction follows lean-low-dimensional-topology.
  [CanonicalHandleCW] · [Apache License 2.0]

[CanonicalHandleCW]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Topology/Genus/CanonicalHandleCW.lean
[Apache License 2.0]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
-/

public section

noncomputable section

open Set Metric Filter Topology

namespace TauCeti.HandlePolygon

-- Each edge is represented by one of the first two sides in its block.
private abbrev Edge (g : ℕ) := Fin g × Fin 2

private def edgeSide {g : ℕ} (d : Edge g) : Side g := (d.1, Fin.castAdd 2 d.2)

private theorem edgeSide_injective (g : ℕ) : Function.Injective (edgeSide (g := g)) :=
  Function.injective_id.prodMap (Fin.castAdd_injective 2 2)

private theorem mate_edgeSide {g : ℕ} (d : Edge g) :
    mate (edgeSide d) = (d.1, Fin.natAdd 2 d.2) := by
  rw [mate_def, edgeSide]
  refine Prod.ext rfl (Fin.ext ?_)
  rw [Fin.val_add, Fin.val_castAdd, Fin.val_two, Fin.val_natAdd, Nat.add_comm 2]
  exact Nat.mod_eq_of_lt (Nat.add_lt_add_right d.2.isLt 2)

private theorem edgeSide_ne_mate {g : ℕ} (d e : Edge g) : edgeSide d ≠ mate (edgeSide e) := by
  intro h
  rw [mate_edgeSide] at h
  exact Fin.castAdd_ne_natAdd d.2 e.2 (congrArg Prod.snd h)

private theorem exists_edgeSide_eq_or_mate {g : ℕ} (s : Side g) :
    ∃ d : Edge g, s = edgeSide d ∨ s = mate (edgeSide d) := by
  obtain ⟨i, j⟩ := s
  refine Fin.addCases (m := 2) (n := 2)
    (motive := fun j ↦ ∃ d, (i, j) = edgeSide d ∨ (i, j) = mate (edgeSide d)) ?_ ?_ j
  · exact fun j ↦ ⟨(i, j), Or.inl rfl⟩
  · exact fun j ↦ ⟨(i, j), Or.inr (mate_edgeSide (i, j)).symm⟩

private def edgePath {g : ℕ} (d : Edge g) (t : unitInterval) : HandlePolygon g :=
  mk g (sidePoint (edgeSide d) t)

private theorem continuous_edgePath {g : ℕ} (d : Edge g) : Continuous (edgePath d) :=
  (continuous_mk g).comp (continuous_sidePoint _)

private theorem edgePath_coordinates_eq_of_mem_Ioo_of_eq {g : ℕ} {d e : Edge g}
    {t u : unitInterval} (ht : t ∈ Ioo 0 1) (h : edgePath d t = edgePath e u) :
    d = e ∧ t = u := by
  rcases (mk_eq_mk_sidePoint_iff ht).mp h.symm with h | h
  · obtain ⟨hde, htu⟩ := sidePoint_coordinates_eq_of_mem_Ioo_of_eq ht h.symm
    exact ⟨edgeSide_injective g hde, htu⟩
  · have ht' : (t : ℝ) ∈ Ioo 0 1 :=
      ⟨unitInterval.coe_pos.mpr ht.1, unitInterval.coe_lt_one.mpr ht.2⟩
    have hs : (unitInterval.symm t : ℝ) ∈ Ioo 0 1 := by
      rw [unitInterval.coe_symm_eq]
      exact Set.Ioo.one_sub_mem ht'
    have hm := (sidePoint_coordinates_eq_of_mem_Ioo_of_eq
      ⟨unitInterval.coe_pos.mp hs.1, unitInterval.coe_lt_one.mp hs.2⟩ h.symm).1
    exact (edgeSide_ne_mate e d hm.symm).elim

private theorem edgePath_ne_vertex {g : ℕ} (d : Edge g) {t : unitInterval}
    (ht : t ∈ Ioo 0 1) : edgePath d t ≠ vertex g := by
  rw [edgePath, ne_eq, mk_eq_vertex_iff d.1.pos, sidePoint_mem_vertices_iff, not_or]
  exact ⟨ht.1.ne', ht.2.ne⟩

private def edgeCoordinate : unitInterval ≃ₜ closedBall (0 : Fin 1 → ℝ) 1 :=
  (Homeomorph.funUnique (Fin 1) unitInterval).symm.trans (cubeHomeomorphClosedBall (Fin 1))

private def edgeParam (v : Fin 1 → ℝ) : unitInterval :=
  edgeCoordinate.symm (radialRetractionToClosedBall zero_le_one v)

private theorem continuous_edgeParam : Continuous edgeParam :=
  edgeCoordinate.symm.continuous.comp (continuous_radialRetractionToClosedBall zero_le_one)

private theorem edgeParam_of_mem_closedBall {v : Fin 1 → ℝ} (hv : v ∈ closedBall 0 1) :
    edgeParam v = edgeCoordinate.symm ⟨v, hv⟩ := by
  rw [edgeParam,
    radialRetractionToClosedBall_of_norm_le zero_le_one (mem_closedBall_zero_iff.mp hv)]

private theorem edgeParam_val {v : Fin 1 → ℝ} (hv : v ∈ closedBall 0 1) :
    (edgeParam v : ℝ) = (v default + 1) / 2 := by
  rw [edgeParam_of_mem_closedBall hv, edgeCoordinate, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, Homeomorph.funUnique_apply]
  exact coe_cubeHomeomorphClosedBall_symm_apply ⟨v, hv⟩ (default : Fin 1)

private theorem edgeParam_mem_Ioo {v : Fin 1 → ℝ} (hv : v ∈ ball 0 1) :
    edgeParam v ∈ Ioo 0 1 := by
  have h : v default ∈ Ioo (-1 : ℝ) 1 := by
    simpa only [Real.ball_eq_Ioo, Pi.zero_apply, zero_sub, zero_add] using Pi.mem_ball_unique.mp hv
  refine ⟨unitInterval.coe_pos.mp ?_, unitInterval.coe_lt_one.mp ?_⟩ <;>
    rw [edgeParam_val (ball_subset_closedBall hv)] <;> linarith only [h.1, h.2]

private theorem edgeParam_edgeCoordinate (t : unitInterval) : edgeParam (edgeCoordinate t) = t := by
  rw [edgeParam_of_mem_closedBall (edgeCoordinate t).property, edgeCoordinate.symm_apply_apply]

private theorem edgeParam_image_ball : edgeParam '' ball 0 1 = Ioo 0 1 := by
  refine subset_antisymm (image_subset_iff.2 fun _ ↦ edgeParam_mem_Ioo) ?_
  intro t ht
  refine ⟨edgeCoordinate t, Pi.mem_ball_unique.mpr ?_, edgeParam_edgeCoordinate t⟩
  have hcoord := edgeParam_val (edgeCoordinate t).property
  rw [edgeParam_edgeCoordinate] at hcoord
  rw [Real.ball_eq_Ioo, Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
  exact ⟨by linarith only [hcoord, unitInterval.coe_pos.mpr ht.1],
    by linarith only [hcoord, unitInterval.coe_lt_one.mpr ht.2]⟩

private def edgeMap {g : ℕ} (d : Edge g) : (Fin 1 → ℝ) → HandlePolygon g :=
  edgePath d ∘ edgeParam

private theorem edgeMap_apply {g : ℕ} (d : Edge g) (v : Fin 1 → ℝ) :
    edgeMap d v = edgePath d (edgeParam v) := rfl

private theorem continuous_edgeMap {g : ℕ} (d : Edge g) : Continuous (edgeMap d) :=
  (continuous_edgePath d).comp continuous_edgeParam

private theorem edgeMap_injOn_ball {g : ℕ} (d : Edge g) : InjOn (edgeMap d) (ball 0 1) := by
  intro v hv w hw h
  rw [edgeMap_apply, edgeMap_apply] at h
  have ht := (edgePath_coordinates_eq_of_mem_Ioo_of_eq (edgeParam_mem_Ioo hv) h).2
  rw [edgeParam_of_mem_closedBall (ball_subset_closedBall hv),
    edgeParam_of_mem_closedBall (ball_subset_closedBall hw)] at ht
  exact congrArg Subtype.val (edgeCoordinate.symm.injective ht)

private def edgeCell {g : ℕ} (d : Edge g) :
    PartialEquiv (Fin 1 → ℝ) (HandlePolygon g) :=
  (edgeMap_injOn_ball d).toPartialEquiv (edgeMap d) (ball 0 1)

private theorem coe_edgeCell {g : ℕ} (d : Edge g) : ⇑(edgeCell d) = edgeMap d := rfl

private theorem edgePath_mem_image_closedBall {g : ℕ} (d : Edge g) (t : unitInterval) :
    edgePath d t ∈ edgeMap d '' closedBall 0 1 :=
  ⟨edgeCoordinate t, (edgeCoordinate t).property, by rw [edgeMap_apply, edgeParam_edgeCoordinate]⟩

private theorem edgeMap_eq_vertex_of_mem_sphere {g : ℕ} (d : Edge g) {v : Fin 1 → ℝ}
    (hv : v ∈ sphere 0 1) : edgeMap d v = vertex g := by
  have h : v default = -1 ∨ v default = 1 := by
    simpa only [Pi.zero_apply, Real.sphere_eq_pair 0 zero_le_one, zero_sub, zero_add,
      mem_insert_iff, mem_singleton_iff] using Pi.mem_sphere_unique.mp hv
  rw [edgeMap_apply, edgePath, mk_eq_vertex_iff d.1.pos, sidePoint_mem_vertices_iff]
  rcases h with h | h
  · refine Or.inl (Set.Icc.coe_eq_zero.mp ?_)
    rw [edgeParam_val (sphere_subset_closedBall hv), h]
    norm_num
  · refine Or.inr (Set.Icc.coe_eq_one.mp ?_)
    rw [edgeParam_val (sphere_subset_closedBall hv), h]
    norm_num

private theorem continuousOn_edgeCell_symm {g : ℕ} (d : Edge g) :
    ContinuousOn (edgeCell d).symm (edgeCell d).target := by
  rw [edgeCell, InjOn.toPartialEquiv, BijOn.toPartialEquiv_symm_apply, BijOn.toPartialEquiv_target]
  refine (continuous_edgeMap d).continuousOn.continuousOn_invFunOn_image_of_isCompact
    (isCompact_closedBall 0 1) ball_subset_closedBall (edgeMap_injOn_ball d) ?_
  rw [closedBall_sdiff_ball, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  rw [edgeMap_eq_vertex_of_mem_sphere d hv, edgeMap_apply] at h
  exact edgePath_ne_vertex d (edgeParam_mem_Ioo hw) h

private abbrev squareLinearEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  TauCeti.periodCoordEquiv TauCeti.im_conj_one_mul_I_ne_zero

private def faceParam (v : Fin 2 → ℝ) : Disk :=
  radialRetractionToClosedBall zero_le_one (squareLinearEquiv.unitBallHomeomorph v)

private theorem faceParam_val {v : Fin 2 → ℝ} (hv : v ∈ closedBall 0 1) :
    (faceParam v : ℂ) = squareLinearEquiv.unitBallHomeomorph v := by
  have h := squareLinearEquiv.norm_unitBallHomeomorph_le_one_iff.mpr
    (mem_closedBall_zero_iff.mp hv)
  exact congrArg (fun z : Disk ↦ (z : ℂ))
    (radialRetractionToClosedBall_of_norm_le zero_le_one h)

private theorem norm_faceParam_lt_one {v : Fin 2 → ℝ} (hv : v ∈ ball 0 1) :
    ‖(faceParam v : ℂ)‖ < 1 := by
  rw [faceParam_val (ball_subset_closedBall hv)]
  exact squareLinearEquiv.norm_unitBallHomeomorph_lt_one_iff.mpr (mem_ball_zero_iff.mp hv)

private theorem norm_faceParam_eq_one_of_mem_sphere {v : Fin 2 → ℝ} (hv : v ∈ sphere 0 1) :
    ‖(faceParam v : ℂ)‖ = 1 := by
  rw [faceParam_val (sphere_subset_closedBall hv)]
  exact squareLinearEquiv.norm_unitBallHomeomorph_eq_one_iff.mpr (mem_sphere_zero_iff_norm.mp hv)

private theorem faceParam_image_ball : faceParam '' ball 0 1 = {z : Disk | ‖(z : ℂ)‖ < 1} := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact norm_faceParam_lt_one hv
  · intro hz
    have hz' : (z : ℂ) ∈ squareLinearEquiv.unitBallHomeomorph '' ball 0 1 := by
      rw [squareLinearEquiv.image_unitBallHomeomorph_ball]
      exact mem_ball_zero_iff.mpr hz
    obtain ⟨v, hv, heq⟩ := hz'
    exact ⟨v, hv, Subtype.ext ((faceParam_val (ball_subset_closedBall hv)).trans heq)⟩

private def faceMap (g : ℕ) : (Fin 2 → ℝ) → HandlePolygon g := mk g ∘ faceParam

private theorem faceMap_apply (g : ℕ) (v : Fin 2 → ℝ) :
    faceMap g v = mk g (faceParam v) := rfl

private theorem continuous_faceMap (g : ℕ) : Continuous (faceMap g) :=
  (continuous_mk g).comp (continuous_radialRetractionToClosedBall zero_le_one |>.comp
    squareLinearEquiv.unitBallHomeomorph.continuous)

private theorem faceMap_injOn_ball (g : ℕ) : InjOn (faceMap g) (ball 0 1) := by
  intro v hv w hw h
  rw [faceMap_apply, faceMap_apply] at h
  have hparam := eq_of_norm_lt_one_of_mk_eq (norm_faceParam_lt_one hv) h
  apply squareLinearEquiv.unitBallHomeomorph.injective
  rw [← faceParam_val (ball_subset_closedBall hv),
    ← faceParam_val (ball_subset_closedBall hw), hparam]

private def faceCell (g : ℕ) : PartialEquiv (Fin 2 → ℝ) (HandlePolygon g) :=
  (faceMap_injOn_ball g).toPartialEquiv (faceMap g) (ball 0 1)

private theorem coe_faceCell (g : ℕ) : ⇑(faceCell g) = faceMap g := rfl

private theorem faceMap_ne_mk_of_norm_eq_one (g : ℕ) {v : Fin 2 → ℝ} (hv : v ∈ ball 0 1)
    {z : Disk} (hz : ‖(z : ℂ)‖ = 1) : faceMap g v ≠ mk g z := by
  rw [faceMap_apply]
  intro h
  have hnorm := norm_faceParam_lt_one hv
  rw [eq_of_norm_lt_one_of_mk_eq hnorm h, hz] at hnorm
  exact (lt_irrefl 1) hnorm

private theorem continuousOn_faceCell_symm (g : ℕ) :
    ContinuousOn (faceCell g).symm (faceCell g).target := by
  rw [faceCell, InjOn.toPartialEquiv, BijOn.toPartialEquiv_symm_apply, BijOn.toPartialEquiv_target]
  refine (continuous_faceMap g).continuousOn.continuousOn_invFunOn_image_of_isCompact
    (isCompact_closedBall 0 1) ball_subset_closedBall (faceMap_injOn_ball g) ?_
  rw [closedBall_sdiff_ball, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  rw [faceMap_apply g v] at h
  exact faceMap_ne_mk_of_norm_eq_one g hw (norm_faceParam_eq_one_of_mem_sphere hv) h

private theorem faceMap_image_closedBall (g : ℕ) : faceMap g '' closedBall 0 1 = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨z, rfl⟩ := mk_surjective g q
  have hz : (z : ℂ) ∈ closedBall 0 1 := z.property
  rw [← squareLinearEquiv.image_unitBallHomeomorph_closedBall] at hz
  obtain ⟨v, hv, heq⟩ := hz
  refine ⟨v, hv, ?_⟩
  rw [faceMap_apply]
  exact congrArg (mk g) (Subtype.ext ((faceParam_val hv).trans heq))

private theorem faceMap_mem_closedEdge_of_mem_sphere {g : ℕ} (hg : 0 < g) {v : Fin 2 → ℝ}
    (hv : v ∈ sphere 0 1) : ∃ d : Edge g, faceMap g v ∈ edgeMap d '' closedBall 0 1 := by
  obtain ⟨s, t, hs⟩ := exists_sidePoint_eq_of_norm_eq_one hg
    (norm_faceParam_eq_one_of_mem_sphere hv)
  have hs' : faceMap g v = mk g (sidePoint s t) :=
    (faceMap_apply g v).trans (congrArg (mk g) hs.symm)
  obtain ⟨d, hd | hd⟩ := exists_edgeSide_eq_or_mate s
  · refine ⟨d, ?_⟩
    rw [hs', hd]
    exact edgePath_mem_image_closedBall d t
  · refine ⟨d, ?_⟩
    have hm := mk_sidePoint_eq_mate (edgeSide d) (unitInterval.symm t)
    rw [unitInterval.symm_symm] at hm
    rw [hs', hd, ← hm]
    exact edgePath_mem_image_closedBall d (unitInterval.symm t)

private def vertexCell (g : ℕ) : PartialEquiv (Fin 0 → ℝ) (HandlePolygon g) :=
  PartialEquiv.single 0 (vertex g)

private theorem coe_vertexCell (g : ℕ) : ⇑(vertexCell g) = fun _ ↦ vertex g := rfl

private theorem coe_vertexCell_symm (g : ℕ) : ⇑(vertexCell g).symm = fun _ ↦ 0 := rfl

private theorem disjoint_vertex_edge {g : ℕ} (d : Edge g) :
    Disjoint (vertexCell g '' ball 0 1) (edgeCell d '' ball 0 1) := by
  rw [coe_vertexCell, coe_edgeCell, disjoint_left]
  rintro _ ⟨v, _, rfl⟩ ⟨w, hw, h⟩
  rw [edgeMap_apply] at h
  exact edgePath_ne_vertex d (edgeParam_mem_Ioo hw) h

private theorem disjoint_face_vertex (g : ℕ) :
    Disjoint (faceCell g '' ball 0 1) (vertexCell g '' ball 0 1) := by
  rw [coe_faceCell, coe_vertexCell, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  rw [vertex_eq_mk_one] at h
  exact faceMap_ne_mk_of_norm_eq_one g hv (by simp) h.symm

private theorem disjoint_face_edge {g : ℕ} (d : Edge g) :
    Disjoint (faceCell g '' ball 0 1) (edgeCell d '' ball 0 1) := by
  rw [coe_faceCell, coe_edgeCell, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  rw [edgeMap_apply, edgePath] at h
  exact faceMap_ne_mk_of_norm_eq_one g hv (norm_sidePoint (edgeSide d) (edgeParam w)) h.symm

private theorem disjoint_edge_edge {g : ℕ} {d e : Edge g} (hde : d ≠ e) :
    Disjoint (edgeCell d '' ball 0 1) (edgeCell e '' ball 0 1) := by
  rw [coe_edgeCell, coe_edgeCell, disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  rw [edgeMap_apply, edgeMap_apply] at h
  exact hde (edgePath_coordinates_eq_of_mem_Ioo_of_eq (edgeParam_mem_Ioo hv) h.symm).1

private abbrev Cell (g : ℕ) : ℕ → Type
  | 0 => PUnit
  | 1 => Edge g
  | 2 => PUnit
  | _ + 3 => PEmpty

private theorem cell_finite (g : ℕ) (n : ℕ) : Finite (Cell g n) :=
  match n with
  | 0 => inferInstanceAs (Finite PUnit)
  | 1 => inferInstanceAs (Finite (Edge g))
  | 2 => inferInstanceAs (Finite PUnit)
  | _ + 3 => inferInstanceAs (Finite PEmpty)

private theorem cell_isEmpty {g n : ℕ} (hn : 3 ≤ n) : IsEmpty (Cell g n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact inferInstanceAs (IsEmpty PEmpty)

private theorem cell_dim {g n : ℕ} (i : Cell g n) : n = 0 ∨ n = 1 ∨ n = 2 := by
  by_contra! h
  exact (cell_isEmpty (by omega : 3 ≤ n)).false i

private def cellMap (g : ℕ) :
    (n : ℕ) → Cell g n → PartialEquiv (Fin n → ℝ) (HandlePolygon g)
  | 0, _ => vertexCell g
  | 1, d => edgeCell d
  | 2, _ => faceCell g
  | _ + 3, i => nomatch i

private theorem cellMap_zero (g : ℕ) (i : Cell g 0) : cellMap g 0 i = vertexCell g := rfl

private theorem cellMap_one (g : ℕ) (d : Cell g 1) : cellMap g 1 d = edgeCell d := rfl

private theorem cellMap_two (g : ℕ) (i : Cell g 2) : cellMap g 2 i = faceCell g := rfl

private theorem cellMap_source (g n : ℕ) (i : Cell g n) : (cellMap g n i).source = ball 0 1 := by
  rcases cell_dim i with rfl | rfl | rfl
  · rw [cellMap_zero, vertexCell, PartialEquiv.single_source,
      ball_eq_singleton_of_subsingleton zero_lt_one]
  · rw [cellMap_one, edgeCell, InjOn.toPartialEquiv, BijOn.toPartialEquiv_source]
  · rw [cellMap_two, faceCell, InjOn.toPartialEquiv, BijOn.toPartialEquiv_source]

private theorem cellMap_continuousOn (g n : ℕ) (i : Cell g n) :
    ContinuousOn (cellMap g n i) (closedBall 0 1) := by
  rcases cell_dim i with rfl | rfl | rfl
  · rw [cellMap_zero, coe_vertexCell]
    exact continuous_const.continuousOn
  · rw [cellMap_one, coe_edgeCell]
    exact (continuous_edgeMap i).continuousOn
  · rw [cellMap_two, coe_faceCell]
    exact (continuous_faceMap g).continuousOn

private theorem cellMap_symm_continuousOn (g n : ℕ) (i : Cell g n) :
    ContinuousOn (cellMap g n i).symm (cellMap g n i).target := by
  rcases cell_dim i with rfl | rfl | rfl
  · rw [cellMap_zero, coe_vertexCell_symm]
    exact continuous_const.continuousOn
  · rw [cellMap_one]
    exact continuousOn_edgeCell_symm i
  · rw [cellMap_two]
    exact continuousOn_faceCell_symm g

private theorem cellMap_pairwiseDisjoint (g : ℕ) :
    (univ : Set (Σ n, Cell g n)).PairwiseDisjoint
      (fun ni ↦ cellMap g ni.1 ni.2 '' ball 0 1) := by
  simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
  rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
  rcases cell_dim i with rfl | rfl | rfl <;> rcases cell_dim j with rfl | rfl | rfl <;>
    simp only [cellMap_zero, cellMap_one, cellMap_two]
  · have hij : i = j := Subsingleton.elim (α := PUnit) i j
    subst j
    exact (hne rfl).elim
  · exact disjoint_vertex_edge j
  · exact (disjoint_face_vertex g).symm
  · exact (disjoint_vertex_edge i).symm
  · exact disjoint_edge_edge (fun hij ↦ hne (congrArg (Sigma.mk 1) hij))
  · exact (disjoint_face_edge i).symm
  · exact disjoint_face_vertex g
  · exact disjoint_face_edge j
  · have hij : i = j := Subsingleton.elim (α := PUnit) i j
    subst j
    exact (hne rfl).elim

private theorem cellMap_mapsTo (g : ℕ) (hg : 0 < g) (n : ℕ) (i : Cell g n) :
    MapsTo (cellMap g n i) (sphere 0 1) (⋃ (m < n) (j : Cell g m),
      cellMap g m j '' closedBall 0 1) := by
  rcases cell_dim i with rfl | rfl | rfl
  · exact fun _ hv ↦ ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hv).elim
  · rw [cellMap_one, coe_edgeCell]
    intro v hv
    rw [edgeMap_eq_vertex_of_mem_sphere i hv]
    refine mem_iUnion.mpr
      ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_one, mem_iUnion.mpr ⟨PUnit.unit, ?_⟩⟩⟩
    rw [cellMap_zero, coe_vertexCell]
    exact ⟨0, by simp, rfl⟩
  · rw [cellMap_two, coe_faceCell]
    intro v hv
    obtain ⟨d, hd⟩ := faceMap_mem_closedEdge_of_mem_sphere hg hv
    refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨by decide, mem_iUnion.mpr ⟨d, ?_⟩⟩⟩
    simpa only [cellMap_one, coe_edgeCell] using hd

private theorem cellMap_closedBall_union (g : ℕ) :
    (⋃ (n : ℕ) (j : Cell g n), cellMap g n j '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro q
  refine mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨PUnit.unit, ?_⟩⟩
  rw [cellMap_two, coe_faceCell, faceMap_image_closedBall]
  exact mem_univ _

/-- The CW structure on the positive-genus handle polygon quotient. -/
@[instance_reducible]
def cwComplex (g : ℕ) (hg : 0 < g) : CWComplex (univ : Set (HandlePolygon g)) :=
  CWComplex.mkFinite univ (Cell g) (cellMap g)
    ((eventually_ge_atTop 3).mono fun _ hn ↦ cell_isEmpty hn) (cell_finite g)
    (cellMap_source g) (cellMap_continuousOn g) (cellMap_symm_continuousOn g)
    (cellMap_pairwiseDisjoint g) (cellMap_mapsTo g hg) (cellMap_closedBall_union g)

/-- The handle polygon CW structure has finitely many cells. -/
theorem finite_cwComplex (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    RelCWComplex.Finite (univ : Set (HandlePolygon g)) :=
  CWComplex.finite_mkFinite univ (Cell g) (cellMap g)
    ((eventually_ge_atTop 3).mono fun _ hn ↦ cell_isEmpty hn) (cell_finite g)
    (cellMap_source g) (cellMap_continuousOn g) (cellMap_symm_continuousOn g)
    (cellMap_pairwiseDisjoint g) (cellMap_mapsTo g hg) (cellMap_closedBall_union g)

private theorem cwComplex_cell_eq (g : ℕ) (hg : 0 < g) (n : ℕ) :
    let _ := cwComplex g hg
    RelCWComplex.cell (univ : Set (HandlePolygon g)) n = Cell g n := by
  -- The relative instance of an absolute CW complex uses the same cell family.
  change @Topology.CWComplex.cell _ _ _ (cwComplex g hg) n = Cell g n
  simp only [CWComplex.mkFinite_cell, RelCWComplex.mkFinite_cell]

private theorem cwComplex_map_eq (g : ℕ) (hg : 0 < g) (n : ℕ)
    (i : letI := cwComplex g hg; RelCWComplex.cell (univ : Set (HandlePolygon g)) n) :
    letI := cwComplex g hg
    RelCWComplex.map (C := univ) n i = cellMap g n (Equiv.cast (cwComplex_cell_eq g hg n) i) :=
  rfl

/-- The `1`-cells are indexed by the handle and one of its first two sides. -/
def cellOneEquiv (g : ℕ) (hg : 0 < g) :
    letI := cwComplex g hg
    RelCWComplex.cell (univ : Set (HandlePolygon g)) 1 ≃ Fin g × Fin 2 :=
  Equiv.cast (cwComplex_cell_eq g hg 1)

/-- The open `0`-cell is the singleton containing the common vertex. -/
theorem openCell_zero (g : ℕ) (hg : 0 < g)
    (i : letI := cwComplex g hg; RelCWComplex.cell (univ : Set (HandlePolygon g)) 0) :
    letI := cwComplex g hg
    RelCWComplex.openCell (C := univ) 0 i = {vertex g} := by
  let := cwComplex g hg
  rw [RelCWComplex.openCell_zero_eq_singleton, cwComplex_map_eq, cellMap_zero, coe_vertexCell]

/-- The open `1`-cell is the image of the interior of its representative side. -/
theorem openCell_one (g : ℕ) (hg : 0 < g)
    (i : letI := cwComplex g hg; RelCWComplex.cell (univ : Set (HandlePolygon g)) 1) :
    letI := cwComplex g hg
    RelCWComplex.openCell (C := univ) 1 i = (mk g ∘
      sidePoint ((cellOneEquiv g hg i).1, Fin.castAdd 2 (cellOneEquiv g hg i).2)) '' Ioo 0 1 := by
  let := cwComplex g hg
  rw [RelCWComplex.openCell, cwComplex_map_eq, cellMap_one, coe_edgeCell, edgeMap, image_comp,
    edgeParam_image_ball]
  rfl

/-- The open `2`-cell is the image of the interior of the disk. -/
theorem openCell_two (g : ℕ) (hg : 0 < g)
    (i : letI := cwComplex g hg; RelCWComplex.cell (univ : Set (HandlePolygon g)) 2) :
    letI := cwComplex g hg
    RelCWComplex.openCell (C := univ) 2 i = mk g '' {z : Disk | ‖(z : ℂ)‖ < 1} := by
  let := cwComplex g hg
  rw [RelCWComplex.openCell, cwComplex_map_eq, cellMap_two, coe_faceCell, faceMap, image_comp,
    faceParam_image_ball]

/-- The positive-genus handle polygon has one vertex cell. -/
theorem card_cell_zero (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 0) = 1 := by
  simp [cwComplex_cell_eq g hg, Cell]

/-- The positive-genus handle polygon has two edge cells per handle. -/
theorem card_cell_one (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 1) = 2 * g := by
  simp [Nat.card_congr (cellOneEquiv g hg), mul_comm]

/-- The positive-genus handle polygon has one face cell. -/
theorem card_cell_two (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 2) = 1 := by
  simp [cwComplex_cell_eq g hg, Cell]

/-- The positive-genus handle polygon has no cells of dimension at least three. -/
theorem isEmpty_cell_of_three_le (g : ℕ) (hg : 0 < g) (n : ℕ) (hn : 3 ≤ n) :
    let _ := cwComplex g hg
    IsEmpty (RelCWComplex.cell (univ : Set (HandlePolygon g)) n) := by
  simpa only [cwComplex_cell_eq g hg] using (cell_isEmpty (g := g) hn)

private def diskHomeomorphZero : Disk ≃ₜ HandlePolygon 0 := by
  have hinj : Function.Injective (mk 0) := by
    intro x y h
    apply eq_equivalence.eqvGen_iff.mp
    refine Relation.EqvGen.mono (p := Eq) (fun _ _ hxy ↦ ?_) x y
      (mk_eq_mk_iff_gluingSetoid.mp h)
    obtain ⟨d, -, -, -⟩ := sideIdent_iff.mp hxy
    exact d.1.elim0
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨isQuotientMap_mk 0, hinj⟩).homeomorph (mk 0)

instance (g : ℕ) : FiniteCWType (HandlePolygon g) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact diskHomeomorphZero.symm.finiteCWType
  · let := cwComplex g hg
    let := finite_cwComplex g hg
    exact (Homeomorph.Set.univ (HandlePolygon g)).symm.finiteCWType

end TauCeti.HandlePolygon
