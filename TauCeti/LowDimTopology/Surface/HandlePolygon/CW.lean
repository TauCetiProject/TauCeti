/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import TauCeti.LowDimTopology.Surface.HandlePolygon.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.LocalAtTarget
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Topology.Maps.IsInducing
import TauCeti.Topology.MetricSpace.Pseudo.Pi

/-!
# CW structure of the canonical handle polygon

The vertices coalesce into one cell. The first two sides in each block parameterize the
open edges, and the disk interior parameterizes the open face. The face's characteristic
map takes the unit square onto the quotient, with its boundary in the closed edges.

## Main results

* `TauCeti.HandlePolygon.cwComplex` gives the CW structure on the positive-genus quotient.
* `TauCeti.HandlePolygon.finite_cwComplex` and the cell count lemmas show that this structure has
  one vertex, two edges per handle and one face.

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

private theorem edgeSide_injective (g : ℕ) : Function.Injective (edgeSide (g := g)) := by
  intro d e h
  exact Prod.ext (congrArg (fun s : Side g ↦ s.1) h)
    (Fin.ext (congrArg (fun s : Side g ↦ s.2.val) h))

private theorem mate_edgeSide_val {g : ℕ} (d : Edge g) :
    (mate (edgeSide d)).2.val = d.2.val + 2 := by
  rw [mate_def]
  change (d.2.val + 2) % 4 = d.2.val + 2
  exact Nat.mod_eq_of_lt (by have := d.2.isLt; omega)

private theorem edgeSide_ne_mate {g : ℕ} (d e : Edge g) : edgeSide d ≠ mate (edgeSide e) := by
  intro h
  have hv : d.2.val = (mate (edgeSide e)).2.val := congrArg (fun s : Side g ↦ s.2.val) h
  rw [mate_edgeSide_val] at hv
  have := d.2.isLt
  omega

private theorem exists_edgeSide_eq_or_mate {g : ℕ} (s : Side g) :
    ∃ d : Edge g, s = edgeSide d ∨ s = mate (edgeSide d) := by
  obtain ⟨i, j⟩ := s
  refine Fin.addCases (m := 2) (n := 2)
    (motive := fun j ↦ ∃ d, (i, j) = edgeSide d ∨ (i, j) = mate (edgeSide d)) ?_ ?_ j
  · exact fun j ↦ ⟨(i, j), Or.inl rfl⟩
  · intro j
    refine ⟨(i, j), Or.inr (Prod.ext ?_ (Fin.ext ?_))⟩
    · rw [mate_def]
      rfl
    · rw [mate_edgeSide_val]
      exact add_comm _ _

private theorem symm_mem_Ioo {t : unitInterval} (ht : t ∈ Ioo 0 1) :
    unitInterval.symm t ∈ Ioo 0 1 := by
  exact ⟨unitInterval.pos_iff_ne_zero.mpr (mt unitInterval.symm_eq_zero.mp ht.2.ne),
    unitInterval.lt_one_iff_ne_one.mpr (mt unitInterval.symm_eq_one.mp ht.1.ne')⟩

private def edgePath {g : ℕ} (d : Edge g) (t : unitInterval) : HandlePolygon g :=
  mk g (sidePoint (edgeSide d) t)

private theorem continuous_edgePath {g : ℕ} (d : Edge g) : Continuous (edgePath d) :=
  (continuous_mk g).comp (continuous_sidePoint _)

private theorem edgePath_inj_of_mem_Ioo {g : ℕ} {d e : Edge g} {t u : unitInterval}
    (ht : t ∈ Ioo 0 1) (h : edgePath e u = edgePath d t) : e = d ∧ u = t := by
  rcases (mk_eq_mk_sidePoint_iff ht).mp h with h | h
  · obtain ⟨hde, htu⟩ := sidePoint_inj_of_mem_Ioo ht h.symm
    exact ⟨(edgeSide_injective g hde).symm, htu.symm⟩
  · have hm := (sidePoint_inj_of_mem_Ioo (symm_mem_Ioo ht) h.symm).1
    exact (edgeSide_ne_mate e d hm.symm).elim

private theorem edgePath_ne_vertex {g : ℕ} (d : Edge g) {t : unitInterval}
    (ht : t ∈ Ioo 0 1) : edgePath d t ≠ vertex g := by
  intro h
  have h₀ : sidePoint (edgeSide d) 0 ∈ vertices g := by simp
  have hmem :=
    (mem_vertices_iff_of_mk_eq ((mk_eq_vertex_of_mem_vertices h₀).trans h.symm)).mp h₀
  exact ((sidePoint_mem_vertices_iff _ _).mp hmem).elim ht.1.ne' ht.2.ne

private theorem isEmbedding_edgePath {g : ℕ} (d : Edge g) :
    IsEmbedding ((Ioo (0 : unitInterval) 1).domRestrict (edgePath d)) := by
  let s := edgePath d '' Ioo 0 1
  let f := s.restrictPreimage (edgePath d)
  have hcont := continuous_edgePath d
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨t, ht, hx⟩ := x.property
    have hy : edgePath d y.val = edgePath d t := (congrArg Subtype.val hxy).symm.trans hx.symm
    exact Subtype.ext ((edgePath_inj_of_mem_Ioo ht hx.symm).2.trans
      (edgePath_inj_of_mem_Ioo ht hy).2.symm)
  have hf : IsEmbedding f := (IsClosedEmbedding.of_continuous_injective_isClosedMap
    hcont.restrictPreimage hinj (hcont.isClosedMap.restrictPreimage s)).isEmbedding
  have hs : Ioo (0 : unitInterval) 1 ⊆ edgePath d ⁻¹' s := fun _ ht ↦
    mem_image_of_mem (edgePath d) ht
  exact (IsEmbedding.subtypeVal.comp hf).comp (IsEmbedding.inclusion hs)

private def edgeParam (v : Fin 1 → ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one ((v 0 + 1) / 2)

private theorem continuous_edgeParam : Continuous edgeParam :=
  continuous_projIcc.comp (by fun_prop)

private theorem edgeParam_val {v : Fin 1 → ℝ} (hv : v ∈ closedBall 0 1) :
    (edgeParam v : ℝ) = (v 0 + 1) / 2 := by
  have h : -1 ≤ v 0 ∧ v 0 ≤ 1 := by
    simpa [Real.closedBall_eq_Icc] using Pi.mem_closedBall_unique.1 hv
  unfold edgeParam
  rw [projIcc_of_mem zero_le_one (show (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 from
    ⟨by linarith only [h.1], by linarith only [h.2]⟩)]

private theorem edgeParam_mem_Ioo {v : Fin 1 → ℝ} (hv : v ∈ ball 0 1) :
    edgeParam v ∈ Ioo 0 1 := by
  have h : -1 < v 0 ∧ v 0 < 1 := by
    simpa [Real.ball_eq_Ioo] using Pi.mem_ball_unique.1 hv
  change (edgeParam v : ℝ) ∈ Ioo 0 1
  rw [edgeParam_val (ball_subset_closedBall hv)]
  constructor <;> linarith only [h.1, h.2]

private def edgeCoordinate (t : unitInterval) : Fin 1 → ℝ := fun _ ↦ 2 * (t : ℝ) - 1

private theorem continuous_edgeCoordinate : Continuous edgeCoordinate := by
  exact continuous_pi fun _ ↦ (continuous_const.mul continuous_subtypeVal).sub continuous_const

private theorem edgeCoordinate_mem_closedBall (t : unitInterval) :
    edgeCoordinate t ∈ closedBall 0 1 := by
  have h : -1 ≤ 2 * (t : ℝ) - 1 ∧ 2 * (t : ℝ) - 1 ≤ 1 :=
    ⟨by linarith only [t.property.1], by linarith only [t.property.2]⟩
  exact Pi.mem_closedBall_unique.2 (by simpa [Real.closedBall_eq_Icc, edgeCoordinate] using h)

private theorem edgeParam_edgeCoordinate (t : unitInterval) : edgeParam (edgeCoordinate t) = t := by
  apply Subtype.ext
  rw [edgeParam_val (edgeCoordinate_mem_closedBall t)]
  dsimp [edgeCoordinate]
  ring

private theorem edgeCoordinate_edgeParam {v : Fin 1 → ℝ} (hv : v ∈ closedBall 0 1) :
    edgeCoordinate (edgeParam v) = v := by
  funext i
  rw [Subsingleton.elim i 0]
  change 2 * (edgeParam v : ℝ) - 1 = v 0
  rw [edgeParam_val hv]
  ring

private def edgeMap {g : ℕ} (d : Edge g) : (Fin 1 → ℝ) → HandlePolygon g :=
  edgePath d ∘ edgeParam

private theorem isEmbedding_edgeMap {g : ℕ} (d : Edge g) :
    IsEmbedding ((ball (0 : Fin 1 → ℝ) 1).domRestrict (edgeMap d)) := by
  let f : (ball (0 : Fin 1 → ℝ) 1) → Ioo (0 : unitInterval) 1 :=
    fun v ↦ ⟨edgeParam v.val, edgeParam_mem_Ioo v.property⟩
  have h : (edgeCoordinate ∘ Subtype.val) ∘ f = Subtype.val := funext fun v ↦
    edgeCoordinate_edgeParam (ball_subset_closedBall v.property)
  have hf : IsEmbedding f :=
    IsEmbedding.of_comp ((continuous_edgeParam.comp continuous_subtypeVal).subtype_mk _)
      (continuous_edgeCoordinate.comp continuous_subtypeVal) (h.symm ▸ IsEmbedding.subtypeVal)
  exact (isEmbedding_edgePath d).comp hf

private def edgeCell {g : ℕ} (d : Edge g) :
    PartialEquiv (Fin 1 → ℝ) (HandlePolygon g) :=
  (injOn_iff_injective.mpr (isEmbedding_edgeMap d).injective).toPartialEquiv (edgeMap d) (ball 0 1)

private theorem edgePath_mem_image_closedBall {g : ℕ} (d : Edge g) (t : unitInterval) :
    edgePath d t ∈ edgeMap d '' closedBall 0 1 :=
  ⟨edgeCoordinate t, edgeCoordinate_mem_closedBall t, congrArg (edgePath d)
    (edgeParam_edgeCoordinate t)⟩

private theorem edgeMap_eq_vertex_of_mem_sphere {g : ℕ} (d : Edge g) {v : Fin 1 → ℝ}
    (hv : v ∈ sphere 0 1) : edgeMap d v = vertex g := by
  have ha : |v 0| = 1 := by
    simpa [Real.dist_eq] using Pi.mem_sphere_unique.1 hv
  apply mk_eq_vertex_of_mem_vertices
  rw [sidePoint_mem_vertices_iff]
  rcases (abs_eq (zero_le_one' ℝ)).mp ha with h | h
  · right
    apply Subtype.ext
    change (edgeParam v : ℝ) = 1
    rw [edgeParam_val (sphere_subset_closedBall hv), h]
    norm_num
  · left
    apply Subtype.ext
    change (edgeParam v : ℝ) = 0
    rw [edgeParam_val (sphere_subset_closedBall hv), h]
    norm_num

private def squareLinearEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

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

private def faceMap (g : ℕ) : (Fin 2 → ℝ) → HandlePolygon g := mk g ∘ faceParam

private theorem continuous_faceMap (g : ℕ) : Continuous (faceMap g) :=
  (continuous_mk g).comp (continuous_radialRetractionToClosedBall zero_le_one |>.comp
    squareLinearEquiv.unitBallHomeomorph.continuous)

private theorem isEmbedding_faceMap (g : ℕ) :
    IsEmbedding ((ball (0 : Fin 2 → ℝ) 1).domRestrict (faceMap g)) := by
  let f : (ball (0 : Fin 2 → ℝ) 1) → {z : Disk | ‖(z : ℂ)‖ < 1} :=
    fun v ↦ ⟨faceParam v.val, norm_faceParam_lt_one v.property⟩
  have hf : IsEmbedding f := by
    apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp
    change IsEmbedding (fun v : ball (0 : Fin 2 → ℝ) 1 ↦ (faceParam v : ℂ))
    have h : (fun v : ball (0 : Fin 2 → ℝ) 1 ↦ (faceParam v : ℂ)) =
        squareLinearEquiv.unitBallHomeomorph ∘ Subtype.val :=
      funext fun v ↦ faceParam_val (ball_subset_closedBall v.property)
    rw [h]
    exact squareLinearEquiv.unitBallHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  exact (isOpenEmbedding_mk_interior g).isEmbedding.comp hf

private def faceCell (g : ℕ) : PartialEquiv (Fin 2 → ℝ) (HandlePolygon g) :=
  (injOn_iff_injective.mpr (isEmbedding_faceMap g).injective).toPartialEquiv (faceMap g) (ball 0 1)

private theorem faceMap_ne_mk_of_norm_eq_one (g : ℕ) {v : Fin 2 → ℝ} (hv : v ∈ ball 0 1)
    {z : Disk} (hz : ‖(z : ℂ)‖ = 1) : faceMap g v ≠ mk g z := by
  intro h
  have hnorm := norm_faceParam_lt_one hv
  have he := eq_of_mk_eq_of_norm_lt_one (g := g) hnorm h
  rw [he, hz] at hnorm
  exact lt_irrefl _ hnorm

private theorem faceMap_image_closedBall (g : ℕ) : faceMap g '' closedBall 0 1 = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨z, rfl⟩ := surjective_mk g q
  let v := squareLinearEquiv.unitBallHomeomorph.symm (z : ℂ)
  have hv : v ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr
    (squareLinearEquiv.norm_unitBallHomeomorph_symm_le_one_iff.mpr
      (mem_closedBall_zero_iff.mp z.property))
  refine ⟨v, hv, congrArg (mk g) (Subtype.ext ?_)⟩
  rw [faceParam_val hv]
  exact Homeomorph.apply_symm_apply _ _

private theorem faceMap_mem_closedEdge_of_mem_sphere {g : ℕ} (hg : 0 < g) {v : Fin 2 → ℝ}
    (hv : v ∈ sphere 0 1) : ∃ d : Edge g, faceMap g v ∈ edgeMap d '' closedBall 0 1 := by
  have h : ‖(faceParam v : ℂ)‖ = 1 := by
    rw [faceParam_val (sphere_subset_closedBall hv)]
    exact squareLinearEquiv.norm_unitBallHomeomorph_eq_one_iff.mpr (mem_sphere_zero_iff_norm.mp hv)
  obtain ⟨s, t, hs⟩ := exists_sidePoint_eq_of_norm_eq_one hg h
  have hs' : faceMap g v = mk g (sidePoint s t) := congrArg (mk g) hs.symm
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

private theorem disjoint_vertex_edge {g : ℕ} (d : Edge g) :
    Disjoint (vertexCell g '' ball 0 1) (edgeCell d '' ball 0 1) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨v, _, rfl⟩ ⟨w, hw, h⟩
  exact edgePath_ne_vertex d (edgeParam_mem_Ioo hw) h

private theorem disjoint_face_vertex (g : ℕ) :
    Disjoint (faceCell g '' ball 0 1) (vertexCell g '' ball 0 1) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  change vertex g = faceMap g v at h
  rw [vertex_eq_mk_one] at h
  exact faceMap_ne_mk_of_norm_eq_one g hv (by simp) h.symm

private theorem disjoint_face_edge {g : ℕ} (d : Edge g) :
    Disjoint (faceCell g '' ball 0 1) (edgeCell d '' ball 0 1) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  exact faceMap_ne_mk_of_norm_eq_one g hv (norm_sidePoint (edgeSide d) (edgeParam w)) h.symm

private theorem disjoint_edge_edge {g : ℕ} {d e : Edge g} (hde : d ≠ e) :
    Disjoint (edgeCell d '' ball 0 1) (edgeCell e '' ball 0 1) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨v, hv, rfl⟩ ⟨w, _, h⟩
  exact hde (edgePath_inj_of_mem_Ioo (edgeParam_mem_Ioo hv) h).1.symm

private def Cell (g : ℕ) : ℕ → Type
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

private theorem cellMap_source (g n : ℕ) (i : Cell g n) : (cellMap g n i).source = ball 0 1 := by
  rcases cell_dim i with rfl | rfl | rfl
  · exact (ball_eq_singleton_of_subsingleton zero_lt_one).symm
  · rfl
  · rfl

private theorem cellMap_continuousOn (g n : ℕ) (i : Cell g n) :
    ContinuousOn (cellMap g n i) (closedBall 0 1) := by
  rcases cell_dim i with rfl | rfl | rfl
  · exact continuous_const.continuousOn
  · exact ((continuous_edgePath i).comp continuous_edgeParam).continuousOn
  · exact (continuous_faceMap g).continuousOn

private theorem cellMap_symm_continuousOn (g n : ℕ) (i : Cell g n) :
    ContinuousOn (cellMap g n i).symm (cellMap g n i).target := by
  rcases cell_dim i with rfl | rfl | rfl
  · exact continuous_const.continuousOn
  · exact (isEmbedding_edgeMap i).isInducing.continuousOn_toPartialEquiv_symm
      (injOn_iff_injective.mpr (isEmbedding_edgeMap i).injective)
  · exact (isEmbedding_faceMap g).isInducing.continuousOn_toPartialEquiv_symm
      (injOn_iff_injective.mpr (isEmbedding_faceMap g).injective)

private theorem cellMap_pairwiseDisjoint (g : ℕ) :
    (univ : Set (Σ n, Cell g n)).PairwiseDisjoint
      (fun ni ↦ cellMap g ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
  rcases cell_dim i with rfl | rfl | rfl <;> rcases cell_dim j with rfl | rfl | rfl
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
  · intro v hv
    change edgeMap i v ∈ _
    rw [edgeMap_eq_vertex_of_mem_sphere i hv]
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_one,
      mem_iUnion.mpr ⟨PUnit.unit, 0, by simp, rfl⟩⟩⟩
  · intro v hv
    obtain ⟨d, hd⟩ := faceMap_mem_closedEdge_of_mem_sphere hg hv
    exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨by decide, mem_iUnion.mpr ⟨d, hd⟩⟩⟩

private theorem cellMap_closedBall_union (g : ℕ) :
    (⋃ (n : ℕ) (j : Cell g n), cellMap g n j '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro q
  refine mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨PUnit.unit, ?_⟩⟩
  change q ∈ faceMap g '' closedBall 0 1
  rw [faceMap_image_closedBall]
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

theorem card_cell_zero (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 0) = 1 := by
  change Nat.card PUnit = 1
  simp

theorem card_cell_one (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 1) = 2 * g := by
  change Nat.card (Edge g) = 2 * g
  simp [mul_comm]

theorem card_cell_two (g : ℕ) (hg : 0 < g) :
    let _ := cwComplex g hg
    Nat.card (RelCWComplex.cell (univ : Set (HandlePolygon g)) 2) = 1 := by
  change Nat.card PUnit = 1
  simp

theorem isEmpty_cell_of_three_le (g : ℕ) (hg : 0 < g) (n : ℕ) (hn : 3 ≤ n) :
    let _ := cwComplex g hg
    IsEmpty (RelCWComplex.cell (univ : Set (HandlePolygon g)) n) := cell_isEmpty hn

end TauCeti.HandlePolygon
