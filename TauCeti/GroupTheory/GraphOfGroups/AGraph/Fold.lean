/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Fold
public import TauCeti.GroupTheory.GraphOfGroups.AGraph.Comparison
import TauCeti.GroupTheory.GraphOfGroups.Rank
import TauCeti.GroupTheory.Rank

/-!
# Folding two parallel darts of an `𝔸`-graph

Let `B` be an `𝔸`-graph and let `f₁ ≠ f₂` be two darts of `B` with the same initial vertex `x`, the
same terminal vertex `y`, the same type `e` and the same label at their start, so that their labels
are `(a, e, b₁)` and `(a, e, b₂)`. The fold identifying `f₂` with `f₁` deletes the geometric edge of
`f₂` and replaces the vertex group `B_y` by `⟨B_y, b₂⁻¹ b₁⟩`. The new generator `b₂⁻¹ b₁` is the
element read along the closed path `f₂⁻¹ f₁` at `y`. The underlying graph is the fold
`Γ_B.deleteEdge f₂` of the Serre graph of `B` (`TauCeti.SerreGraph.deleteEdgeHom`); the type map,
the base vertex, the labels and the other vertex groups are those of `B`.

The fold preserves the represented subgroup. The folding map sends `f₂` to `f₁`, and the label of
the reverse of `f₂` is that of the reverse of `f₁` up to the new generator, so that
`L(B, u₀) ≤ L(B', u₀)` (`AGraph.subgroup_le_of_serreGraphHom_of_mem_grp_base`). Conversely the
inclusion of the deletion into `B` with the enlarged vertex group gives `L(B', u₀)` inside the
subgroup represented by that enlargement, which is `L(B, u₀)` since the new generator is read along
a closed path of `B` (`AGraph.subgroup_mk_eq_of_le`).

The fold preserves finiteness and does not increase the complexity: deleting an edge parallel to
another one lowers the rank `#E - #V + 1` of the underlying graph by one, which compensates the
possible increase by one of the rank of the vertex group at `y`.

Two darts with labels that are only equivalent in the sense of `AGraph.IsFolded`, that is with
`(f₂)_α = a' (f₁)_α α_e(c)` for some `a' ∈ B_x` and `c ∈ A_e`, are given equal labels at their start
by a simple adjustment at `f₂` by `a'⁻¹` followed by a Bass–Serre move at `f₂` by `c`, which do not
change the represented subgroup, finiteness or the complexity (`AGraph.adjust`,
`AGraph.bassSerre`).

## Main definitions

* `TauCeti.GraphOfGroups.AGraph.foldParallelGen`: the element `b₂⁻¹ b₁` of `A_[y]` at the common
  terminal vertex of two darts.
* `TauCeti.GraphOfGroups.AGraph.foldParallel`: the fold of two parallel darts with the same label at
  their start.

## Main results

* `TauCeti.GraphOfGroups.AGraph.foldParallelGen_mem_loopSubgroup`: the new generator is read along
  the closed path `f₂⁻¹ f₁`.
* `TauCeti.GraphOfGroups.AGraph.subgroup_foldParallel`: the fold preserves the represented subgroup.
* `TauCeti.GraphOfGroups.AGraph.IsFinite.foldParallel`: the fold of a finite `𝔸`-graph is finite.
* `TauCeti.GraphOfGroups.AGraph.complexity_foldParallel_le`: the fold of a finite `𝔸`-graph has
  complexity at most that of the original.

## References

* I. Kapovich, R. Weidmann, A. Myasnikov, *Foldings, graphs of groups and the membership problem*,
  Internat. J. Algebra Comput. 15 (2005), §4.2 and Proposition 4.15; §6, Definition 6.1 and the
  proof of Theorem 6.2.
-/

public section

universe u v w x u' v'

namespace TauCeti

namespace GraphOfGroups

namespace AGraph

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {v₀ : Γ.V}

variable (B : AGraph.{u, v, w, x, u', v'} 𝔸 v₀) {f₁ f₂ : B.graph.E}

/-- The element `b₂⁻¹ b₁` of the vertex group `A_[y]` at the common terminal vertex `y` of two darts
`f₁` and `f₂` with end labels `b₁ = (f₁)_ω` and `b₂ = (f₂)_ω`. It is written as
`(f₂⁻¹)_α ((f₁⁻¹)_α)⁻¹`, with the labels at the start of the reverse darts read in `A_[y]`, which is
`b₂⁻¹ b₁` by the label condition `(f⁻¹)_α = (f_ω)⁻¹` (`AGraph.labelα_rev`). When `f₁` and `f₂` have
the same initial vertex and the same label at their start, it is read along the closed path
`f₂⁻¹ f₁` at `y` (`AGraph.foldParallelGen_mem_loopSubgroup`). -/
def foldParallelGen (htgt : B.graph.tgt f₁ = B.graph.tgt f₂) :
    𝔸.vertexGroup (B.typ.mapV (B.graph.tgt f₁)) :=
  MulEquiv.cast (M := 𝔸.vertexGroup)
      ((B.typ.map_src (B.graph.rev f₂)).trans (congrArg B.typ.mapV htgt.symm))
      (B.labelα (B.graph.rev f₂)) *
    (MulEquiv.cast (M := 𝔸.vertexGroup) (j := B.typ.mapV (B.graph.tgt f₁))
      (B.typ.map_src (B.graph.rev f₁)) (B.labelα (B.graph.rev f₁)))⁻¹

theorem foldParallelGen_def (htgt : B.graph.tgt f₁ = B.graph.tgt f₂) :
    B.foldParallelGen htgt = MulEquiv.cast (M := 𝔸.vertexGroup)
      ((B.typ.map_src (B.graph.rev f₂)).trans (congrArg B.typ.mapV htgt.symm))
        (B.labelα (B.graph.rev f₂)) *
      (MulEquiv.cast (M := 𝔸.vertexGroup) (j := B.typ.mapV (B.graph.tgt f₁))
        (B.typ.map_src (B.graph.rev f₁)) (B.labelα (B.graph.rev f₁)))⁻¹ :=
  (rfl)

open scoped Classical in
/-- The fold of two parallel darts `f₁` and `f₂` of an `𝔸`-graph `B`, with common terminal vertex
`y`: the `𝔸`-graph on the graph `Γ_B.deleteEdge f₂` without the geometric edge of `f₂`, with the
type map, the base vertex and the labels of `B`, with the vertex group `⟨B_y, b₂⁻¹ b₁⟩` at `y`
(`AGraph.foldParallelGen`) and with the vertex groups of `B` at the other vertices. It is the fold
identifying `f₂` with `f₁` when the two darts have the same initial vertex, the same type and the
same label at their start. As for the moves `AGraph.conj`, the definition is exposed and unfolds at
instance transparency, so that vertices and darts of `Γ_B.deleteEdge f₂` are accepted as vertices
and darts of the fold. -/
@[expose, instance_reducible]
noncomputable def foldParallel (htgt : B.graph.tgt f₁ = B.graph.tgt f₂) :
    AGraph.{u, v, w, x, u', v'} 𝔸 v₀ where
  graph := B.graph.deleteEdge f₂
  typ := B.typ.comp (B.graph.restrictInclusion _ _)
  base := B.base
  typ_base := B.typ_base
  grp := Function.update B.grp (B.graph.tgt f₁)
    (B.grp (B.graph.tgt f₁) ⊔ Subgroup.zpowers (B.foldParallelGen htgt))
  labelα f := B.labelα f.val

section foldParallel

variable (htgt : B.graph.tgt f₁ = B.graph.tgt f₂)

@[simp] theorem foldParallel_graph : (B.foldParallel htgt).graph = B.graph.deleteEdge f₂ :=
  rfl

@[simp] theorem foldParallel_typ_mapV (z : B.graph.V) :
    (B.foldParallel htgt).typ.mapV z = B.typ.mapV z :=
  rfl

@[simp] theorem foldParallel_typ_mapE (f : (B.graph.deleteEdge f₂).E) :
    (B.foldParallel htgt).typ.mapE f = B.typ.mapE f.val :=
  rfl

@[simp] theorem foldParallel_base : (B.foldParallel htgt).base = B.base :=
  rfl

/-- The vertex group of the fold at the common terminal vertex `y` of `f₁` and `f₂` is
`⟨B_y, b₂⁻¹ b₁⟩`. -/
@[simp] theorem foldParallel_grp_tgt : (B.foldParallel htgt).grp (B.graph.tgt f₁) =
    B.grp (B.graph.tgt f₁) ⊔ Subgroup.zpowers (B.foldParallelGen htgt) := by
  classical
  exact Function.update_self ..

/-- The vertex groups of the fold away from the common terminal vertex of `f₁` and `f₂` are those
of `B`. -/
theorem foldParallel_grp_of_ne {z : B.graph.V} (hz : z ≠ B.graph.tgt f₁) :
    (B.foldParallel htgt).grp z = B.grp z := by
  classical
  exact Function.update_of_ne hz ..

/-- Every vertex group of `B` lies in the corresponding vertex group of the fold. -/
theorem grp_le_foldParallel_grp (z : B.graph.V) : B.grp z ≤ (B.foldParallel htgt).grp z := by
  by_cases hz : z = B.graph.tgt f₁
  · subst hz
    rw [foldParallel_grp_tgt]
    exact le_sup_left
  · rw [foldParallel_grp_of_ne B htgt hz]

@[simp] theorem foldParallel_labelα (f : (B.graph.deleteEdge f₂).E) :
    (B.foldParallel htgt).labelα f = B.labelα f.val :=
  rfl

/-- The label at the end of a dart of the fold is its label at the end in `B`. -/
@[simp] theorem labelω_foldParallel (f : (B.graph.deleteEdge f₂).E) :
    (B.foldParallel htgt).labelω f = B.labelω f.val := by
  rw [labelω_def, labelω_def]
  rfl

variable {B htgt}

/-- The new generator `b₂⁻¹ b₁` of the vertex group at `y` is read along the closed path `f₂⁻¹ f₁`
at `y`, when `f₁` and `f₂` have the same initial vertex, the same type and the same label at their
start. -/
theorem foldParallelGen_mem_loopSubgroup (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (he : B.typ.mapE f₂ = B.typ.mapE f₁)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁) :
    B.foldParallelGen htgt ∈ B.loopSubgroup (B.graph.tgt f₁) := by
  rw [mem_loopSubgroup]
  -- The letters `x, e, y, x', e⁻¹, y'` with `y x' = 1` reduce to the letter `x y'`.
  have key {a b : Γ.V} (e : a ⟶ b) (e' : b ⟶ a) (he : e' = Quiver.reverse e)
      (x : 𝔸.vertexGroup a) (y x' : 𝔸.vertexGroup b) (y' : 𝔸.vertexGroup a) (h : y * x' = 1) :
      Path.Homotopic ((((Path.ofVertex x).cons (Letter.dart e)).cons (Letter.vertex y)).comp
        (((Path.ofVertex x').cons (Letter.dart e')).cons (Letter.vertex y')))
        (Path.ofVertex (x * y')) := by
    subst he
    simp only [Path.ofVertex_eq_nil_cons, Quiver.Path.comp_cons, Quiver.Path.comp_nil]
    refine ((((Path.Homotopic.mul _ y x').cons _).cons _).trans ?_).trans (.mul _ x y')
    rw [h]
    exact (((Path.Homotopic.one _).cons _).cons _).trans ((Path.Homotopic.dart_reverse _ e).cons _)
  let d₂ : B.graph.tgt f₁ ⟶ B.graph.src f₁ :=
    ⟨B.graph.rev f₂, htgt.symm, (B.graph.tgt_rev f₂).trans hsrc.symm⟩
  let d₁ : B.graph.src f₁ ⟶ B.graph.tgt f₁ := ⟨f₁, rfl, rfl⟩
  refine ⟨(Path.ofDart d₂).comp (Path.ofDart d₁), ?_⟩
  rw [Hom.mapPath_comp, toHom_mapPath_ofDart, toHom_mapPath_ofDart]
  refine (key _ _ (Subtype.ext ?_) _ _ _ _ ?_).trans ?_
  · -- The type of `f₁` is the reverse of the type of `f₂⁻¹`; the transported image arrows have
    -- these types as their darts, by unfolding `SerreGraph.Hom.toPrefunctor`.
    rw [SerreGraph.reverse_val]
    exact (((congrArg Γ.rev (B.typ.map_rev f₂)).trans (Γ.rev_rev _)).trans he).symm
  · -- `(f₂⁻¹)_ω (f₁)_α = (f₂)_α⁻¹ (f₁)_α = 1`.
    refine mul_eq_one_iff_eq_inv.2 ?_
    rw [← map_inv, ← hα, ← map_inv, ← labelω_rev]
    simp only [MulEquiv.cast_apply, cast_cast]
    -- Both sides transport `(f₂⁻¹)_ω` along proofs of equalities of the same types.
    rfl
  · -- `(f₂⁻¹)_α (f₁)_ω` is the new generator, since `(f₁)_ω = ((f₁⁻¹)_α)⁻¹`.
    convert Path.Homotopic.refl _ using 2
    rw [foldParallelGen_def, labelω_def]
    congr 2
    simp only [map_inv, MulEquiv.cast_apply, cast_cast]
    -- Both sides transport `(f₁⁻¹)_α` along proofs of equalities of the same types.
    rfl

/-- The label condition of `AGraph.subgroup_le_of_serreGraphHom_of_mem_grp_base` for the folding
map: a dart `f` of `B` and its image `d` in the fold, which is `f` itself, `f₁` for `f = f₂`, or the
reverse of `f₁` for `f` the reverse of `f₂`. The label of `f` is that of `d` up to an element of the
vertex group of the fold at the start of `d`: `1`, or the new generator for the reverse of `f₂`. -/
private theorem exists_labelα_eq_foldParallel (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (he : B.typ.mapE f₂ = B.typ.mapE f₁)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    {f : B.graph.E} {d : (B.graph.deleteEdge f₂).E}
    (hd : f = d.val ∨ f = f₂ ∧ d.val = f₁ ∨ f = B.graph.rev f₂ ∧ d.val = B.graph.rev f₁)
    (hE : (B.foldParallel htgt).typ.mapE d = B.typ.mapE f) :
    ∃ b ∈ (B.foldParallel htgt).grpSrc d, B.labelα f =
      MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) hE
        (b * (B.foldParallel htgt).labelα d) := by
  obtain ⟨d, hdm⟩ := d
  rcases hd with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_mul, foldParallel_labelα]
    -- The type of the dart in the fold is its type in `B` by definition.
    rfl
  · refine ⟨1, one_mem _, ?_⟩
    rw [one_mul]
    -- `f₂`, now `f`, has the label of `f₁`, now `d`, read through their equal types.
    refine eq_of_heq (HEq.trans (b := B.labelα d) ?_ ?_)
    · rw [← hα, MulEquiv.cast_apply]
      exact (cast_heq _ _).symm
    · rw [MulEquiv.cast_apply]
      exact (cast_heq _ _).symm
  · -- The label of `f₂⁻¹` is that of `f₁⁻¹` up to `(f₂⁻¹)_α ((f₁⁻¹)_α)⁻¹`, the new generator.
    refine ⟨MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) hE.symm
      (B.labelα (B.graph.rev f₂)) * ((B.foldParallel htgt).labelα ⟨_, hdm⟩)⁻¹,
        (mem_grpSrc _).2 ?_, ?_⟩
    · have hm : B.foldParallelGen htgt ∈ (B.foldParallel htgt).grp (B.graph.tgt f₁) := by
        rw [foldParallel_grp_tgt]
        exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      convert hm using 1
      rw [map_mul, map_inv, foldParallelGen_def]
      simp only [foldParallel_labelα, MulEquiv.cast_apply, cast_cast]
      -- Both factors transport the same labels along proofs of equalities of the same types.
      rfl
    · rw [inv_mul_cancel_right]
      simp only [MulEquiv.cast_apply, cast_cast, cast_eq]

/-- The fold of two parallel darts with the same type and the same label at their start preserves
the represented subgroup (Kapovich, Weidmann and Myasnikov, Proposition 4.15). -/
theorem subgroup_foldParallel (hne : f₁ ≠ f₂) (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (he : B.typ.mapE f₂ = B.typ.mapE f₁)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁) :
    (B.foldParallel htgt).subgroup = B.subgroup := by
  have h := B.typ.toGeomEdge_ne_toGeomEdge_of_ne_of_mapE_eq hne he.symm
  -- `B` with the vertex groups of the fold represents `L(B, u₀)`.
  have hL : (⟨B.graph, B.typ, B.base, B.typ_base, (B.foldParallel htgt).grp, B.labelα⟩ :
      AGraph.{u, v, w, x, u', v'} 𝔸 v₀).subgroup = B.subgroup := by
    refine subgroup_mk_eq_of_le (grp_le_foldParallel_grp B htgt) fun z => ?_
    by_cases hz : z = B.graph.tgt f₁
    · subst hz
      rw [foldParallel_grp_tgt]
      exact sup_le (B.grp_le_loopSubgroup _)
        (Subgroup.zpowers_le.2 (foldParallelGen_mem_loopSubgroup hsrc he hα))
    · rw [foldParallel_grp_of_ne B htgt hz]
      exact B.grp_le_loopSubgroup z
  refine le_antisymm ?_ ?_
  · -- The inclusion of the deletion into `B` with the vertex groups of the fold.
    rw [← hL]
    refine subgroup_le_of_serreGraphHom_of_mem_grp_base (B := B.foldParallel htgt)
      (B.graph.restrictInclusion _ _) (fun _ => rfl) (fun _ => rfl) rfl 1 (fun z => ?_)
      (fun f => ⟨1, one_mem _, ?_⟩) ?_
    · rintro _ ⟨c, hc, rfl⟩
      rw [Pi.one_apply, map_one, MulEquiv.coe_toMonoidHom, MulAut.one_apply]
      exact hc
    · rw [Pi.one_apply, map_one, inv_one, one_mul, one_mul]
      -- The labels and types of the darts of the fold are those of `B` by definition.
      rfl
    · exact one_mem _
  · -- The folding map from `B` onto the fold.
    refine subgroup_le_of_serreGraphHom_of_mem_grp_base (B' := B.foldParallel htgt)
      (SerreGraph.deleteEdgeHom h hsrc htgt)
      (fun z => congrArg B.typ.mapV (SerreGraph.deleteEdgeHom_mapV h hsrc htgt z)) (fun f => ?_)
      (SerreGraph.deleteEdgeHom_mapV h hsrc htgt B.base) 1 (fun z => ?_) (fun f => ?_) ?_
    · rw [SerreGraph.deleteEdgeHom_mapE]
      exact B.typ.mapE_foldE_val h he.symm f
    · rintro _ ⟨c, hc, rfl⟩
      rw [Pi.one_apply, map_one, MulEquiv.coe_toMonoidHom, MulAut.one_apply]
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.cast_apply]
      exact (B.foldParallel htgt).cast_mem_grp (SerreGraph.deleteEdgeHom_mapV h hsrc htgt z).symm
        (h₁ := rfl) (grp_le_foldParallel_grp B htgt z hc)
    · simp only [Pi.one_apply, map_one, inv_one, one_mul]
      exact exists_labelα_eq_foldParallel hsrc he hα
        ((SerreGraph.deleteEdgeHom_mapE_eq_iff h hsrc htgt).1 rfl) _
    · exact one_mem _

/-- The fold of two distinct parallel darts of a finite `𝔸`-graph is finite. -/
theorem IsFinite.foldParallel (hB : B.IsFinite) (hne : f₁ ≠ f₂)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) : (B.foldParallel htgt).IsFinite where
  finite_E := by
    have := hB.finite_E
    exact Subtype.finite
  connected := hB.connected.deleteEdge_of_ne_of_src_eq_of_tgt_eq hne hsrc htgt
  fg z := by
    by_cases hz : z = B.graph.tgt f₁
    · subst hz
      rw [foldParallel_grp_tgt]
      exact (hB.fg _).sup (Group.fg_iff_subgroup_fg _ |>.1 inferInstance)
    · rw [foldParallel_grp_of_ne B htgt hz]
      exact hB.fg z

/-- The ranks of the vertex groups of the fold of a finite `𝔸`-graph sum to at most one more than
those of `B`: only the vertex group at the common terminal vertex changes, by one generator. -/
private theorem finsum_rankGrp_foldParallel_le (hB : B.IsFinite) (hne : f₁ ≠ f₂)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) :
    ∑ᶠ z, (B.foldParallel htgt).rankGrp z ≤ (∑ᶠ z, B.rankGrp z) + 1 := by
  classical
  have : Fintype B.graph.V := have := hB.finite_V; Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc ∑ z, (B.foldParallel htgt).rankGrp z
      ≤ ∑ z : B.graph.V, (B.rankGrp z + if z = B.graph.tgt f₁ then 1 else 0) :=
        Finset.sum_le_sum fun z _ => ?_
    _ = (∑ z, B.rankGrp z) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
  by_cases hz : z = B.graph.tgt f₁
  · subst hz
    simp only [↓reduceIte]
    have h₁ := (Group.fg_iff_subgroup_fg _).2 (hB.fg (B.graph.tgt f₁))
    have h₂ := (Group.fg_iff_subgroup_fg _).2
      ((hB.foldParallel (htgt := htgt) hne hsrc).fg (B.graph.tgt f₁))
    rw [rankGrp_eq, rankGrp_eq]
    -- The vertex group of the fold is `B_y ⊔ ⟨b₂⁻¹ b₁⟩`, read in the vertex group of its type.
    have key (K : Subgroup (𝔸.vertexGroup (B.typ.mapV (B.graph.tgt f₁))))
        (hK : K = B.grp (B.graph.tgt f₁) ⊔ Subgroup.zpowers (B.foldParallelGen htgt))
        [Group.FG K] : Group.rank K ≤ Group.rank (B.grp (B.graph.tgt f₁)) + 1 := by
      subst hK
      exact (Subgroup.rank_sup_le _ _).trans
        (Nat.add_le_add_left (Group.rank_le_one_of_isCyclic _) _)
    exact @key _ (foldParallel_grp_tgt B htgt) h₂
  · simp only [hz, ↓reduceIte, add_zero]
    exact (rankGrp_congr (B := B.foldParallel htgt) (B' := B)
      (MulEquiv.subgroupCongr (foldParallel_grp_of_ne B htgt hz))).le

/-- The fold of two distinct parallel darts of a finite `𝔸`-graph does not increase the complexity:
the rank of the underlying graph drops by one, and the rank of the vertex group at the common
terminal vertex grows by at most one (Kapovich, Weidmann and Myasnikov, proof of Theorem 6.2). -/
theorem complexity_foldParallel_le (hB : B.IsFinite) (hne : f₁ ≠ f₂)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) :
    (B.foldParallel htgt).complexity ≤ B.complexity := by
  have hB' := hB.foldParallel (htgt := htgt) hne hsrc
  have := hB.finite_E
  have := hB.finite_V
  have hrank := finsum_rankGrp_foldParallel_le hB hne hsrc (htgt := htgt)
  -- The deletion has one geometric edge fewer, and being connected, at most one vertex more than
  -- geometric edges.
  have hE : Nat.card (B.foldParallel htgt).graph.GeomEdge + 1 = Nat.card B.graph.GeomEdge :=
    B.graph.card_deleteEdge_geomEdge_add_one f₂
  have : Finite (B.foldParallel htgt).graph.GeomEdge :=
    inferInstanceAs (Finite (B.graph.deleteEdge f₂).GeomEdge)
  have hV' : Nat.card (B.foldParallel htgt).graph.V = Nat.card B.graph.V := rfl
  have hV : Nat.card B.graph.V ≤ Nat.card (B.foldParallel htgt).graph.GeomEdge + 1 := by
    have := hB'.connected.fg_pathGroup B.base
    have := hB'.connected.rank_pathGroup_add_card B.base
    omega
  rw [complexity_def, complexity_def]
  omega

end foldParallel

end AGraph

end GraphOfGroups

end TauCeti
