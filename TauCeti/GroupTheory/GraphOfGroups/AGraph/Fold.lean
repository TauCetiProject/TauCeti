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
# Folds of `𝔸`-graphs

Let `B` be an `𝔸`-graph and let `f₁ ≠ f₂` be two darts of `B` with the same initial vertex `x`, the
same type `e` and the same label at their start, so that their labels are `(a, e, b₁)` and
`(a, e, b₂)`. The fold identifying `f₂` with `f₁` takes one of two shapes, according as the terminal
vertices `y₁` of `f₁` and `y₂` of `f₂` agree or not.

When `y₁ = y₂ = y`, the fold of the two parallel darts deletes the geometric edge of `f₂` and
replaces the vertex group `B_y` by `⟨B_y, b₂⁻¹ b₁⟩`. The new generator `b₂⁻¹ b₁` is the element read
along the closed path `f₂⁻¹ f₁` at `y`. The underlying graph is the fold `Γ_B.deleteEdge f₂` of the
Serre graph of `B` (`TauCeti.SerreGraph.deleteEdgeHom`); the type map, the base vertex, the labels
and the other vertex groups are those of `B`.

The fold of two parallel darts preserves the represented subgroup. The folding map sends `f₂` to
`f₁`, and the label of the reverse of `f₂` is that of the reverse of `f₁` up to the new generator,
so that `L(B, u₀) ≤ L(B', u₀)` (`AGraph.subgroup_le_of_serreGraphHom`). Conversely the inclusion of
the deletion into `B` with the enlarged vertex group gives `L(B', u₀)` inside the subgroup
represented by that enlargement, which is `L(B, u₀)` since the new generator is read along a closed
path of `B` (`AGraph.subgroup_mk_eq_of_le`). It preserves finiteness and does not increase the
complexity: deleting an edge parallel to another one lowers the rank `#E - #V + 1` of the
underlying graph by one, which compensates the possible increase by one of the rank of the vertex
group at `y`.

When `y₁ ≠ y₂` and moreover `b₁ = b₂`, the fold deletes the geometric edge of `f₂` and the vertex
`y₂`, attaches every dart at `y₂` to `y₁` (`TauCeti.SerreGraph.fold`) and replaces `B_{y₁}` by
`⟨B_{y₁}, B_{y₂}⟩`. The folding map gives `L(B, u₀) ≤ L(B', u₀')` as before. Conversely every path
of the fold lifts to a path of `B` reading the same `𝔸`-path up to homotopy: a dart at `y₁` coming
from `y₂` is preceded or followed by the path `f₁⁻¹ f₂` or its reverse, which reads `b₁⁻¹ b₂ = 1`,
and an element `b ∈ B_{y₂}` at `y₁` is read along the closed path `f₁⁻¹ f₂ b f₂⁻¹ f₁`. This fold
does not change the rank of the underlying graph, which loses one vertex and one geometric edge,
and the rank of `⟨B_{y₁}, B_{y₂}⟩` is at most the sum of the ranks of `B_{y₁}` and `B_{y₂}`, so it
does not increase the complexity either.

Two darts with labels that are only equivalent in the sense of `AGraph.IsFolded`, that is with
`(f₂)_α = a' (f₁)_α α_e(c)` for some `a' ∈ B_x` and `c ∈ A_e`, are given equal labels at their start
by a simple adjustment at `f₂` by `a'⁻¹` followed by a Bass–Serre move at `f₂` by `c`, which do not
change the represented subgroup, finiteness or the complexity (`AGraph.adjust`,
`AGraph.bassSerre`). When `y₁ ≠ y₂`, a conjugation (`AGraph.conj`) at whichever of `y₁` and `y₂`
is not the base vertex then makes the labels at the end equal as well, without changing the
represented subgroup.

## Main definitions

* `TauCeti.GraphOfGroups.AGraph.foldParallelGen`: the element `b₂⁻¹ b₁` of `A_[y]` at the common
  terminal vertex of two darts.
* `TauCeti.GraphOfGroups.AGraph.foldParallel`: the fold of two parallel darts with the same label at
  their start.
* `TauCeti.GraphOfGroups.AGraph.fold`: the fold of two darts with distinct terminal vertices.

## Main results

* `TauCeti.GraphOfGroups.AGraph.foldParallelGen_mem_loopSubgroup`: the new generator is read along
  the closed path `f₂⁻¹ f₁`.
* `TauCeti.GraphOfGroups.AGraph.subgroup_foldParallel`,
  `TauCeti.GraphOfGroups.AGraph.subgroup_fold`: the folds preserve the represented subgroup.
* `TauCeti.GraphOfGroups.AGraph.IsFinite.foldParallel`,
  `TauCeti.GraphOfGroups.AGraph.IsFinite.fold`: the folds of a finite `𝔸`-graph are finite.
* `TauCeti.GraphOfGroups.AGraph.complexity_foldParallel_le`,
  `TauCeti.GraphOfGroups.AGraph.complexity_fold_le`: the folds of a finite `𝔸`-graph have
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

/-- A property holds of every vertex group of the fold exactly when it holds of `⟨B_y, b₂⁻¹ b₁⟩` at
the common terminal vertex `y` of `f₁` and `f₂` and of `B_z` at every other vertex `z`. -/
theorem forall_foldParallel_grp_iff
    {P : ∀ z : B.graph.V, Subgroup (𝔸.vertexGroup (B.typ.mapV z)) → Prop} :
    (∀ z, P z ((B.foldParallel htgt).grp z)) ↔
      P (B.graph.tgt f₁) (B.grp (B.graph.tgt f₁) ⊔ Subgroup.zpowers (B.foldParallelGen htgt)) ∧
        ∀ z, z ≠ B.graph.tgt f₁ → P z (B.grp z) := by
  classical
  exact Function.forall_update_iff B.grp P

/-- Every vertex group of `B` lies in the corresponding vertex group of the fold. -/
theorem grp_le_foldParallel_grp : ∀ z, B.grp z ≤ (B.foldParallel htgt).grp z :=
  (forall_foldParallel_grp_iff B htgt (P := fun z H => B.grp z ≤ H)).2
    ⟨le_sup_left, fun _ _ => le_rfl⟩

@[simp] theorem foldParallel_labelα (f : (B.graph.deleteEdge f₂).E) :
    (B.foldParallel htgt).labelα f = B.labelα f.val :=
  rfl

/-- The label at the end of a dart of the fold is its label at the end in `B`. -/
@[simp] theorem labelω_foldParallel (f : (B.graph.deleteEdge f₂).E) :
    (B.foldParallel htgt).labelω f = B.labelω f.val := by
  rw [labelω_def, labelω_def]
  -- The type map of the fold is `B.typ` composed with the inclusion of the deletion, so the two
  -- casts of the label of the reverse of `f` transport it along proofs of the same equality.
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
  let d₂ : B.graph.tgt f₁ ⟶ B.graph.src f₁ :=
    ⟨B.graph.rev f₂, htgt.symm, (B.graph.tgt_rev f₂).trans hsrc.symm⟩
  let d₁ : B.graph.src f₁ ⟶ B.graph.tgt f₁ := ⟨f₁, rfl, rfl⟩
  refine ⟨(Path.ofDart d₂).comp (Path.ofDart d₁), ?_⟩
  rw [Hom.mapPath_comp, toHom_mapPath_ofDart, toHom_mapPath_ofDart]
  -- The letters `x, e, y, x', e⁻¹, y'` with `y x' = 1` reduce to the letter `x y'`.
  refine (Path.Homotopic.dart_comp_reverse_of_mul_eq_one _ (Subtype.ext ?_) _ _ ?_).trans ?_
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

/-- The label condition of `AGraph.subgroup_le_of_serreGraphHom` for the folding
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
    refine subgroup_mk_eq_of_le (grp_le_foldParallel_grp B htgt)
      ((forall_foldParallel_grp_iff B htgt (P := fun z H => H ≤ B.loopSubgroup z)).2
        ⟨sup_le (B.grp_le_loopSubgroup _)
          (Subgroup.zpowers_le.2 (foldParallelGen_mem_loopSubgroup hsrc he hα)),
          fun z _ => B.grp_le_loopSubgroup z⟩)
  refine le_antisymm ?_ ?_
  · -- The inclusion of the deletion into `B` with the vertex groups of the fold.
    rw [← hL]
    refine subgroup_le_of_serreGraphHom (B := B.foldParallel htgt)
      (B.graph.restrictInclusion _ _) (fun _ => rfl) (fun _ => rfl) rfl (fun _ _ hc => hc)
      (fun f => ⟨1, one_mem _, ?_⟩)
    rw [one_mul]
    -- The labels and types of the darts of the fold are those of `B` by definition.
    rfl
  · -- The folding map from `B` onto the fold.
    refine subgroup_le_of_serreGraphHom (B' := B.foldParallel htgt)
      (SerreGraph.deleteEdgeHom h hsrc htgt)
      (fun z => congrArg B.typ.mapV (SerreGraph.deleteEdgeHom_mapV h hsrc htgt z)) (fun f => ?_)
      (SerreGraph.deleteEdgeHom_mapV h hsrc htgt B.base) (fun z c hc => ?_) (fun f => ?_)
    · rw [SerreGraph.deleteEdgeHom_mapE]
      exact B.typ.mapE_foldE_val h he.symm f
    · rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.cast_apply]
      exact (B.foldParallel htgt).cast_mem_grp (SerreGraph.deleteEdgeHom_mapV h hsrc htgt z).symm
        (h₁ := rfl) (grp_le_foldParallel_grp B htgt z hc)
    · exact exists_labelα_eq_foldParallel hsrc he hα
        ((SerreGraph.deleteEdgeHom_mapE_eq_iff h hsrc htgt).1 rfl) _

/-- The fold of two distinct parallel darts of a finite `𝔸`-graph is finite. -/
theorem IsFinite.foldParallel (hB : B.IsFinite) (hne : f₁ ≠ f₂)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) : (B.foldParallel htgt).IsFinite where
  finite_E := by
    have := hB.finite_E
    exact Subtype.finite
  connected := hB.connected.deleteEdge_of_ne_of_src_eq_of_tgt_eq hne hsrc htgt
  fg := (forall_foldParallel_grp_iff B htgt (P := fun _ H => H.FG)).2
    ⟨(hB.fg _).sup (Group.fg_iff_subgroup_fg _ |>.1 inferInstance), fun z _ => hB.fg z⟩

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

/-! ### Folding two darts with distinct terminal vertices -/

section fold

variable (htgt : B.graph.tgt f₁ ≠ B.graph.tgt f₂) (he : B.typ.mapE f₂ = B.typ.mapE f₁)

open scoped Classical in
/-- The fold of two darts `f₁` and `f₂` of an `𝔸`-graph `B` with the same type and distinct
terminal vertices `y₁` and `y₂`. It is the `𝔸`-graph on the fold `Γ_B.fold f₁ f₂` of the underlying
graph, which deletes the geometric edge of `f₂` and the vertex `y₂` and attaches every dart at `y₂`
to `y₁`. The type map is induced by that of `B`, the base vertex is the image of that of `B`, and
the labels are those of `B`. The vertex group at `y₁` is `⟨B_{y₁}, B_{y₂}⟩`, with `B_{y₂}` read in
`A_[y₂] = A_[y₁]`; the other vertex groups are those of `B`. It is the fold identifying `f₂` with
`f₁` when the two darts have the same initial vertex and the same labels at both ends. As for
`AGraph.foldParallel`, the definition is exposed and unfolds at instance transparency, so that
vertices and darts of `Γ_B.fold f₁ f₂` are accepted as vertices and darts of the fold. -/
@[expose, instance_reducible]
noncomputable def fold : AGraph.{u, v, w, x, u', v'} 𝔸 v₀ where
  graph := B.graph.fold f₁ f₂ htgt
  typ := SerreGraph.foldLift htgt B.typ he.symm
  base := B.graph.foldV f₁ f₂ htgt B.base
  typ_base := (SerreGraph.foldLift_mapV_foldV htgt B.typ he.symm B.base).trans B.typ_base
  grp := Function.update (fun z => B.grp z.val) ⟨B.graph.tgt f₁, htgt⟩
    (B.grp (B.graph.tgt f₁) ⊔ (B.grp (B.graph.tgt f₂)).map
      (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.mapV_tgt_eq_of_mapE_eq he)).toMonoidHom)
  labelα f := B.labelα f.val

@[simp] theorem fold_graph : (B.fold htgt he).graph = B.graph.fold f₁ f₂ htgt :=
  rfl

@[simp] theorem fold_typ_mapV (z : (B.graph.fold f₁ f₂ htgt).V) :
    (B.fold htgt he).typ.mapV z = B.typ.mapV z.val :=
  rfl

@[simp] theorem fold_typ_mapE (f : (B.graph.fold f₁ f₂ htgt).E) :
    (B.fold htgt he).typ.mapE f = B.typ.mapE f.val :=
  rfl

@[simp] theorem fold_base : (B.fold htgt he).base = B.graph.foldV f₁ f₂ htgt B.base :=
  rfl

/-- The vertex group of the fold at the common image `y₁` of the terminal vertices `y₁` and `y₂` of
`f₁` and `f₂` is `⟨B_{y₁}, B_{y₂}⟩`, with `B_{y₂}` read in the vertex group `A_[y₁] = A_[y₂]`. -/
@[simp] theorem fold_grp_tgt : (B.fold htgt he).grp ⟨B.graph.tgt f₁, htgt⟩ =
    B.grp (B.graph.tgt f₁) ⊔ (B.grp (B.graph.tgt f₂)).map
      (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.mapV_tgt_eq_of_mapE_eq he)).toMonoidHom := by
  classical
  exact Function.update_self (f := fun z : (B.graph.fold f₁ f₂ htgt).V => B.grp z.val) ..

/-- The vertex groups of the fold away from the common image of the terminal vertices of `f₁` and
`f₂` are those of `B`. -/
theorem fold_grp_of_ne {z : (B.graph.fold f₁ f₂ htgt).V} (hz : z ≠ ⟨B.graph.tgt f₁, htgt⟩) :
    (B.fold htgt he).grp z = B.grp z.val := by
  classical
  exact Function.update_of_ne (f := fun z : (B.graph.fold f₁ f₂ htgt).V => B.grp z.val) hz ..

/-- A property holds of every vertex group of the fold exactly when it holds of `⟨B_{y₁}, B_{y₂}⟩`
at the common image `y₁` of the terminal vertices of `f₁` and `f₂` and of `B_z` at every other
vertex `z`. -/
theorem forall_fold_grp_iff
    {P : ∀ z : (B.graph.fold f₁ f₂ htgt).V, Subgroup (𝔸.vertexGroup (B.typ.mapV z.val)) → Prop} :
    (∀ z, P z ((B.fold htgt he).grp z)) ↔
      P ⟨B.graph.tgt f₁, htgt⟩ (B.grp (B.graph.tgt f₁) ⊔ (B.grp (B.graph.tgt f₂)).map
        (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.mapV_tgt_eq_of_mapE_eq he)).toMonoidHom) ∧
        ∀ z, z ≠ ⟨B.graph.tgt f₁, htgt⟩ → P z (B.grp z.val) := by
  classical
  exact Function.forall_update_iff (fun z : (B.graph.fold f₁ f₂ htgt).V => B.grp z.val) P

/-- Every vertex group of `B` at a vertex of the fold lies in the corresponding vertex group of the
fold. -/
theorem grp_le_fold_grp : ∀ z : (B.graph.fold f₁ f₂ htgt).V, B.grp z.val ≤ (B.fold htgt he).grp z :=
  (forall_fold_grp_iff B htgt he (P := fun z H => B.grp z.val ≤ H)).2
    ⟨le_sup_left, fun _ _ => le_rfl⟩

@[simp] theorem fold_labelα (f : (B.graph.fold f₁ f₂ htgt).E) :
    (B.fold htgt he).labelα f = B.labelα f.val :=
  rfl

/-- The label at the end of a dart of the fold is its label at the end in `B`. -/
@[simp] theorem labelω_fold (f : (B.graph.fold f₁ f₂ htgt).E) :
    (B.fold htgt he).labelω f = B.labelω f.val := by
  rw [labelω_def, labelω_def]
  -- The type map of the fold reads a dart through `B.typ`, so the two casts of the label of the
  -- reverse of `f` transport it along proofs of the same equality.
  rfl

variable {B htgt he}

/-- The path `f₁⁻¹ f₂` of the graph of groups of `B`, from the terminal vertex of `f₁` to that of
`f₂` through their common initial vertex. -/
private def connector (hsrc : B.graph.src f₁ = B.graph.src f₂) :
    B.toGraphOfGroups.Path ⟨B.graph.tgt f₁⟩ ⟨B.graph.tgt f₂⟩ :=
  (Path.ofDart ⟨B.graph.rev f₁, B.graph.src_rev f₁, B.graph.tgt_rev f₁⟩).comp
    (Path.ofDart ⟨f₂, hsrc.symm, rfl⟩)

/-- The letters `x, D, y, x', D⁻¹, x⁻¹` with `y x' = 1`, where the last two are read at a vertex
equal to the initial vertex of `D`, cancel before any path, up to transporting that path. -/
private theorem homotopic_cons_dart_reverse_comp {a b a₂ : Γ.V} {z : 𝔸.LetterVertex}
    (D : a ⟶ b) (D₂ : b ⟶ a₂) (hD : D₂.val = Γ.rev D.val) (x : 𝔸.vertexGroup a)
    {y x' : 𝔸.vertexGroup b} (hyx : y * x' = 1) {ω : 𝔸.vertexGroup a₂} (hω : HEq x⁻¹ ω)
    (P : 𝔸.Path ⟨a₂⟩ z) (h : (⟨a₂⟩ : 𝔸.LetterVertex) = ⟨a⟩) :
    Path.Homotopic ((((Path.ofVertex x).cons (Letter.dart D)).cons (Letter.vertex y)).comp
      ((((Path.ofVertex x').cons (Letter.dart D₂)).cons (Letter.vertex ω)).comp P))
        (Quiver.Path.cast h rfl P) := by
  obtain rfl : a₂ = a := congrArg LetterVertex.as h
  obtain rfl : D₂ = Quiver.reverse D := Subtype.ext (hD.trans (Γ.reverse_val D).symm)
  cases hω
  rw [Quiver.Path.cast_rfl_rfl, ← Quiver.Path.comp_assoc]
  refine ((Path.Homotopic.dart_comp_reverse_of_mul_eq_one D rfl x x⁻¹ hyx).comp_right P).trans ?_
  rw [mul_inv_cancel]
  refine (Path.Homotopic.ofVertex_one.comp_right P).trans ?_
  rw [Quiver.Path.nil_comp]
  exact .refl _

/-- The path `f₁⁻¹ f₂` reads like a transport from `[y₂]` to `[y₁]` when `f₁` and `f₂` have the
same labels: followed by any path, it is homotopic to that path with its initial vertex
transported. -/
private theorem homotopic_mapPath_connector_comp (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁)
    {z : 𝔸.LetterVertex} (P : 𝔸.Path ⟨B.typ.mapV (B.graph.tgt f₂)⟩ z)
    (h : (⟨B.typ.mapV (B.graph.tgt f₂)⟩ : 𝔸.LetterVertex) = ⟨B.typ.mapV (B.graph.tgt f₁)⟩) :
    Path.Homotopic ((B.toHom.mapPath (connector hsrc)).comp P) (Quiver.Path.cast h rfl P) := by
  unfold connector
  rw [Hom.mapPath_comp, toHom_mapPath_ofDart, toHom_mapPath_ofDart, Quiver.Path.comp_assoc]
  refine homotopic_cons_dart_reverse_comp _ _ ?_ _ ?_ ?_ P h
  · -- The type of `f₂` is that of `f₁`, the reverse of the type of `f₁⁻¹`.
    exact he.trans ((congrArg Γ.rev (B.typ.map_rev f₁)).trans (Γ.rev_rev _)).symm
  · -- `(f₁⁻¹)_ω (f₂)_α = (f₁)_α⁻¹ (f₁)_α = 1`.
    rw [mul_eq_one_iff_eq_inv, ← map_inv]
    have h₁ := B.labelω_rev f₁
    rw [← hα, ← map_inv] at h₁
    simp only [MulEquiv.cast_apply] at h₁ ⊢
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((heq_of_eq h₁).trans
      ((cast_heq _ _).trans (cast_heq _ _).symm))))
  · -- `((f₁⁻¹)_α)⁻¹ = (f₁)_ω`, which is `(f₂)_ω`.
    rw [← map_inv]
    have h₁ := B.labelω_def f₁
    rw [← map_inv] at h₁
    simp only [MulEquiv.cast_apply] at hω h₁ ⊢
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans ((heq_of_eq h₁).symm.trans
      ((heq_of_eq hω).symm.trans ((cast_heq _ _).trans (cast_heq _ _).symm))))

/-- A path `X` reading like a transport along `a = a'` on the left also does on the right. -/
private theorem homotopic_comp_reverse_of_forall {a a' : 𝔸.LetterVertex} {X : 𝔸.Path a' a}
    (hX : ∀ {z : 𝔸.LetterVertex} (P : 𝔸.Path a z) (h : a = a'),
      Path.Homotopic (X.comp P) (Quiver.Path.cast h rfl P))
    {z : 𝔸.LetterVertex} (Q : 𝔸.Path z a) (h : a = a') :
    Path.Homotopic (Q.comp X.reverse) (Quiver.Path.cast rfl h Q) := by
  have := (hX Q.reverse h).reverse
  rwa [Quiver.Path.reverse_comp, Quiver.Path.reverse_reverse, Path.reverse_cast,
    Quiver.Path.reverse_reverse] at this

/-- Conjugating a closed path by a path reading like a transport gives the transported element of
the fundamental group. -/
private theorem cast_mk_reverse_comp_comp {a a' : Γ.V} {X : 𝔸.Path ⟨a'⟩ ⟨a⟩}
    (hX : ∀ {z : 𝔸.LetterVertex} (P : 𝔸.Path ⟨a⟩ z) (h : (⟨a⟩ : 𝔸.LetterVertex) = ⟨a'⟩),
      Path.Homotopic (X.comp P) (Quiver.Path.cast h rfl P))
    {Q P : 𝔸.Path ⟨a'⟩ ⟨a'⟩} (hQ : Path.Homotopic Q P) {b : Γ.V} (h : a = b) (h' : a' = b) :
    MulEquiv.cast (M := π₁ 𝔸) h (π₁.mk ((X.reverse.comp Q).comp X)) =
      MulEquiv.cast (M := π₁ 𝔸) h' (π₁.mk P) := by
  subst h'
  obtain rfl : a = a' := h
  have hX' : Path.Homotopic X .nil := by simpa using hX .nil rfl
  simp only [MulEquiv.cast_apply, cast_eq]
  rw [π₁.mk_eq_mk_iff]
  have := ((hX'.reverse.comp_right Q).comp_right X).trans
    ((Path.Homotopic.refl _).comp hX')
  simp only [Quiver.Path.reverse, Quiver.Path.nil_comp, Quiver.Path.comp_nil] at this
  exact this.trans hQ

variable (htgt) in
/-- Every vertex `w` of `B` is joined to the vertex of `B` underlying its image in the fold by a
path reading like a transport: the empty path, or `f₁⁻¹ f₂` for `w = y₂`. -/
private theorem exists_connector (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁)
    (w : B.graph.V) :
    ∃ K : B.toGraphOfGroups.Path ⟨(B.graph.foldV f₁ f₂ htgt w).val⟩ ⟨w⟩,
      ∀ {z : 𝔸.LetterVertex} (P : 𝔸.Path ⟨B.typ.mapV w⟩ z)
        (h : (⟨B.typ.mapV w⟩ : 𝔸.LetterVertex) = ⟨B.typ.mapV (B.graph.foldV f₁ f₂ htgt w).val⟩),
        Path.Homotopic ((B.toHom.mapPath K).comp P) (Quiver.Path.cast h rfl P) := by
  by_cases hw : w = B.graph.tgt f₂
  · subst hw
    rw [SerreGraph.foldV_tgt_right]
    exact ⟨connector hsrc, homotopic_mapPath_connector_comp hsrc hα hω⟩
  · rw [SerreGraph.foldV_of_ne _ _ _ _ hw]
    refine ⟨.nil, fun P h => ?_⟩
    rw [Hom.mapPath_nil, Quiver.Path.nil_comp, Quiver.Path.cast_rfl_rfl]
    exact .refl _

/-- The letters `g, d, k` and `g', d', k'` of the same dart of `Γ` agree up to transporting the
endpoints when the vertex group elements do. -/
private theorem heq_ofVertex_comp_ofDart_comp_ofVertex {a a' b b' : Γ.V} (ha : a = a')
    (hb : b = b') {g : 𝔸.vertexGroup a} {g' : 𝔸.vertexGroup a'} (hg : HEq g g') {d : a ⟶ b}
    {d' : a' ⟶ b'} (hd : d.val = d'.val) {k : 𝔸.vertexGroup b} {k' : 𝔸.vertexGroup b'}
    (hk : HEq k k') :
    HEq (((Path.ofVertex g).comp (Path.ofDart d)).comp (Path.ofVertex k))
      (((Path.ofVertex g').comp (Path.ofDart d')).comp (Path.ofVertex k')) := by
  subst ha hb
  cases hg
  cases hk
  obtain rfl : d = d' := Subtype.ext hd
  rfl

/-- A dart of the fold lifts to a path of `B` reading the same letters up to homotopy. -/
private theorem exists_path_dart (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁)
    (e : (B.graph.fold f₁ f₂ htgt).E) :
    ∃ q : B.toGraphOfGroups.Path ⟨(B.graph.foldV f₁ f₂ htgt (B.graph.src e.val)).val⟩
        ⟨(B.graph.foldV f₁ f₂ htgt (B.graph.tgt e.val)).val⟩,
      Path.Homotopic (B.toHom.mapPath q)
        ((B.fold htgt he).toHom.mapLetter (Letter.dart ((B.fold htgt he).graph.dart e))) := by
  obtain ⟨Ks, hKs⟩ := exists_connector htgt hsrc hα hω (B.graph.src e.val)
  obtain ⟨Kt, hKt⟩ := exists_connector htgt hsrc hα hω (B.graph.tgt e.val)
  have hs : (⟨B.typ.mapV (B.graph.src e.val)⟩ : 𝔸.LetterVertex) =
      ⟨B.typ.mapV (B.graph.foldV f₁ f₂ htgt (B.graph.src e.val)).val⟩ :=
    congrArg _ (SerreGraph.foldLift_mapV_foldV htgt B.typ he.symm _).symm
  have ht : (⟨B.typ.mapV (B.graph.tgt e.val)⟩ : 𝔸.LetterVertex) =
      ⟨B.typ.mapV (B.graph.foldV f₁ f₂ htgt (B.graph.tgt e.val)).val⟩ :=
    congrArg _ (SerreGraph.foldLift_mapV_foldV htgt B.typ he.symm _).symm
  refine ⟨Ks.comp ((Path.ofDart (B.graph.dart e.val)).comp Kt.reverse), ?_⟩
  rw [Hom.mapPath_comp, Hom.mapPath_comp, Hom.mapPath_reverse]
  refine (hKs _ hs).trans ((Path.Homotopic.cast hs rfl
    (homotopic_comp_reverse_of_forall (fun P h => hKt P h) _ ht)).trans ?_)
  have key : Quiver.Path.cast hs rfl (Quiver.Path.cast rfl ht
      (B.toHom.mapPath (Path.ofDart (B.graph.dart e.val)))) =
        (B.fold htgt he).toHom.mapLetter (Letter.dart ((B.fold htgt he).graph.dart e)) := by
    refine (Quiver.Path.cast_cast _ _ _ _ _).trans ((Quiver.Path.cast_eq_iff_heq hs ht _ _).2
      ((heq_of_eq (B.toHom_mapPath_ofDart_eq e.val
        (d := ⟨B.typ.mapE e.val, B.typ.map_src e.val, B.typ.map_tgt _ e.val⟩) rfl rfl rfl)).trans
        ((heq_ofVertex_comp_ofDart_comp_ofVertex (congrArg LetterVertex.as hs)
          (congrArg LetterVertex.as ht) ?_ ?_ ?_).trans
            (heq_of_eq ((B.fold htgt he).toHom_mapLetter_dart e)).symm)))
    · simp only [MulEquiv.cast_apply, fold_labelα]
      exact (cast_heq _ _).trans (cast_heq _ _).symm
    · -- The type of a dart of the fold is its type in `B`.
      rfl
    · simp only [MulEquiv.cast_apply, labelω_fold]
      exact (cast_heq _ _).trans (cast_heq _ _).symm
  exact key ▸ .refl _

/-- The vertex groups of the fold are read along closed paths of `B`: an element of `B_{y₂}`, read
at `y₁`, along the closed path `f₁⁻¹ f₂ b f₂⁻¹ f₁`. -/
private theorem fold_grp_le_loopSubgroup (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁) :
    ∀ z : (B.graph.fold f₁ f₂ htgt).V, (B.fold htgt he).grp z ≤ B.loopSubgroup z.val := by
  refine (forall_fold_grp_iff B htgt he (P := fun z H => H ≤ B.loopSubgroup z.val)).2
    ⟨sup_le (B.grp_le_loopSubgroup _) (Subgroup.map_le_iff_le_comap.2 fun b hb => ?_),
      fun z _ => B.grp_le_loopSubgroup _⟩
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
  have h : (⟨B.typ.mapV (B.graph.tgt f₂)⟩ : 𝔸.LetterVertex) = ⟨B.typ.mapV (B.graph.tgt f₁)⟩ :=
    congrArg _ (B.typ.mapV_tgt_eq_of_mapE_eq he)
  refine mem_loopSubgroup.2 ⟨(connector hsrc).comp
    ((Path.ofVertex (𝔸 := B.toGraphOfGroups) (a := B.graph.tgt f₂) ⟨b, hb⟩).comp
    (connector hsrc).reverse), ?_⟩
  rw [Hom.mapPath_comp, Hom.mapPath_comp, Hom.mapPath_reverse, Hom.mapPath_ofVertex]
  refine (homotopic_mapPath_connector_comp hsrc hα hω _ h).trans ((Path.Homotopic.cast h rfl
    (homotopic_comp_reverse_of_forall (fun P h => homotopic_mapPath_connector_comp hsrc hα hω P h)
      _ h)).trans ?_)
  rw [Quiver.Path.cast_cast, Path.cast_ofVertex (B.typ.mapV_tgt_eq_of_mapE_eq he)]
  exact .refl _

/-- A path of the fold lifts to a path of `B` reading the same `𝔸`-path up to homotopy. -/
private theorem exists_path_lift (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁)
    {x' : (B.graph.fold f₁ f₂ htgt).V} {y : (B.fold htgt he).toGraphOfGroups.LetterVertex}
    (p : (B.fold htgt he).toGraphOfGroups.Path ⟨x'⟩ y) :
    ∃ q : B.toGraphOfGroups.Path ⟨x'.val⟩ ⟨y.as.val⟩,
      Path.Homotopic (B.toHom.mapPath q) ((B.fold htgt he).toHom.mapPath p) := by
  induction p with
  | nil => exact ⟨.nil, by rw [Hom.mapPath_nil, Hom.mapPath_nil]; exact .refl _⟩
  | cons p l ih =>
    obtain ⟨q, h⟩ := ih
    cases l with
    | vertex b =>
      obtain ⟨r, hr⟩ := mem_loopSubgroup.1 (fold_grp_le_loopSubgroup hsrc hα hω _ b.property)
      refine ⟨q.comp r, ?_⟩
      rw [Hom.mapPath_comp, Hom.mapPath_cons, Hom.mapLetter_vertex]
      exact h.comp hr
    | dart f =>
      obtain ⟨e, rfl, rfl⟩ := f
      -- The endpoints of the lift are those of `e` in the fold, read in `B`.
      obtain ⟨r, hr⟩ : ∃ r : B.toGraphOfGroups.Path ⟨((B.fold htgt he).graph.src e).val⟩
          ⟨((B.fold htgt he).graph.tgt e).val⟩, Path.Homotopic (B.toHom.mapPath r)
            ((B.fold htgt he).toHom.mapLetter (Letter.dart ((B.fold htgt he).graph.dart e))) :=
        exists_path_dart hsrc hα hω e
      rw [(Subtype.ext ((B.fold htgt he).graph.dart_val e).symm :
        (⟨e, rfl, rfl⟩ : (B.fold htgt he).graph.src e ⟶ (B.fold htgt he).graph.tgt e) =
          (B.fold htgt he).graph.dart e)]
      refine ⟨q.comp r, ?_⟩
      rw [Hom.mapPath_comp, Hom.mapPath_cons]
      exact h.comp hr

/-- The labels at the start of the reverses of `f₁` and `f₂` agree when their end labels do. -/
private theorem heq_labelα_rev
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁) :
    HEq (B.labelα (B.graph.rev f₂)) (B.labelα (B.graph.rev f₁)) := by
  rw [labelω_def, labelω_def, map_inv, inv_inj] at hω
  simp only [MulEquiv.cast_apply, cast_cast] at hω
  exact (cast_heq _ _).symm.trans ((heq_of_eq hω).trans (cast_heq _ _))

/-- An element of the vertex group of `B` at `z` lies in the vertex group of the fold at the image
of `z`. -/
private theorem cast_mem_fold_grp {z : B.graph.V} {c : 𝔸.vertexGroup (B.typ.mapV z)}
    (hc : c ∈ B.grp z) {z' : (B.graph.fold f₁ f₂ htgt).V} (hz : B.graph.foldV f₁ f₂ htgt z = z')
    (h : B.typ.mapV z = B.typ.mapV z'.val) :
    MulEquiv.cast (M := 𝔸.vertexGroup) h c ∈ (B.fold htgt he).grp z' := by
  by_cases hz₂ : z = B.graph.tgt f₂
  · subst hz₂
    obtain rfl : z' = ⟨B.graph.tgt f₁, htgt⟩ := hz.symm.trans (SerreGraph.foldV_tgt_right ..)
    rw [fold_grp_tgt]
    exact Subgroup.mem_sup_right ⟨c, hc, rfl⟩
  · obtain rfl : z' = ⟨z, hz₂⟩ := hz.symm.trans (SerreGraph.foldV_of_ne _ _ _ _ hz₂)
    rw [MulEquiv.cast_apply, cast_eq]
    exact grp_le_fold_grp B htgt he ⟨z, hz₂⟩ hc

/-- The fold of two darts with distinct terminal vertices, the same initial vertex, the same type
and the same labels at both ends preserves the represented subgroup (Kapovich, Weidmann and
Myasnikov, Proposition 4.15). -/
theorem subgroup_fold (hsrc : B.graph.src f₁ = B.graph.src f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁)
    (hω : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he (B.labelω f₂) = B.labelω f₁) :
    (B.fold htgt he).subgroup = B.subgroup := by
  refine le_antisymm (fun g hg => ?_) ?_
  · -- Lift a closed path of the fold to `B` and conjugate it back to the base vertex of `B`.
    obtain ⟨p, rfl⟩ := (mem_subgroup_iff _).1 hg
    obtain ⟨q, hq⟩ := exists_path_lift hsrc hα hω p
    obtain ⟨K, hK⟩ := exists_connector htgt hsrc hα hω B.base
    refine (mem_subgroup_iff B).2 ⟨(K.reverse.comp q).comp K, ?_⟩
    rw [Hom.mapPath_comp, Hom.mapPath_comp, Hom.mapPath_reverse]
    exact cast_mk_reverse_comp_comp (fun P h => hK P h) hq B.typ_base (B.fold htgt he).typ_base
  · -- The folding map from `B` onto the fold.
    refine subgroup_le_of_serreGraphHom (B' := B.fold htgt he) (SerreGraph.foldHom htgt hsrc)
      (fun z => ?_) (SerreGraph.foldLift_mapE_foldHom htgt B.typ he.symm hsrc)
      (SerreGraph.foldHom_mapV htgt hsrc B.base) (fun z c hc => ?_) (fun f => ⟨1, one_mem _, ?_⟩)
    · rw [SerreGraph.foldHom_mapV]
      exact SerreGraph.foldLift_mapV_foldV htgt B.typ he.symm z
    · rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
      exact cast_mem_fold_grp hc (SerreGraph.foldHom_mapV htgt hsrc z).symm _
    · have hc {e e' : Γ.E} (h : e = e') (a : 𝔸.vertexGroup (Γ.src e)) :
          HEq (MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) h a) a := by
        subst h
        rfl
      refine eq_of_heq (HEq.trans ?_ (hc _ _).symm)
      rw [one_mul, fold_labelα]
      rcases (SerreGraph.foldHom_mapE_eq_iff htgt hsrc).1
          (rfl : (SerreGraph.foldHom htgt hsrc).mapE f = _) with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact congr_arg_heq B.labelα h
      · exact (hc he _).symm.trans ((heq_of_eq hα).trans
          (congr_arg_heq B.labelα h.symm))
      · exact (heq_labelα_rev hω).trans (congr_arg_heq B.labelα h.symm)

/-- The vertex groups of the fold are finitely generated when those of `B` are. -/
private theorem fg_fold_grp (hB : ∀ z, (B.grp z).FG) (z : (B.graph.fold f₁ f₂ htgt).V) :
    ((B.fold htgt he).grp z).FG :=
  (forall_fold_grp_iff B htgt he (P := fun _ H => H.FG)).2
    ⟨(hB _).sup (by
      have := (Group.fg_iff_subgroup_fg _).2 (hB (B.graph.tgt f₂))
      exact (Group.fg_iff_subgroup_fg _).1 inferInstance), fun _ _ => hB _⟩ z

/-- The fold of a finite `𝔸`-graph along two darts with the same initial vertex and distinct
terminal vertices is finite. -/
theorem IsFinite.fold (hB : B.IsFinite) (hsrc : B.graph.src f₁ = B.graph.src f₂) :
    (B.fold htgt he).IsFinite where
  finite_E := by
    have := hB.finite_E
    exact inferInstanceAs (Finite (B.graph.fold f₁ f₂ htgt).E)
  connected := hB.connected.fold htgt hsrc
  fg := fg_fold_grp hB.fg

/-- The ranks of the vertex groups of the fold of a finite `𝔸`-graph sum to at most those of `B`:
the vertex group `⟨B_{y₁}, B_{y₂}⟩` replaces `B_{y₁}` and `B_{y₂}`. -/
private theorem finsum_rankGrp_fold_le (hB : B.IsFinite) :
    ∑ᶠ z, (B.fold htgt he).rankGrp z ≤ ∑ᶠ z, B.rankGrp z := by
  classical
  have : Fintype B.graph.V := have := hB.finite_V; Fintype.ofFinite _
  let : Fintype (B.fold htgt he).graph.V :=
    inferInstanceAs (Fintype {a : B.graph.V // a ≠ B.graph.tgt f₂})
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_eq_add_sum_subtype_ne _ (B.graph.tgt f₂)]
  refine (Finset.sum_le_sum (g := fun z : (B.fold htgt he).graph.V => B.rankGrp z.val +
    if z = ⟨B.graph.tgt f₁, htgt⟩ then B.rankGrp (B.graph.tgt f₂) else 0) fun z _ => ?_).trans
      (le_of_eq ?_)
  swap
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [add_comm]
    -- The two sums run over the same vertices, with possibly different `Fintype` instances.
    exact congrArg _ (Fintype.sum_equiv (.refl _) _ _ fun _ => rfl)
  by_cases hz : z = ⟨B.graph.tgt f₁, htgt⟩
  · subst hz
    simp only [↓reduceIte]
    have h₁ := (Group.fg_iff_subgroup_fg _).2 (hB.fg (B.graph.tgt f₁))
    have h₂ := (Group.fg_iff_subgroup_fg _).2 (hB.fg (B.graph.tgt f₂))
    have h₃ := (Group.fg_iff_subgroup_fg _).2
      (fg_fold_grp (htgt := htgt) (he := he) hB.fg ⟨B.graph.tgt f₁, htgt⟩)
    rw [rankGrp_eq, rankGrp_eq, rankGrp_eq]
    -- The vertex group of the fold is `B_{y₁} ⊔ B_{y₂}`, read in the vertex group of its type.
    have key (K : Subgroup (𝔸.vertexGroup (B.typ.mapV (B.graph.tgt f₁))))
        (hK : K = B.grp (B.graph.tgt f₁) ⊔ (B.grp (B.graph.tgt f₂)).map
          (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.mapV_tgt_eq_of_mapE_eq he)).toMonoidHom)
        [Group.FG K] :
        Group.rank K ≤
          Group.rank (B.grp (B.graph.tgt f₁)) + Group.rank (B.grp (B.graph.tgt f₂)) := by
      subst hK
      exact (Subgroup.rank_sup_le _ _).trans (Nat.add_le_add_left
        (Group.rank_le_of_surjective _ (MonoidHom.subgroupMap_surjective _ _)) _)
    exact @key _ (fold_grp_tgt B htgt he) h₃
  · simp only [hz, ↓reduceIte, add_zero]
    exact (rankGrp_congr (B := B.fold htgt he) (B' := B)
      (MulEquiv.subgroupCongr (fold_grp_of_ne B htgt he hz))).le

/-- The fold of two darts with distinct terminal vertices of a finite `𝔸`-graph does not increase
the complexity: the underlying graph loses one vertex and one geometric edge, so its rank does not
change, and the vertex groups `B_{y₁}` and `B_{y₂}` are replaced by `⟨B_{y₁}, B_{y₂}⟩`, of rank at
most the sum of their ranks (Kapovich, Weidmann and Myasnikov, proof of Theorem 6.2). -/
theorem complexity_fold_le (hB : B.IsFinite) :
    (B.fold htgt he).complexity ≤ B.complexity := by
  have := hB.finite_E
  have := hB.finite_V
  have hrank := finsum_rankGrp_fold_le hB (htgt := htgt) (he := he)
  have hE : Nat.card (B.fold htgt he).graph.GeomEdge + 1 = Nat.card B.graph.GeomEdge :=
    B.graph.card_fold_geomEdge_add_one f₁ f₂ htgt
  have hV : Nat.card (B.fold htgt he).graph.V + 1 = Nat.card B.graph.V :=
    B.graph.card_fold_V_add_one f₁ f₂ htgt
  rw [complexity_def, complexity_def]
  omega

end fold

end AGraph

end GraphOfGroups

end TauCeti
