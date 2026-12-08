/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GraphOfGroups.AGraph.Basic
import TauCeti.GroupTheory.GraphOfGroups.AGraph.Fold
import TauCeti.GroupTheory.GraphOfGroups.AGraph.Moves
import TauCeti.GroupTheory.GraphOfGroups.AGraph.Wedge.Complexity
import TauCeti.Algebra.Group.Equiv.Defs

/-!
# Termination of folding over trivial edge groups

A finite based labelled graph over a graph of groups with trivial edge groups can be folded
without changing the subgroup it represents or increasing its complexity. The terminal
labelled graph is obtained by choosing a pair of darts violating foldedness, aligning their
labels by basepoint-admissible auxiliary moves, and folding them. Each such step removes one
geometric edge. Starting with the wedge on a minimum generating set gives a finite folded graph
of complexity at most the rank of the subgroup it represents.

## References

* I. Kapovich, R. Weidmann, A. Myasnikov, *Foldings, graphs of groups and the membership problem*,
  Internat. J. Algebra Comput. 15 (2005), Lemma 4.16 and the proof of Theorem 6.2.
-/

public section

universe u v w x u' v'

namespace TauCeti.GraphOfGroups.AGraph

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {v₀ : Γ.V}
variable {B : AGraph.{u, v, w, x, u', v'} 𝔸 v₀} {f₁ f₂ : B.graph.E}
variable {he : B.typ.mapE f₂ = B.typ.mapE f₁}

/-- With distinct termini, one can align the end labels by conjugating a terminal vertex
away from the basepoint, then fold. -/
private theorem exists_fold_of_tgt_ne (hB : B.IsFinite)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) (htgt : B.graph.tgt f₁ ≠ B.graph.tgt f₂)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) = B.labelα f₁) :
    ∃ C : AGraph.{u, v, w, x, u', v'} 𝔸 v₀, C.IsFinite ∧ C.subgroup = B.subgroup ∧
      C.complexity ≤ B.complexity ∧ Nat.card C.graph.GeomEdge + 1 = Nat.card B.graph.GeomEdge := by
  classical
  wlog hbase : B.base ≠ B.graph.tgt f₂ generalizing f₁ f₂
  · have hbase' : B.base ≠ B.graph.tgt f₁ := (not_ne_iff.mp hbase).trans_ne htgt.symm
    have hα' : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he.symm
        (B.labelα f₁) = B.labelα f₂ := by
      rw [← hα]
      simp [MulEquiv.cast_apply]
    exact this hsrc.symm htgt.symm hα' hbase'
  let endLabel := MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.tgt e)) he
  let g : ∀ z, 𝔸.vertexGroup (B.typ.mapV z) := Pi.mulSingle (B.graph.tgt f₂)
    (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.map_tgt _ f₂)
      ((endLabel.symm (B.labelω f₁))⁻¹ * B.labelω f₂))
  let D := B.conj g
  have hD : D.IsFinite := (isFinite_conj_iff B g).2 hB
  have hDα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (D.labelα f₂) =
      D.labelα f₁ := by
    simp only [D, conj_labelα, map_mul, hα, mul_left_inj]
    exact eq_of_heq <| (MulEquiv.cast_heq _ _).trans <|
      (MulEquiv.cast_heq _ _).trans <|
        (congr_arg_heq g hsrc.symm).trans (MulEquiv.cast_heq _ _).symm
  have hDω : endLabel (D.labelω f₂) = D.labelω f₁ := by
    simp only [D, labelω_conj, g, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne htgt,
      map_one, inv_one, mul_one]
    have hcast (a : 𝔸.vertexGroup (Γ.tgt (B.typ.mapE f₂))) :
        MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.map_tgt _ f₂).symm
          (MulEquiv.cast (M := 𝔸.vertexGroup) (B.typ.map_tgt _ f₂) a) = a := by
      simp [MulEquiv.cast_apply]
    rw [hcast, mul_inv_rev, inv_inv, mul_inv_cancel_left, endLabel.apply_symm_apply]
  have hgrp : g B.base ∈ B.grp B.base := by simp [g, Pi.mulSingle_eq_of_ne hbase]
  have := hB.finite_E
  exact ⟨D.fold htgt he, hD.fold hsrc,
    (D.subgroup_fold hsrc hDα hDω).trans (B.subgroup_conj_of_mem g hgrp),
    (D.complexity_fold_le hD).trans_eq (B.complexity_conj g),
    B.graph.card_fold_geomEdge_add_one f₁ f₂ htgt⟩

/-- Align the start labels by a simple adjustment, then use the fold appropriate to the
termini. The retained dart may be chosen so that the terminal label adjustment fixes the base
vertex. -/
private theorem exists_fold_of_label (hB : B.IsFinite) (hne : f₁ ≠ f₂)
    (hsrc : B.graph.src f₁ = B.graph.src f₂) {a : 𝔸.vertexGroup (Γ.src (B.typ.mapE f₁))}
    (ha : a ∈ B.grpSrc f₁)
    (hα : MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he (B.labelα f₂) =
      a * B.labelα f₁) :
    ∃ C : AGraph.{u, v, w, x, u', v'} 𝔸 v₀, C.IsFinite ∧ C.subgroup = B.subgroup ∧
      C.complexity ≤ B.complexity ∧ Nat.card C.graph.GeomEdge + 1 = Nat.card B.graph.GeomEdge := by
  classical
  let startLabel := MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he
  let adj : ∀ f, 𝔸.vertexGroup (Γ.src (B.typ.mapE f)) :=
    Pi.mulSingle f₂ (MulEquiv.cast (M := fun e => 𝔸.vertexGroup (Γ.src e)) he.symm a⁻¹)
  have hadj (f : B.graph.E) : adj f ∈ B.grpSrc f := by
    by_cases hf : f = f₂
    · subst f
      rw [mem_grpSrc] at ha ⊢
      simp only [adj, Pi.mulSingle_eq_same, map_inv, inv_mem_iff,
        MulEquiv.cast_apply, cast_cast] at ha ⊢
      exact B.cast_mem_grp hsrc ha
    · simp [adj, Pi.mulSingle_eq_of_ne hf]
  let D := B.adjust adj
  have hD : D.IsFinite := (isFinite_adjust_iff B adj).2 hB
  have hAdj : startLabel (adj f₂) = a⁻¹ := by
    simp [adj, startLabel, MulEquiv.cast_apply]
  have hα' : startLabel (B.labelα f₂) = a * B.labelα f₁ := hα
  have hDα : startLabel (D.labelα f₂) = D.labelα f₁ := by
    simp only [D, adjust_labelα, map_mul, hAdj, hα', inv_mul_cancel_left]
    simp [adj, Pi.mulSingle_eq_of_ne hne]
  suffices ∃ C : AGraph.{u, v, w, x, u', v'} 𝔸 v₀, C.IsFinite ∧ C.subgroup = D.subgroup ∧
      C.complexity ≤ D.complexity ∧ Nat.card C.graph.GeomEdge + 1 = Nat.card D.graph.GeomEdge by
    obtain ⟨C, hC, hsub, hle, hcard⟩ := this
    exact ⟨C, hC, hsub.trans (B.subgroup_adjust adj hadj),
      hle.trans_eq (B.complexity_adjust adj), hcard⟩
  by_cases htgt : B.graph.tgt f₁ = B.graph.tgt f₂
  · have := hB.finite_E
    exact ⟨D.foldParallel htgt, hD.foldParallel hne hsrc, D.subgroup_foldParallel hne hsrc he hDα,
      D.complexity_foldParallel_le hD hne hsrc, B.graph.card_deleteEdge_geomEdge_add_one f₂⟩
  · exact exists_fold_of_tgt_ne hD hsrc htgt hDα

variable [∀ e, Subsingleton (𝔸.edgeGroup e)]

/-- Over trivial edge groups a failure of foldedness comes from two distinct darts with
equivalent start labels. Folding them removes one geometric edge. -/
private theorem exists_fold_of_not_isFolded (hB : B.IsFinite) (h : ¬ B.IsFolded) :
    ∃ C : AGraph.{u, v, w, x, u', v'} 𝔸 v₀, C.IsFinite ∧ C.subgroup = B.subgroup ∧
      C.complexity ≤ B.complexity ∧ Nat.card C.graph.GeomEdge + 1 = Nat.card B.graph.GeomEdge := by
  classical
  by_contra! hn
  apply h
  constructor
  · intro f₁ f₂ hsrc he ⟨a, ha, c, hα⟩
    by_contra hne
    obtain rfl : c = 1 := Subsingleton.elim _ _
    simp only [map_one, mul_one] at hα
    obtain ⟨C, hC, hsub, hle, hcard⟩ := exists_fold_of_label hB hne hsrc ha hα
    exact hn C hC hsub hle hcard
  · intro f
    ext c
    obtain rfl : c = 1 := Subsingleton.elim _ _
    simp

/-- A finite based labelled graph over trivial edge groups admits a finite folded graph
representing the same subgroup and of at most the original complexity. -/
theorem exists_folded (hB : B.IsFinite) :
    ∃ C : AGraph.{u, v, w, x, u', v'} 𝔸 v₀, C.IsFinite ∧ C.IsFolded ∧
      C.subgroup = B.subgroup ∧ C.complexity ≤ B.complexity := by
  induction B using (measure fun D : AGraph.{u, v, w, x, u', v'} 𝔸 v₀ =>
      Nat.card D.graph.GeomEdge).wf.induction with
  | h B ih =>
    by_cases h : B.IsFolded
    · exact ⟨B, hB, h, rfl, le_rfl⟩
    · obtain ⟨D, hD, hsub, hle, hcard⟩ := exists_fold_of_not_isFolded hB h
      have hlt : Nat.card D.graph.GeomEdge < Nat.card B.graph.GeomEdge := by omega
      obtain ⟨C, hC, hfold, heq, hcomp⟩ := ih D hlt hD
      exact ⟨C, hC, hfold, heq.trans hsub, hcomp.trans hle⟩

/-- Every finitely generated subgroup of the fundamental group of a graph of groups with
trivial edge groups is represented by a finite folded graph of complexity at most its rank. -/
theorem exists_folded_subgroup (H : Subgroup (π₁ 𝔸 v₀)) [Group.FG H] :
    ∃ C : AGraph.{u, v, w, x, 0, 0} 𝔸 v₀, C.IsFinite ∧ C.IsFolded ∧
      C.subgroup = H ∧ C.complexity ≤ Group.rank H := by
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec H
  let T := S.map ⟨H.subtype, Subtype.val_injective⟩
  have hT : Subgroup.closure (T : Set (π₁ 𝔸 v₀)) = H := by
    rw [Finset.coe_map]
    exact (MonoidHom.map_closure H.subtype _).symm.trans (by
      rw [hS, Subgroup.map_top, Subgroup.range_subtype])
  obtain ⟨B, hB, hsub, hle⟩ := exists_isFinite_subgroup_eq_closure_complexity_le_card 𝔸 v₀ T
  obtain ⟨C, hC, hfold, heq, hcomp⟩ := exists_folded hB
  exact ⟨C, hC, hfold, heq.trans (hsub.trans hT),
    (hcomp.trans hle).trans_eq ((Finset.card_map _).trans hcard)⟩

end TauCeti.GraphOfGroups.AGraph
