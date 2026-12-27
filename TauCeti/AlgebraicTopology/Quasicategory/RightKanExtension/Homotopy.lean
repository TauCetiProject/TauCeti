/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Prism.Comma
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Homotopies into right Kan extensions

Right Kan extensions of maps of quasicategories are universal for homotopies. Let `B` and `D` be
quasicategories, `S` a subcomplex of `B` and `G' : B ⟶ D` a map whose pointwise cones along `S` are
limit cones. Then every homotopy from the restriction to `S` of a map `G : B ⟶ D` to the restriction
of `G'` extends to a homotopy from `G` to `G'`, and the class of the extension in the homotopy
category of `Fun(B, D)` is unique.

## Main results

* `SSet.exists_homotopy_whiskerRight_ι_eq`: the existence of the extension, under the hypotheses
  above on `B`, `D`, `S` and `G'`.
* `SSet.homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq`: its uniqueness in the homotopy category,
  under the same hypotheses.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.17.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

variable {B D : SSet.{u}} [Quasicategory B] [Quasicategory D] {G G' : B ⟶ D}

/-- A lifting problem of `∂Δ[n + 1] ⟶ Δ[n + 1]` against the restriction `Fun(B, D) ⟶ Fun(S, D)` to a
subcomplex `S` has a solution if the last vertex of the boundary is sent to a map all of whose
pointwise cones along `S` are limit cones. -/
private lemma exists_lift_pre_boundary {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl)) {n : ℕ}
    (t : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom B).obj D)
    (ht : t.app _ (boundary.vertex n (Fin.last (n + 1))) = (ihomObj₀Equiv B D).symm G')
    (b : Δ[n + 1] ⟶ (ihom (S : SSet)).obj D) (w : t ≫ (pre S.ι).app D = ∂Δ[n + 1].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ (ihom B).obj D, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ (pre S.ι).app D = b := by
  refine exists_lift_pre_of_exists_extension_unionProd S ∂Δ[n + 1] t b w
    fun f hf _ ↦ comma.exists_extension_unionProd_boundary S f fun x ↦ ?_
  have hG : G' = lift (𝟙 B) (const (boundary.vertex n (Fin.last (n + 1)))) ≫
      Subcomplex.unionProd.ι₁ S _ ≫ f := by
    rw [hf, ← ihomObj₀Equiv_app, ht, Equiv.apply_symm_apply]
  rw [← hG]
  exact hG' x

/-- **Homotopies into a right Kan extension.** Let `S` be a subcomplex of a quasicategory `B` and
`G'` a map to a quasicategory all of whose pointwise cones along `S` are limit cones. Every homotopy
from the restriction of a map `G` to the restriction of `G'` extends to a homotopy from `G` to
`G'`. -/
theorem exists_homotopy_whiskerRight_ι_eq {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl))
    (α : Homotopy (S.ι ≫ G) (S.ι ≫ G')) : ∃ β : Homotopy G G', S.ι ▷ Δ[1] ≫ β.h = α.h := by
  let e := (ihomEdgeEquiv _ _).symm α
  obtain ⟨t, ht₀, ht₁⟩ : ∃ t : (∂Δ[1] : SSet.{u}) ⟶ (ihom B).obj D,
      boundary.ι 0 ≫ t = yonedaEquiv.symm ((ihomObj₀Equiv B D).symm G') ∧
        boundary.ι 1 ≫ t = yonedaEquiv.symm ((ihomObj₀Equiv B D).symm G) :=
    ⟨_, boundary.ι_zero_comp_descOne _ _, boundary.ι_one_comp_descOne _ _⟩
  have w : t ≫ (pre S.ι).app D = ∂Δ[1].ι ≫ yonedaEquiv.symm e.edge := by
    refine boundary.hom_ext fun i ↦ ?_
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases i
    · refine Eq.trans ?_ (congrArg yonedaEquiv.symm e.tgt_eq).symm
      -- `fin_cases` leaves an unreduced index: `change` restates it as the literal `0`.
      change boundary.ι 0 ≫ t ≫ _ = _
      rw [reassoc_of% ht₀, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
    · refine Eq.trans ?_ (congrArg yonedaEquiv.symm e.src_eq).symm
      -- As above, `change` restates the index as the literal `1`.
      change boundary.ι 1 ≫ t ≫ _ = _
      rw [reassoc_of% ht₁, yonedaEquiv_symm_comp, pre_app_app_ihomObj₀Equiv_symm]
  have hv : t.app _ (boundary.vertex 0 (Fin.last 1)) = (ihomObj₀Equiv B D).symm G' := by
    have hι : boundary.vertex 0 (Fin.last 1) = yonedaEquiv (boundary.ι (0 : Fin 2)) := by
      have := boundary.map_const_yonedaEquiv_ι (n := 0) 0 0
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id] at this
      exact this.symm
    rw [hι, ← yonedaEquiv_comp, ht₀, Equiv.apply_symm_apply]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_boundary hG' t hv _ w
  have hl (i : Fin 2) : yonedaEquiv.symm (((ihom B).obj D).δ i (yonedaEquiv l)) =
      boundary.ι i ≫ t := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← h₁, boundary.ι_ι_assoc]
  let e' : Edge ((ihomObj₀Equiv B D).symm G) ((ihomObj₀Equiv B D).symm G') :=
    Edge.mk (yonedaEquiv l) (yonedaEquiv.symm.injective ((hl 1).trans ht₁))
      (yonedaEquiv.symm.injective ((hl 0).trans ht₀))
  refine ⟨ihomEdgeEquiv _ _ e', curry_injective ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← curry_pre_app, curry_uncurry]
  -- `e'` is a local definition: `change` unfolds its underlying edge, which no lemma rewrites.
  change yonedaEquiv.symm (yonedaEquiv l) ≫ _ = _
  rw [Equiv.symm_apply_apply, h₂]
  exact (congrArg yonedaEquiv.symm (ihomEdgeEquiv_symm_apply_edge _ _ α)).trans
    (Equiv.symm_apply_apply _ _)

/-- Two edges with the same endpoints and the identity of their source form the boundary of a
triangle. -/
private lemma isCompatible_edges_id {X : SSet.{u}} {x y : X _⦋0⦌} (e e' : Edge x y) :
    boundary.IsCompatible ![yonedaEquiv.symm e.edge, yonedaEquiv.symm e'.edge,
      yonedaEquiv.symm (Edge.id x).edge] := by
  rw [boundary.isCompatible_iff]
  intro j k hjk
  fin_cases j <;> fin_cases k <;> try exact absurd hjk (by decide)
  · refine (stdSimplex.δ_comp_yonedaEquiv_symm _ 0).trans
      (Eq.trans ?_ (stdSimplex.δ_comp_yonedaEquiv_symm _ 0).symm)
    exact congrArg _ (e.tgt_eq.trans e'.tgt_eq.symm)
  · refine (stdSimplex.δ_comp_yonedaEquiv_symm _ 1).trans
      (Eq.trans ?_ (stdSimplex.δ_comp_yonedaEquiv_symm _ 0).symm)
    exact congrArg _ (e.src_eq.trans (Edge.id _).tgt_eq.symm)
  · refine (stdSimplex.δ_comp_yonedaEquiv_symm _ 1).trans
      (Eq.trans ?_ (stdSimplex.δ_comp_yonedaEquiv_symm _ 1).symm)
    exact congrArg _ (e'.src_eq.trans (Edge.id _).src_eq.symm)

/-- **Homotopies into a right Kan extension are determined by their restriction.** Let `S` be a
subcomplex of a quasicategory `B` and `G'` a map to a quasicategory `D` all of whose pointwise cones
along `S` are limit cones. Two homotopies from a map `G` to `G'` represent the same morphism in the
homotopy category of `Fun(B, D)` if their restrictions to `S` are equal. -/
theorem homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl)) {β β' : Homotopy G G'}
    (h : S.ι ▷ Δ[1] ≫ β.h = S.ι ▷ Δ[1] ≫ β'.h) :
    HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β') := by
  let e := (ihomEdgeEquiv _ _).symm β
  let e' := (ihomEdgeEquiv _ _).symm β'
  have he : ((pre S.ι).app D).app _ e.edge = ((pre S.ι).app D).app _ e'.edge := by
    rw [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp,
      ← yonedaEquiv_comp, curry_pre_app, curry_pre_app, h]
  -- The faces of the required triangle are `β`, `β'` and the identity of `G`.
  have hf := isCompatible_edges_id e e'
  have h₀ : boundary.ι 0 ≫ hf.desc = yonedaEquiv.symm e.edge := hf.ι_desc 0
  have h₁ : boundary.ι 1 ≫ hf.desc = yonedaEquiv.symm e'.edge := hf.ι_desc 1
  have h₂ : boundary.ι 2 ≫ hf.desc = yonedaEquiv.symm (Edge.id _).edge := hf.ι_desc 2
  -- On `S` this boundary bounds the degenerate triangle on the common restriction.
  let s := Edge.CompStruct.idComp (e.map ((pre S.ι).app D))
  have w : hf.desc ≫ (pre S.ι).app D = ∂Δ[2].ι ≫ yonedaEquiv.symm s.simplex := by
    rw [boundary.eq_ι_comp_iff, Equiv.apply_symm_apply]
    intro j
    fin_cases j
    · refine Eq.trans ?_ s.d₀.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₀) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
    · refine Eq.trans ?_ s.d₁.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₁) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge, he]
    · refine Eq.trans ?_ s.d₂.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₂) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Edge.map_edge, Edge.map_id]
  have hv : hf.desc.app _ (boundary.vertex 1 (Fin.last 2)) = (ihomObj₀Equiv B D).symm G' := by
    have hc : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
    have := boundary.map_const_yonedaEquiv_ι (n := 1) 0 1
    refine (congrArg _ this.symm).trans ?_
    rw [NatTrans.naturality_apply, ← yonedaEquiv_comp, h₀, Equiv.apply_symm_apply, hc]
    exact e.tgt_eq
  obtain ⟨l, hl, -⟩ := exists_lift_pre_boundary hG' hf.desc hv _ w
  have hl' (j : Fin 3) := (boundary.eq_ι_comp_iff _ _).1 hl.symm j
  refine (HomotopyCategory.homMk_eq_homMk_iff e e').2
    ⟨.mk (yonedaEquiv l) ((hl' 2).symm.trans ?_) ((hl' 0).symm.trans ?_)
      ((hl' 1).symm.trans ?_)⟩
  · rw [h₂, Equiv.apply_symm_apply]
  · rw [h₀, Equiv.apply_symm_apply]
  · rw [h₁, Equiv.apply_symm_apply]

end SSet
