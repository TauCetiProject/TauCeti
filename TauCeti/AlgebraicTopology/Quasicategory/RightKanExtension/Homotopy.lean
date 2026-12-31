/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction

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
* `SSet.homMk_eq_of_homMk_map_pre_eq`: the restriction determines the class of an extension
  in the homotopy category.
* `SSet.homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq`: the case of equal restrictions.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.17.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

variable {B D : SSet.{u}} [Quasicategory B] [Quasicategory D] {G G' : B ⟶ D}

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
    rw [boundary.eq_ι_comp_iff, Equiv.apply_symm_apply]
    intro j
    fin_cases j
    · refine Eq.trans ?_ e.tgt_eq.symm
      refine (congrArg yonedaEquiv ((reassoc_of% ht₀) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, pre_app_app_ihomObj₀Equiv_symm]
    · refine Eq.trans ?_ e.src_eq.symm
      refine (congrArg yonedaEquiv ((reassoc_of% ht₁) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, pre_app_app_ihomObj₀Equiv_symm]
  have hv : t.app _ (boundary.vertex 0 (Fin.last 1)) = (ihomObj₀Equiv B D).symm G' := by
    have hι : boundary.vertex 0 (Fin.last 1) = yonedaEquiv (boundary.ι (0 : Fin 2)) := by
      have := boundary.map_const_yonedaEquiv_ι (n := 0) 0 0
      rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id] at this
      exact this.symm
    rw [hι, ← yonedaEquiv_comp, ht₀, Equiv.apply_symm_apply]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_boundary hG' t hv _ w
  have hl := (boundary.eq_ι_comp_iff _ _).1 h₁.symm
  let e' : Edge ((ihomObj₀Equiv B D).symm G) ((ihomObj₀Equiv B D).symm G') :=
    Edge.mk (yonedaEquiv l) ((hl 1).symm.trans (by rw [ht₁, Equiv.apply_symm_apply]))
      ((hl 0).symm.trans (by rw [ht₀, Equiv.apply_symm_apply]))
  refine ⟨ihomEdgeEquiv _ _ e', curry_injective ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← curry_pre_app, curry_uncurry]
  simp only [e', Edge.mk_edge]
  rw [Equiv.symm_apply_apply, h₂]
  exact (congrArg yonedaEquiv.symm (ihomEdgeEquiv_symm_apply_edge _ _ α)).trans
    (Equiv.symm_apply_apply _ _)

/-- Two edges into a right Kan extension have the same class in the homotopy category
if their restrictions represent the same morphism. -/
theorem homMk_eq_of_homMk_map_pre_eq {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl))
    {e e' : Edge ((ihomObj₀Equiv B D).symm G) ((ihomObj₀Equiv B D).symm G')}
    (h : HomotopyCategory.homMk (e.map ((pre S.ι).app D)) =
      HomotopyCategory.homMk (e'.map ((pre S.ι).app D))) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' := by
  obtain ⟨s⟩ := (HomotopyCategory.homMk_eq_homMk_iff _ _).1 h
  -- Lift the triangle witnessing equality of the restricted classes with this boundary.
  have hf := boundary.isCompatible_edges (.id _) e e'
  have h₀ : boundary.ι 0 ≫ hf.desc = yonedaEquiv.symm e.edge := hf.ι_desc 0
  have h₁ : boundary.ι 1 ≫ hf.desc = yonedaEquiv.symm e'.edge := hf.ι_desc 1
  have h₂ : boundary.ι 2 ≫ hf.desc = yonedaEquiv.symm (Edge.id _).edge := hf.ι_desc 2
  have w : hf.desc ≫ (pre S.ι).app D = ∂Δ[2].ι ≫ yonedaEquiv.symm s.simplex := by
    rw [boundary.eq_ι_comp_iff, Equiv.apply_symm_apply]
    intro j
    fin_cases j
    · refine Eq.trans ?_ s.d₀.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₀) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
    · refine Eq.trans ?_ s.d₁.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₁) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Edge.map_edge]
    · refine Eq.trans ?_ s.d₂.symm
      refine (congrArg yonedaEquiv ((reassoc_of% h₂) _)).trans ?_
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← Edge.map_edge, Edge.map_id]
  have hv : hf.desc.app _ (boundary.vertex 1 (Fin.last 2)) = (ihomObj₀Equiv B D).symm G' := by
    have := boundary.map_const_yonedaEquiv_ι (n := 1) 0 1
    refine (congrArg _ this.symm).trans ?_
    rw [NatTrans.naturality_apply, ← yonedaEquiv_comp, h₀, Equiv.apply_symm_apply,
      ← SimplexCategory.δ_zero_eq_const]
    exact e.tgt_eq
  obtain ⟨l, hl, -⟩ := exists_lift_pre_boundary hG' hf.desc hv _ w
  have hl' (j : Fin 3) := (boundary.eq_ι_comp_iff _ _).1 hl.symm j
  refine (HomotopyCategory.homMk_eq_homMk_iff e e').2
    ⟨.mk (yonedaEquiv l) ((hl' 2).symm.trans ?_) ((hl' 0).symm.trans ?_)
      ((hl' 1).symm.trans ?_)⟩
  · rw [h₂, Equiv.apply_symm_apply]
  · rw [h₀, Equiv.apply_symm_apply]
  · rw [h₁, Equiv.apply_symm_apply]

/-- **Homotopies into a right Kan extension are determined by their restriction.** Let `S` be a
subcomplex of a quasicategory `B` and `G'` a map to a quasicategory `D` all of whose pointwise cones
along `S` are limit cones. Two homotopies from a map `G` to `G'` represent the same morphism in the
homotopy category of `Fun(B, D)` if their restrictions to `S` are equal. -/
theorem homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq {S : B.Subcomplex}
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone S.ι b G' rfl)) {β β' : Homotopy G G'}
    (h : S.ι ▷ Δ[1] ≫ β.h = S.ι ▷ Δ[1] ≫ β'.h) :
    HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β') := by
  apply homMk_eq_of_homMk_map_pre_eq (G := G) hG'
  apply congrArg HomotopyCategory.homMk
  apply Edge.ext
  rw [Edge.map_edge, Edge.map_edge, ihomEdgeEquiv_symm_apply_edge,
    ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp, ← yonedaEquiv_comp, curry_pre_app,
    curry_pre_app, h]

end SSet
