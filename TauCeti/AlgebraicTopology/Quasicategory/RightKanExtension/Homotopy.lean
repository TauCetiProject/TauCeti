/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Restriction
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Lifting
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Prism.Comma
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

/-!
# Homotopies into right Kan extensions

Right Kan extensions of maps of quasicategories are universal for homotopies. Let `B` and `D` be
quasicategories, `S` a subcomplex of `B` and `G' : B ⟶ D` a map whose pointwise cones along `S` are
limit cones. Then every homotopy from the restriction to `S` of a map `G : B ⟶ D` to the restriction
of `G'` extends to a homotopy from `G` to `G'`. If `S` is a full subcategory and the pointwise cones
of `G` are limit cones too, the class of the extension in the homotopy category of `Fun(B, D)` is
unique.

## Main results

* `SSet.exists_homotopy_whiskerRight_ι_eq`: the existence of the extension, under the hypotheses
  above on `B`, `D`, `S` and `G'`.
* `SSet.homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq`: its uniqueness in the homotopy category,
  for a full subcategory and two maps `G` and `G'` with pointwise limit cones.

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
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_of_exists_extension_unionProd S ∂Δ[1] t _ w
    fun f hf _ ↦ comma.exists_extension_unionProd_boundary S f fun x ↦ by
      have hv : boundary.vertex 0 (Fin.last 1) = yonedaEquiv (boundary.ι (0 : Fin 2)) := by
        have := boundary.map_const_yonedaEquiv_ι (n := 0) 0 0
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id] at this
        exact this.symm
      have hG : G' = lift (𝟙 B) (const (boundary.vertex 0 (Fin.last 1))) ≫
          Subcomplex.unionProd.ι₁ S _ ≫ f := by
        rw [hf, ← ihomObj₀Equiv_app, hv, ← yonedaEquiv_comp, ht₀, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      rw [← hG]
      exact hG' x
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

/-- **Homotopies between right Kan extensions.** Two homotopies between right Kan extensions along
a full subcategory of a quasicategory, with values in a quasicategory, represent the same morphism
in the homotopy category of `Fun(B, D)` if they agree on the full subcategory. -/
theorem homMk_ihomEdgeEquiv_symm_eq_of_whiskerRight_ι_eq {P : B _⦋0⦌ → Prop}
    (hG : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G rfl))
    (hG' : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b G' rfl))
    {β β' : Homotopy G G'} (h : (B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ β.h =
      (B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ β'.h) :
    HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β) =
      HomotopyCategory.homMk ((ihomEdgeEquiv _ _).symm β') := by
  let R := rightKanExtensions D (B.fullEnhancedSubcategory P).ι
  have : IsFullyFaithful (rightKanExtensions.restriction D (B.fullEnhancedSubcategory P).ι) :=
    .of_rlp_monomorphisms (rightKanExtensions.rlp_restriction D P)
  have hm {T : B ⟶ D}
      (hT : ∀ b, slice.IsLimit _ (comma.pointwiseCone (B.fullEnhancedSubcategory P).ι b T rfl)) :=
    mem_rightKanExtensions_iff.2 hT
  simp only [rightKanExtensions_def, mem_fullEnhancedSubcategory_obj_zero_iff] at hm
  let ε (γ : Homotopy G G') : Edge (X := (R : SSet))
      ⟨_, mem_rightKanExtensions_iff.2 hG⟩
      ⟨_, mem_rightKanExtensions_iff.2 hG'⟩ :=
    Edge.mk ⟨((ihomEdgeEquiv _ _).symm γ).edge, by
      -- `R` is a local definition, so its defining equation needs an explicit left side.
      rw [show R = _ from rightKanExtensions_def _ _, Edge.mem_fullEnhancedSubcategory_obj_iff]
      exact ⟨hm hG, hm hG'⟩⟩
      (Subtype.ext (Edge.src_eq _)) (Subtype.ext (Edge.tgt_eq _))
  have hr (γ : Homotopy G G') :
      ((rightKanExtensions.restriction D (B.fullEnhancedSubcategory P).ι).app _ (ε γ).edge).val =
        yonedaEquiv (curry ((B.fullEnhancedSubcategory P).ι ▷ Δ[1] ≫ γ.h)) := by
    refine (rightKanExtensions.restriction_app_coe _ _ (ε γ).edge).trans ?_
    -- `ε` is a local definition: `change` unfolds the underlying edge of `ε γ`.
    change ((pre (B.fullEnhancedSubcategory P).ι).app D).app _
      ((ihomEdgeEquiv _ _).symm γ).edge = _
    rw [ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp, curry_pre_app]
  have hε : HomotopyCategory.homMk (ε β) = HomotopyCategory.homMk (ε β') := by
    refine HomotopyCategory.homMk_eq_of_homMk_map_eq
      (rightKanExtensions.restriction D (B.fullEnhancedSubcategory P).ι) (congrArg _ ?_)
    ext
    refine Subtype.ext ?_
    rw [Edge.map_edge, Edge.map_edge]
    exact (hr β).trans ((congrArg (fun x ↦ yonedaEquiv (curry x)) h).trans (hr β').symm)
  exact congrArg (fun φ ↦ (mapHomotopyCategory R.ι).map φ) hε

end SSet
