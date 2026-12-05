/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
import Mathlib.Order.Preorder.Finite

/-!
# Rigidity of functors from top-preserving simplex maps

A functor from `TauCeti.SimplexCategory.TopPreserving` (`Δ_⊤`) to `SimplexCategory` or
`AugmentedSimplexCategory` that agrees on objects with the canonical inclusion, acts injectively
on the initial vertex of maps out of `⦋1⦌`, and preserves the relative order of the initial
vertices of the two nonfinal cofaces `⦋1⦌ ⟶ ⦋2⦌` must equal the canonical inclusion.

Each vertex of `⦋n⦌` is singled out by a top-preserving map `⦋1⦌ ⟶ ⦋n⦌` sending `0` to that
vertex and `1` to the greatest vertex, and pairs of ordered vertices are joined by a
top-preserving triangle `⦋2⦌ ⟶ ⦋n⦌`. Thus the induced map on vertices is an increasing
injection of a finite linear order, hence the identity.

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics **286** (2016), §3.3.
-/

public section

open CategoryTheory Simplicial

namespace CategoryTheory.Functor

open _root_.SimplexCategory TauCeti.SimplexCategory

private def topEdge (X : TopPreserving) (j : Fin (X.obj.len + 1)) :
    TopPreserving.mk 1 ⟶ X :=
  ⟨Hom.mk ⟨fun i ↦ if i = 0 then j else Fin.last X.obj.len, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [Fin.le_last] at hab ⊢⟩,
    (preservesTop_iff _).2 rfl⟩

private theorem topEdge_zero (X : TopPreserving) (j : Fin (X.obj.len + 1)) :
    (topEdge X j).hom.toOrderHom 0 = j := rfl

private theorem topEdge_comp {X Y : TopPreserving} (j : Fin (X.obj.len + 1)) (f : X ⟶ Y) :
    topEdge X j ≫ f = topEdge Y (f.hom.toOrderHom j) := by
  apply TopPreserving.hom_ext'
  ext i : 2
  fin_cases i
  · rfl
  · exact TopPreserving.hom_toOrderHom_last f

private def topTriangle (X : TopPreserving) {j k : Fin (X.obj.len + 1)} (hjk : j ≤ k) :
    TopPreserving.mk 2 ⟶ X :=
  ⟨Hom.mk ⟨fun i ↦ if i = 0 then j else if i = 1 then k else Fin.last X.obj.len, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [hjk, Fin.le_last] at hab ⊢⟩,
    (preservesTop_iff _).2 rfl⟩

private theorem δ_one_comp_topTriangle (X : TopPreserving)
    {j k : Fin (X.obj.len + 1)} (hjk : j ≤ k) :
    TopPreserving.δ (1 : Fin 2) ≫ topTriangle X hjk = topEdge X j := by
  apply TopPreserving.hom_ext'
  ext i : 2
  fin_cases i <;>
    simp [WideSubcategory.comp_def, TopPreserving.δ_hom, toOrderHom_δ_apply, topTriangle,
      topEdge] <;>
    rfl

private theorem δ_zero_comp_topTriangle (X : TopPreserving)
    {j k : Fin (X.obj.len + 1)} (hjk : j ≤ k) :
    TopPreserving.δ (0 : Fin 2) ≫ topTriangle X hjk = topEdge X k := by
  apply TopPreserving.hom_ext'
  ext i : 2
  fin_cases i <;>
    simp [WideSubcategory.comp_def, TopPreserving.δ_hom, toOrderHom_δ_apply, topTriangle,
      topEdge] <;>
    rfl

private theorem map_topEdge_zero
    (F : TopPreserving ⥤ SimplexCategory)
    (hobj : ∀ X : TopPreserving, F.obj X = X.obj)
    (hinj : ∀ X : TopPreserving,
      Function.Injective fun u : TopPreserving.mk 1 ⟶ X ↦
        (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map u ≫ eqToHom (hobj X)).toOrderHom 0)
    (hmono :
      (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (1 : Fin 2)) ≫
        eqToHom (hobj (TopPreserving.mk 2))).toOrderHom 0 ≤
      (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (0 : Fin 2)) ≫
        eqToHom (hobj (TopPreserving.mk 2))).toOrderHom 0)
    (X : TopPreserving) (j : Fin (X.obj.len + 1)) :
    (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (topEdge X j) ≫
      eqToHom (hobj X)).toOrderHom 0 = j := by
  -- copyObj gives a functor with object map `fun X ↦ X.obj` definitionally.
  let G := F.copyObj (fun X ↦ X.obj) (fun X ↦ eqToIso (hobj X))
  let v : Fin (X.obj.len + 1) → Fin (X.obj.len + 1) :=
    fun i ↦ (G.map (topEdge X i)).toOrderHom 0
  have hv : Function.Injective v := by
    intro a b hab
    have heq := hinj X hab
    exact (topEdge_zero X a).symm.trans ((congrArg (fun u : TopPreserving.mk 1 ⟶ X ↦
      u.hom.toOrderHom 0) heq).trans (topEdge_zero X b))
  have hm : Monotone v := by
    intro a b hab
    have ha := congrArg (fun k ↦ k.toOrderHom 0)
      (G.map_comp (TopPreserving.δ (1 : Fin 2)) (topTriangle X hab))
    have hb := congrArg (fun k ↦ k.toOrderHom 0)
      (G.map_comp (TopPreserving.δ (0 : Fin 2)) (topTriangle X hab))
    -- Normalize G's object endpoints before matching the triangle factorizations.
    erw [δ_one_comp_topTriangle] at ha
    erw [δ_zero_comp_topTriangle] at hb
    have htri :
        (G.map (TopPreserving.δ (1 : Fin 2)) ≫ G.map (topTriangle X hab)).toOrderHom 0 ≤
          (G.map (TopPreserving.δ (0 : Fin 2)) ≫ G.map (topTriangle X hab)).toOrderHom 0 := by
      -- Identify G.map with the conjugated F.map in hmono across copyObj.
      have hmono' :
          (G.map (TopPreserving.δ (1 : Fin 2))).toOrderHom 0 ≤
            (G.map (TopPreserving.δ (0 : Fin 2))).toOrderHom 0 := hmono
      simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] using
        (G.map (topTriangle X hab)).toOrderHom.monotone hmono'
    exact (ha.trans_le htri).trans_eq hb.symm
  have hid := OrderHom.eq_id_of_injective (OrderHom.mk v hm) hv
  exact congrArg (fun f : Fin (X.obj.len + 1) →o Fin (X.obj.len + 1) ↦ f j) hid

/-- A functor from `TopPreserving` to `SimplexCategory` that fixes objects, acts injectively
on the initial vertex of maps out of `⦋1⦌`, and preserves the order of the initial vertices
of the two nonfinal cofaces `⦋1⦌ ⟶ ⦋2⦌` equals the wide-subcategory inclusion. -/
theorem eq_wideSubcategoryInclusion_of_topPreserving
    (F : TopPreserving ⥤ SimplexCategory)
    (hobj : ∀ X : TopPreserving, F.obj X = X.obj)
    (hinj : ∀ X : TopPreserving,
      Function.Injective fun u : TopPreserving.mk 1 ⟶ X ↦
        (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map u ≫ eqToHom (hobj X)).toOrderHom 0)
    (hmono :
      (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (1 : Fin 2)) ≫
        eqToHom (hobj (TopPreserving.mk 2))).toOrderHom 0 ≤
      (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (0 : Fin 2)) ≫
        eqToHom (hobj (TopPreserving.mk 2))).toOrderHom 0) :
    F = wideSubcategoryInclusion preservesTop := by
  let G := F.copyObj (fun X ↦ X.obj) (fun X ↦ eqToIso (hobj X))
  have hc (X : TopPreserving) (j : Fin (X.obj.len + 1)) :
      (G.map (topEdge X j)).toOrderHom 0 = j :=
    map_topEdge_zero F hobj hinj hmono X j
  have hG : G = wideSubcategoryInclusion preservesTop := by
    refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
    apply heq_of_eq
    apply Hom.ext
    apply DFunLike.ext
    intro j
    -- Expose X.obj behind copyObj so j has type Fin (X.obj.len + 1).
    change (G.map f).toOrderHom j = ((wideSubcategoryInclusion preservesTop).map f).toOrderHom j
    have h := congrArg (fun k ↦ k.toOrderHom 0) (G.map_comp (topEdge X j) f)
    -- Extended rewriting identifies G's object endpoints with X.obj and Y.obj.
    erw [topEdge_comp, hc, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hc] at h
    exact h.symm
  exact (Functor.ext_of_iso (F.isoCopyObj _ _) hobj (fun _ ↦ rfl)).trans hG

/-- A functor from `TopPreserving` to `AugmentedSimplexCategory` that fixes objects through
the nonempty inclusion, acts injectively on the initial vertex of maps out of `⦋1⦌`, and
preserves the order of the initial vertices of the two nonfinal cofaces `⦋1⦌ ⟶ ⦋2⦌` equals
the inclusion of `TopPreserving` into `AugmentedSimplexCategory`. -/
theorem eq_wideSubcategoryInclusion_comp_inclusion_of_topPreserving
    (F : TopPreserving ⥤ AugmentedSimplexCategory)
    (hobj : ∀ X : TopPreserving, F.obj X = AugmentedSimplexCategory.inclusion.obj X.obj)
    (hinj : ∀ X : TopPreserving,
      Function.Injective fun u : TopPreserving.mk 1 ⟶ X ↦
        AugmentedSimplexCategory.toOrderHom
          (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map u ≫ eqToHom (hobj X))
          ⟨0, by simp⟩)
    (hmono :
      AugmentedSimplexCategory.toOrderHom
        (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (1 : Fin 2)) ≫
          eqToHom (hobj (TopPreserving.mk 2))) ⟨0, by simp⟩ ≤
      AugmentedSimplexCategory.toOrderHom
        (eqToHom (hobj (TopPreserving.mk 1)).symm ≫ F.map (TopPreserving.δ (0 : Fin 2)) ≫
          eqToHom (hobj (TopPreserving.mk 2))) ⟨0, by simp⟩) :
    F = wideSubcategoryInclusion preservesTop ⋙ AugmentedSimplexCategory.inclusion := by
  let G := F.copyObj (fun X ↦ AugmentedSimplexCategory.inclusion.obj X.obj)
    (fun X ↦ eqToIso (hobj X))
  let I := AugmentedSimplexCategory.inclusion
  let H : TopPreserving ⥤ SimplexCategory := {
    obj := fun X ↦ X.obj
    map := fun f ↦ I.preimage (G.map f)
    map_id := fun X ↦ by
      apply I.map_injective
      -- G fixes objects definitionally through the nonempty inclusion.
      erw [I.map_preimage, I.map_id, G.map_id]
      rfl
    map_comp := fun f g ↦ by
      apply I.map_injective
      -- Normalize the same object wrapper for all three preimages.
      erw [I.map_preimage, I.map_comp, I.map_preimage, I.map_preimage, G.map_comp]
      rfl }
  have hH : H = wideSubcategoryInclusion preservesTop := by
    apply eq_wideSubcategoryInclusion_of_topPreserving H (fun _ ↦ rfl)
    · intro X u v huv
      apply hinj X
      apply Fin.ext
      have h' : (H.map u).toOrderHom 0 = (H.map v).toOrderHom 0 := by
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using huv
      -- Lift the preimage evaluation through the inclusion's order-map reduction.
      erw [← AugmentedSimplexCategory.toOrderHom_inclusion_map (H.map u),
        ← AugmentedSimplexCategory.toOrderHom_inclusion_map (H.map v),
        I.map_preimage, I.map_preimage] at h'
      exact congrArg Fin.val h'
    · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      -- Match H.map against G.map via inclusion.map_preimage before applying hmono.
      change (I.preimage (G.map (TopPreserving.δ (1 : Fin 2)))).toOrderHom 0 ≤
        (I.preimage (G.map (TopPreserving.δ (0 : Fin 2)))).toOrderHom 0
      erw [← AugmentedSimplexCategory.toOrderHom_inclusion_map,
        ← AugmentedSimplexCategory.toOrderHom_inclusion_map,
        I.map_preimage, I.map_preimage]
      exact hmono
  have hG : G = wideSubcategoryInclusion preservesTop ⋙ I := by
    refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
    apply heq_of_eq
    have h := congr_arg_heq (fun K : TopPreserving ⥤ SimplexCategory ↦ K.map f) hH
    have h' := congrArg I.map (eq_of_heq h)
    dsimp only [H] at h'
    -- Cancel `inclusion.map_preimage` across the `copyObj` wrapper.
    erw [I.map_preimage] at h'
    exact h'
  exact (Functor.ext_of_iso (F.isoCopyObj _ _) hobj (fun _ ↦ rfl)).trans hG

end CategoryTheory.Functor
