/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplexCategory.Faithful
public import Mathlib.Order.Preorder.Finite

/-!
# Rigidity of simplex endofunctors

An endofunctor of the simplex category which fixes objects and the two vertices
of the interval is the identity. Its action on vertices is an increasing
permutation of each finite ordinal, hence the identity. The same result holds
for augmented simplices, including the empty ordinal.

This identifies concrete inverse functors from their object convention and their
action on the two interval vertices.
-/

public section

open CategoryTheory Simplicial SimplexCategory

namespace CategoryTheory.Functor

/-- An object-preserving simplex endofunctor fixing the two interval vertices
fixes every vertex. Equality transports account for its object equations. -/
private theorem map_const_eq_of_obj_eq (F : SimplexCategory ⥤ SimplexCategory)
    (hobj : ∀ X, F.obj X = X)
    (hzero : eqToHom (hobj _).symm ≫ F.map (δ (0 : Fin 2)) ≫ eqToHom (hobj _) = δ 0)
    (hone : eqToHom (hobj _).symm ≫ F.map (δ (1 : Fin 2)) ≫ eqToHom (hobj _) = δ 1)
    (X : SimplexCategory) (i : Fin (X.len + 1)) :
    eqToHom (hobj _).symm ≫ F.map (SimplexCategory.const ⦋0⦌ X i) ≫ eqToHom (hobj _) =
      SimplexCategory.const ⦋0⦌ X i := by
  -- copyObj deliberately fixes objects definitionally; its map is the conjugate
  -- eqToHom (hobj _).symm ≫ F.map f ≫ eqToHom (hobj _).
  let G := F.copyObj id (fun X ↦ eqToIso (hobj X))
  have hz : G.map (δ (0 : Fin 2)) = δ 0 := hzero
  have ho : G.map (δ (1 : Fin 2)) = δ 1 := hone
  have : G.Faithful := (faithful_iff_map_δ_zero_ne_map_δ_one G).2 (by
    rw [hz, ho]
    exact (by decide : δ (0 : Fin 2) ≠ δ (1 : Fin 2)))
  let v : Fin (X.len + 1) → Fin (X.len + 1) :=
    fun j ↦ (G.map (SimplexCategory.const ⦋0⦌ X j)).toOrderHom 0
  have hv : Function.Injective v := by
    intro j k h
    have heq := G.map_injective (SimplexCategory.Hom.ext_zero_left _ _ h)
    exact congrArg (fun f : ⦋0⦌ ⟶ X ↦ f.toOrderHom 0) heq
  have hm : Monotone v := by
    intro j k hjk
    let e : ⦋1⦌ ⟶ X := Hom.mk (mkOfLe j k hjk).toOrderHom
    have hj : δ (1 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ X j := by
      apply Hom.ext_zero_left
      rfl
    have hk : δ (0 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ X k := by
      apply Hom.ext_zero_left
      rfl
    have h0 := congrArg (fun f ↦ f.toOrderHom 0) (G.map_comp (δ (1 : Fin 2)) e)
    have h1 := congrArg (fun f ↦ f.toOrderHom 0) (G.map_comp (δ (0 : Fin 2)) e)
    rw [hj, ho] at h0
    rw [hk, hz] at h1
    exact h0.trans_le (((G.map e).toOrderHom.monotone
      (by decide : (0 : Fin 2) ≤ 1)).trans_eq h1.symm)
  have hid := OrderHom.eq_id_of_injective (OrderHom.mk v hm) hv
  -- The conclusion is G.map of this vertex, unfolded to the conjugate above.
  exact Hom.ext_zero_left _ _ (congrArg (fun f : Fin (X.len + 1) →o Fin (X.len + 1) ↦ f i) hid)

/-- An endofunctor of the simplex category fixing objects and both vertices of
the interval is the identity functor. -/
theorem eq_id_of_obj_eq_of_map_δ (F : SimplexCategory ⥤ SimplexCategory)
    (hobj : ∀ X, F.obj X = X)
    (hzero : eqToHom (hobj _).symm ≫ F.map (δ (0 : Fin 2)) ≫ eqToHom (hobj _) = δ 0)
    (hone : eqToHom (hobj _).symm ≫ F.map (δ (1 : Fin 2)) ≫ eqToHom (hobj _) = δ 1) :
    F = 𝟭 SimplexCategory := by
  -- copyObj deliberately fixes objects definitionally; its map is the conjugate
  -- eqToHom (hobj _).symm ≫ F.map f ≫ eqToHom (hobj _).
  let G := F.copyObj id (fun X ↦ eqToIso (hobj X))
  -- This is the conjugated-map formula for copyObj, not an extra transport law.
  have hc (X : SimplexCategory) (i : Fin (X.len + 1)) :
      G.map (SimplexCategory.const ⦋0⦌ X i) = SimplexCategory.const ⦋0⦌ X i :=
    F.map_const_eq_of_obj_eq hobj hzero hone X i
  have hG : G = 𝟭 SimplexCategory := by
    refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
    apply heq_of_eq
    apply Hom.ext
    apply DFunLike.ext
    intro i
    have h := G.map_comp (SimplexCategory.const ⦋0⦌ X i) f
    -- G has the identity object map by construction. Extended rewriting
    -- matches its vertices through the local object-copy wrapper.
    erw [SimplexCategory.const_comp, hc, hc, SimplexCategory.const_comp] at h
    exact (congrArg (fun k ↦ k.toOrderHom 0) h).symm
  -- isoCopyObj has eqToIso components, so ext_of_iso identifies F with G.
  exact (Functor.ext_of_iso (F.isoCopyObj _ _) hobj (fun _ ↦ rfl)).trans hG

/-- An augmented simplex endofunctor fixing objects and the two nonempty
interval vertices is the identity, including on maps from the empty ordinal. -/
theorem eq_id_of_obj_eq_of_map_augmented_δ
    (F : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory)
    (hobj : ∀ X, F.obj X = X)
    (hzero : eqToHom (hobj _).symm ≫
      F.map (AugmentedSimplexCategory.inclusion.map (δ (0 : Fin 2))) ≫
        eqToHom (hobj _) = AugmentedSimplexCategory.inclusion.map (δ 0))
    (hone : eqToHom (hobj _).symm ≫
      F.map (AugmentedSimplexCategory.inclusion.map (δ (1 : Fin 2))) ≫
        eqToHom (hobj _) = AugmentedSimplexCategory.inclusion.map (δ 1)) :
    F = 𝟭 AugmentedSimplexCategory := by
  -- copyObj deliberately fixes objects definitionally; its map is the conjugate
  -- eqToHom (hobj _).symm ≫ F.map f ≫ eqToHom (hobj _).
  let G := F.copyObj id (fun X ↦ eqToIso (hobj X))
  let I := AugmentedSimplexCategory.inclusion
  let H : SimplexCategory ⥤ SimplexCategory := {
    obj := id
    map := fun f ↦ I.preimage (G.map (I.map f))
    map_id := fun X ↦ by
      apply I.map_injective
      -- G fixes objects definitionally, behind its copyObj wrapper.
      erw [I.map_preimage, I.map_id, G.map_id]
      rfl
    map_comp := fun f g ↦ by
      apply I.map_injective
      -- Normalize the same object wrapper for all three preimages.
      erw [I.map_preimage, I.map_comp, I.map_comp, I.map_preimage,
        I.map_preimage, G.map_comp]
      rfl }
  have hH : H = 𝟭 SimplexCategory := by
    apply H.eq_id_of_obj_eq_of_map_δ (fun _ ↦ rfl)
    all_goals
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply I.map_injective
      dsimp only [H]
      -- The lifted map has the inclusion's object boundaries after normalization.
      erw [I.map_preimage]
    -- After map_preimage, these are precisely the conjugated maps defining G.
    · exact hzero
    · exact hone
  have hG : G = 𝟭 AugmentedSimplexCategory := by
    refine Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
    apply heq_of_eq
    cases X with
    | star => exact WithInitial.starInitial.hom_ext _ _
    | of X =>
      cases Y with
      | star => exact (f : PEmpty).elim
      | of Y =>
        have h := congr_arg_heq
          (fun K : SimplexCategory ⥤ SimplexCategory ↦ K.map (I.preimage f)) hH
        have h' := congrArg I.map (eq_of_heq h)
        dsimp only [H] at h'
        erw [I.map_preimage, I.map_preimage] at h'
        exact h'
  -- isoCopyObj has eqToIso components, so ext_of_iso identifies F with G.
  exact (Functor.ext_of_iso (F.isoCopyObj _ _) hobj (fun _ ↦ rfl)).trans hG

end CategoryTheory.Functor
