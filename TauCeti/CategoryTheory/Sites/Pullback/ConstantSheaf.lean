/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Sheaf pullback of constant sheaves along a composite

Let `u : (C, J) ⥤ (D, K)`, `v : (D, K) ⥤ (E, L)` and `uv : (C, J) ⥤ (E, L)` be continuous
functors with `e : u ⋙ v ≅ uv`. The comparisons `sheafPullbackConstantSheafHom` of the pullback
of a constant sheaf with the constant sheaf are compatible with the composition isomorphism
`sheafPullbackComp' e : u^* ⋙ v^* ≅ uv^*`: the comparison for `uv`, after `sheafPullbackComp' e`,
is `v^*` of the comparison for `u` followed by the comparison for `v`
(`CategoryTheory.Functor.sheafPullbackComp'_hom_app_constantSheaf`).

The proof compares the two maps through the adjunction of sheafification and `uv^* ⊣ uv_*`: the
inverse of `sheafPullbackComp' e` is conjugate to the composition isomorphism of pushforwards,
which restricts sections along `e`, and both maps correspond to the canonical map of the constant
presheaf into its sheafification (`homEquiv_sheafPullbackConstantSheafHom_comp`,
`toSheafify_app_const_comp_map`).
-/

public section

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {u : C ⥤ D} {v : D ⥤ E} {uv : C ⥤ E} (e : u ⋙ v ≅ uv) (A : Type*) [Category* A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
  [u.IsContinuous J K] [v.IsContinuous K L] [uv.IsContinuous J L]
  [(u.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [(v.sheafPushforwardContinuous A K L).IsRightAdjoint]
  [(uv.sheafPushforwardContinuous A J L).IsRightAdjoint]
  [HasWeakSheafify J A] [HasWeakSheafify K A] [HasWeakSheafify L A]

/-- **The constant-sheaf comparisons compose.** For `e : u ⋙ v ≅ uv`, the comparison
`uv^* (X_J) ⟶ X_L` after `sheafPullbackComp' e : v^* u^* (X_J) ≅ uv^* (X_J)` is `v^*` of the
comparison `u^* (X_J) ⟶ X_K` followed by the comparison `v^* (X_K) ⟶ X_L`. -/
theorem sheafPullbackComp'_hom_app_constantSheaf (X : A) :
    (sheafPullbackComp' e A J K L).hom.app
        ((presheafToSheaf J A).obj ((Functor.const Cᵒᵖ).obj X)) ≫
        uv.sheafPullbackConstantSheafHom A J L X =
      (v.sheafPullback A K L).map (u.sheafPullbackConstantSheafHom A J K X) ≫
        v.sheafPullbackConstantSheafHom A K L X := by
  rw [← cancel_epi ((sheafPullbackComp' e A J K L).inv.app _), Iso.inv_hom_id_app_assoc]
  let adj := (sheafificationAdjunction J A).comp (uv.sheafAdjunctionContinuous A J L)
  apply (adj.homEquiv _ _).injective
  rw [← Category.comp_id (uv.sheafPullbackConstantSheafHom A J L X),
    homEquiv_sheafPullbackConstantSheafHom_comp]
  dsimp only [adj]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_unit (uv.sheafAdjunctionContinuous A J L), Functor.map_comp,
    ← Category.assoc, ← unit_conjugateEquiv
      ((u.sheafAdjunctionContinuous A J K).comp (v.sheafAdjunctionContinuous A K L)),
    conjugateEquiv_sheafPullbackComp'_inv, Category.assoc, ← NatTrans.naturality,
    ← Category.assoc]
  -- The unit of the composite adjunction is stated for `(v_* ⋙ u_*).obj`, which `rw` does not
  -- match against the iterated pushforward syntactically.
  erw [← Adjunction.homEquiv_unit]
  rw [Adjunction.comp_homEquiv]
  dsimp only [Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hu := homEquiv_sheafPullbackConstantSheafHom_comp u A J K X
    ((v.sheafAdjunctionContinuous A K L).homEquiv _ _ (v.sheafPullbackConstantSheafHom A K L X))
  have hv := homEquiv_sheafPullbackConstantSheafHom_comp v A K L X (𝟙 _)
  rw [Category.comp_id, Adjunction.comp_homEquiv] at hv
  rw [Adjunction.comp_homEquiv] at hu
  dsimp only [Equiv.trans_apply] at hu hv
  rw [hv] at hu
  -- As above, `hu` mentions the iterated pushforward only up to unfolding `Functor.comp_obj`.
  erw [hu]
  ext U
  simp only [Adjunction.homEquiv_id, sheafificationAdjunction_unit_app, whiskerLeft_app]
  refine (toSheafify_app_const_comp_map L X (e.inv.app U.unop).op).symm.trans ?_
  -- Restriction along `e` fixes the image of `X` in the constant sheaf; the composite of presheaf
  -- morphisms is again only matched up to unfolding the pushforward objects.
  erw [NatTrans.comp_app]
  congr 1
  exact (Category.id_comp _).symm

end CategoryTheory.Functor
