/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Basic

/-!
# The regular module is a unit for the relative tensor product

A monoidal category `C` is a right and a left module category over itself, by the tensor product.
For a left `C`-module category `N`, the action functor `C × N ⥤ N`, `(c, n) ↦ c ⊙ₗ n`, is
`C`-balanced by the associators `(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ c' ⊙ₗ n` of the action
(`TauCeti.ModuleBalancedFunctor.leftAction`). This balanced functor exhibits `N` as the relative
tensor product `C ⊠_C N`: precomposition with it is an equivalence
`TauCeti.ModuleBalancedFunctor.leftActionEquivalence : (N ⥤ Q) ≌ ModuleBalancedFunctor C C N Q`
for every category `Q`. Its inverse restricts a balanced functor `F` along `n ↦ (𝟙_ C, n)`, and
`F` is recovered from this restriction through the balancing `F (𝟙_ C ⊗ c, n) ≅ F (𝟙_ C, c ⊙ₗ n)`
and the left unitor of `c` (`TauCeti.ModuleBalancedFunctor.leftActionCompIso`).

Symmetrically, for a right `C`-module category `M` the action functor `M × C ⥤ M` is balanced by
the inverse associators of the action (`TauCeti.ModuleBalancedFunctor.rightAction`), and it
exhibits `M` as `M ⊠_C C` (`TauCeti.ModuleBalancedFunctor.rightActionEquivalence`).

These are the unit equivalences `C ⊠_C N ≃ N` and `M ⊠_C C ≃ M` of the relative tensor product of
module categories, here for all functors and with no linearity, exactness or finiteness assumed.

## References

* [C. L. Douglas, C. Schommer-Pries, N. Snyder, *The balanced tensor product of module
  categories*](https://arxiv.org/abs/1406.4204), §3.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Prod MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace ModuleBalancedFunctor

variable (C : Type*) [Category* C] [MonoidalCategory C]

section Left

variable (N : Type*) [Category* N] [MonoidalLeftAction C N]

/-- The action functor `C × N ⥤ N` of a left `C`-module category `N`, balanced for the right
action of `C` on itself by the associators `(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ c' ⊙ₗ n` of the action. -/
@[expose, reducible, simps toFunctor_obj toFunctor_map balancing]
def leftAction : ModuleBalancedFunctor C C N N where
  toFunctor :=
    { obj p := p.1 ⊙ₗ p.2
      map f := f.1 ⊙ₗₘ f.2 }
  balancing c c' n := αₗ c c' n
  balancing_naturality f g h := actionAssocIso_hom_naturality f g h
  balancing_tensor c c' c'' n := by
    simp [MonoidalLeftAction.actionHom_def, ← MonoidalLeftAction.associator_actionHom]
  balancing_unit c n := by
    simp [MonoidalLeftAction.actionHom_def]

variable {C N} {Q : Type*} [Category* Q]

private lemma leftActionCompIso_naturality (F : ModuleBalancedFunctor C C N Q) {c c' : C} {n n' : N}
    (g : c ⟶ c') (h : n ⟶ n') :
    F.toFunctor.map (𝟙 (𝟙_ C) ×ₘ (g ⊙ₗₘ h)) ≫ (F.balancing (𝟙_ C) c' n').inv ≫
        F.toFunctor.map ((λ_ c').hom ×ₘ 𝟙 n') =
      ((F.balancing (𝟙_ C) c n).inv ≫ F.toFunctor.map ((λ_ c).hom ×ₘ 𝟙 n)) ≫
        F.toFunctor.map (g ×ₘ h) := by
  rw [balancing_inv_naturality_assoc, Category.assoc, ← F.toFunctor.map_comp,
    ← F.toFunctor.map_comp]
  simp

private lemma leftActionCompIso_comm (F : ModuleBalancedFunctor C C N Q) (c c' : C) (n : N) :
    ((F.balancing (𝟙_ C) (c ⊗ c') n).inv ≫ F.toFunctor.map ((λ_ (c ⊗ c')).hom ×ₘ 𝟙 n)) ≫
        (F.balancing c c' n).hom =
      F.toFunctor.map (𝟙 (𝟙_ C) ×ₘ (αₗ c c' n).hom) ≫ (F.balancing (𝟙_ C) c (c' ⊙ₗ n)).inv ≫
        F.toFunctor.map ((λ_ c).hom ×ₘ 𝟙 (c' ⊙ₗ n)) := by
  rw [Category.assoc, Iso.inv_comp_eq, ← F.balancing_tensor_assoc, Iso.hom_inv_id_assoc,
    ← F.balancing_naturality_left, ← F.toFunctor.map_comp_assoc]
  simp

variable (Q) in
/-- A balanced functor `F : C × N ⥤ Q` is isomorphic to the action functor followed by the
restriction of `F` along `n ↦ (𝟙_ C, n)`. The component at `(c, n)` is the inverse balancing
`F (𝟙_ C, c ⊙ₗ n) ≅ F (𝟙_ C ⊗ c, n)` followed by the left unitor of `c`. -/
def leftActionCompIso (F : ModuleBalancedFunctor C C N Q) :
    (leftAction C N).comp (Prod.sectR (𝟙_ C) N ⋙ F.toFunctor) ≅ F :=
  isoMk
    (NatIso.ofComponents
      (fun p ↦ (F.balancing (𝟙_ C) p.1 p.2).symm ≪≫
        F.toFunctor.mapIso (Iso.prod (λ_ p.1) (Iso.refl p.2)))
      fun f ↦ by simpa using leftActionCompIso_naturality F f.1 f.2)
    fun c c' n ↦ by simpa using leftActionCompIso_comm F c c' n

@[simp]
theorem leftActionCompIso_hom_hom_app (F : ModuleBalancedFunctor C C N Q) (c : C) (n : N) :
    (leftActionCompIso Q F).hom.hom.app (c, n) =
      (F.balancing (𝟙_ C) c n).inv ≫ F.toFunctor.map ((λ_ c).hom ×ₘ 𝟙 n) := by
  simp [leftActionCompIso]

@[simp]
theorem leftActionCompIso_inv_hom_app (F : ModuleBalancedFunctor C C N Q) (c : C) (n : N) :
    (leftActionCompIso Q F).inv.hom.app (c, n) =
      F.toFunctor.map ((λ_ c).inv ×ₘ 𝟙 n) ≫ (F.balancing (𝟙_ C) c n).hom := by
  simp [leftActionCompIso]

variable (C N Q) in
/-- The action functor `C × N ⥤ N` exhibits `N` as the relative tensor product `C ⊠_C N`:
precomposition with `TauCeti.ModuleBalancedFunctor.leftAction C N` is an equivalence between
functors `N ⥤ Q` and `C`-balanced functors `C × N ⥤ Q`. The inverse restricts a balanced functor
along `n ↦ (𝟙_ C, n)`. -/
@[expose, simps functor inverse]
def leftActionEquivalence : (N ⥤ Q) ≌ ModuleBalancedFunctor C C N Q where
  functor := (leftAction C N).precompose Q
  inverse := forget C C N Q ⋙ (Functor.whiskeringLeft N (C × N) Q).obj (Prod.sectR (𝟙_ C) N)
  unitIso := NatIso.ofComponents
    (fun G ↦ NatIso.ofComponents (fun n ↦ G.mapIso (λₗ n).symm) fun f ↦ by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.mapIso_hom, Iso.symm_hom, forget_obj,
        precompose_obj, Functor.whiskeringLeft_obj_obj, Functor.comp_map, sectR_obj, sectR_map,
        MonoidalLeftAction.id_actionHom, ← G.map_comp,
        MonoidalLeftAction.actionUnitIso_inv_naturality])
    fun τ ↦ by ext; simp
  counitIso := NatIso.ofComponents (leftActionCompIso Q) fun τ ↦ by
    ext ⟨c, n⟩
    simp
  functor_unitIso_comp G := by
    ext ⟨c, n⟩
    simp

@[simp]
theorem leftActionEquivalence_unitIso_hom_app_app (G : N ⥤ Q) (n : N) :
    ((leftActionEquivalence C N Q).unitIso.hom.app G).app n = G.map (λₗ n).inv := (rfl)

@[simp]
theorem leftActionEquivalence_unitIso_inv_app_app (G : N ⥤ Q) (n : N) :
    ((leftActionEquivalence C N Q).unitIso.inv.app G).app n = G.map (λₗ n).hom := (rfl)

@[simp]
theorem leftActionEquivalence_counitIso_hom_app (F : ModuleBalancedFunctor C C N Q) :
    (leftActionEquivalence C N Q).counitIso.hom.app F = (leftActionCompIso Q F).hom := (rfl)

@[simp]
theorem leftActionEquivalence_counitIso_inv_app (F : ModuleBalancedFunctor C C N Q) :
    (leftActionEquivalence C N Q).counitIso.inv.app F = (leftActionCompIso Q F).inv := (rfl)

end Left

section Right

variable (M : Type*) [Category* M] [MonoidalRightAction C M]

/-- The action functor `M × C ⥤ M` of a right `C`-module category `M`, balanced for the left
action of `C` on itself by the inverse associators `(m ⊙ᵣ c) ⊙ᵣ c' ≅ m ⊙ᵣ (c ⊗ c')` of the
action. -/
@[expose, reducible, simps toFunctor_obj toFunctor_map balancing]
def rightAction : ModuleBalancedFunctor C M C M where
  toFunctor :=
    { obj p := p.1 ⊙ᵣ p.2
      map f := f.1 ⊙ᵣₘ f.2 }
  balancing m c c' := (αᵣ m c c').symm
  balancing_naturality f g h := actionAssocIso_inv_naturality f g h
  balancing_tensor m c c' c'' := by
    simp only [MonoidalRightAction.actionHom_def, selfLeftAction_actionObj,
      MonoidalRightAction.actionHomRight_id, Category.comp_id, Iso.symm_hom, actionHomLeft_tensor,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id,
      selfLeftAction_actionAssocIso]
    rw [← cancel_epi (αᵣ m (c ⊗ c') c'').hom, Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.actionHom_associator_assoc]
    simp
  balancing_unit m c := by
    simp [MonoidalRightAction.actionHom_def]

variable {C M} {Q : Type*} [Category* Q]

private lemma rightActionCompIso_naturality (F : ModuleBalancedFunctor C M C Q) {m m' : M}
    {c c' : C} (f : m ⟶ m') (g : c ⟶ c') :
    F.toFunctor.map ((f ⊙ᵣₘ g) ×ₘ 𝟙 (𝟙_ C)) ≫ (F.balancing m' c' (𝟙_ C)).hom ≫
        F.toFunctor.map (𝟙 m' ×ₘ (ρ_ c').hom) =
      ((F.balancing m c (𝟙_ C)).hom ≫ F.toFunctor.map (𝟙 m ×ₘ (ρ_ c).hom)) ≫
        F.toFunctor.map (f ×ₘ g) := by
  rw [balancing_naturality_assoc, Category.assoc, ← F.toFunctor.map_comp,
    ← F.toFunctor.map_comp]
  simp

private lemma rightActionCompIso_comm (F : ModuleBalancedFunctor C M C Q) (m : M) (c c' : C) :
    ((F.balancing (m ⊙ᵣ c) c' (𝟙_ C)).hom ≫ F.toFunctor.map (𝟙 (m ⊙ᵣ c) ×ₘ (ρ_ c').hom)) ≫
        (F.balancing m c c').hom =
      F.toFunctor.map ((αᵣ m c c').inv ×ₘ 𝟙 (𝟙_ C)) ≫ (F.balancing m (c ⊗ c') (𝟙_ C)).hom ≫
        F.toFunctor.map (𝟙 m ×ₘ (ρ_ (c ⊗ c')).hom) := by
  rw [Category.assoc, F.balancing_naturality_right, F.balancing_hom_comp_balancing_hom_assoc,
    ← F.toFunctor.map_comp]
  simp

variable (Q) in
/-- A balanced functor `F : M × C ⥤ Q` is isomorphic to the action functor followed by the
restriction of `F` along `m ↦ (m, 𝟙_ C)`. The component at `(m, c)` is the balancing
`F (m ⊙ᵣ c, 𝟙_ C) ≅ F (m, c ⊗ 𝟙_ C)` followed by the right unitor of `c`. -/
def rightActionCompIso (F : ModuleBalancedFunctor C M C Q) :
    (rightAction C M).comp (Prod.sectL M (𝟙_ C) ⋙ F.toFunctor) ≅ F :=
  isoMk
    (NatIso.ofComponents
      (fun p ↦ F.balancing p.1 p.2 (𝟙_ C) ≪≫
        F.toFunctor.mapIso (Iso.prod (Iso.refl p.1) (ρ_ p.2)))
      fun f ↦ by simpa using rightActionCompIso_naturality F f.1 f.2)
    fun m c c' ↦ by simpa using rightActionCompIso_comm F m c c'

@[simp]
theorem rightActionCompIso_hom_hom_app (F : ModuleBalancedFunctor C M C Q) (m : M) (c : C) :
    (rightActionCompIso Q F).hom.hom.app (m, c) =
      (F.balancing m c (𝟙_ C)).hom ≫ F.toFunctor.map (𝟙 m ×ₘ (ρ_ c).hom) := by
  simp [rightActionCompIso]

@[simp]
theorem rightActionCompIso_inv_hom_app (F : ModuleBalancedFunctor C M C Q) (m : M) (c : C) :
    (rightActionCompIso Q F).inv.hom.app (m, c) =
      F.toFunctor.map (𝟙 m ×ₘ (ρ_ c).inv) ≫ (F.balancing m c (𝟙_ C)).inv := by
  simp [rightActionCompIso]

variable (C M Q) in
/-- The action functor `M × C ⥤ M` exhibits `M` as the relative tensor product `M ⊠_C C`:
precomposition with `TauCeti.ModuleBalancedFunctor.rightAction C M` is an equivalence between
functors `M ⥤ Q` and `C`-balanced functors `M × C ⥤ Q`. The inverse restricts a balanced functor
along `m ↦ (m, 𝟙_ C)`. -/
@[expose, simps functor inverse]
def rightActionEquivalence : (M ⥤ Q) ≌ ModuleBalancedFunctor C M C Q where
  functor := (rightAction C M).precompose Q
  inverse := forget C M C Q ⋙ (Functor.whiskeringLeft M (M × C) Q).obj (Prod.sectL M (𝟙_ C))
  unitIso := NatIso.ofComponents
    (fun G ↦ NatIso.ofComponents (fun m ↦ G.mapIso (ρᵣ m).symm) fun f ↦ by
      simp only [Functor.id_obj, Functor.comp_obj, Functor.mapIso_hom, Iso.symm_hom, forget_obj,
        precompose_obj, Functor.whiskeringLeft_obj_obj, Functor.comp_map, sectL_obj, sectL_map,
        MonoidalRightAction.actionHom_id, ← G.map_comp,
        MonoidalRightAction.actionUnitIso_inv_naturality])
    fun τ ↦ by ext; simp
  counitIso := NatIso.ofComponents (rightActionCompIso Q) fun τ ↦ by
    ext ⟨m, c⟩
    simp
  functor_unitIso_comp G := by
    ext ⟨m, c⟩
    simp

@[simp]
theorem rightActionEquivalence_unitIso_hom_app_app (G : M ⥤ Q) (m : M) :
    ((rightActionEquivalence C M Q).unitIso.hom.app G).app m = G.map (ρᵣ m).inv := (rfl)

@[simp]
theorem rightActionEquivalence_unitIso_inv_app_app (G : M ⥤ Q) (m : M) :
    ((rightActionEquivalence C M Q).unitIso.inv.app G).app m = G.map (ρᵣ m).hom := (rfl)

@[simp]
theorem rightActionEquivalence_counitIso_hom_app (F : ModuleBalancedFunctor C M C Q) :
    (rightActionEquivalence C M Q).counitIso.hom.app F = (rightActionCompIso Q F).hom := (rfl)

@[simp]
theorem rightActionEquivalence_counitIso_inv_app (F : ModuleBalancedFunctor C M C Q) :
    (rightActionEquivalence C M Q).counitIso.inv.app F = (rightActionCompIso Q F).inv := (rfl)

end Right

end ModuleBalancedFunctor

end TauCeti
