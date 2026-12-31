/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Colimits
public import TauCeti.CategoryTheory.Monoidal.Comod.Basic
public import TauCeti.CategoryTheory.Monoidal.Comon.Colimits

/-!
# Comodules over a filtered colimit of comonoids

Let `H` be a filtered colimit of comonoid objects `K j` of a monoidal category `C`, which acts on a
category `D`, where the action preserves filtered colimits in each variable. The colimit is
computed on underlying objects: the object of `C` underlying `H` is the colimit of those underlying
the `K j`. This is automatic if the diagram of underlying objects has a colimit in `C`, because the
forgetful functor from comonoids creates colimits. This file descends comodules over `H`, and
morphisms between them, to a finite stage:

* every comodule over `H` whose underlying object is finitely presentable is the corestriction of a
  comodule over some `K j` (`CategoryTheory.Limits.IsColimit.exists_essImage_corestrict`);
* if `M` and `N` are comodules over the same `K j`, and the underlying object of `M` is finitely
  presentable, then every morphism between their corestrictions to `H` is a morphism between their
  corestrictions to some later `K k` (`CategoryTheory.Limits.IsColimit.exists_hom_corestrict`).

For comodules over a coalgebra which is the union of finite-dimensional subcoalgebras, this is the
statement that a finite-dimensional comodule is a comodule over one of them. It is the descent step
in the reconstruction of a category from the comodules over its finite pieces.
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory ComonObj
open scoped MonoidalLeftAction

namespace TauCeti.Comod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D]

variable {J : Type w} [SmallCategory J] {K : J ⥤ Comon C} {c : Cocone K}
  (hc : IsColimit ((Comon.forget C).mapCocone c)) {j : J}

section

variable [IsFiltered J] {X : D} [IsFinitelyPresentable.{w} X]

include hc

variable {M N : Comod D (K.obj j).X}

/-- Let `H` be the colimit, computed on underlying objects, of a filtered diagram of comonoids `K`
of shape `J`, and let `M` and `N` be comodules over `K j`, where the underlying object of `M` is
finitely presentable and `- ⊙ₗ N.X` preserves colimits of shape `J`. Every morphism between their
corestrictions to `H` is a morphism between their corestrictions to some later `K k`. -/
theorem _root_.CategoryTheory.Limits.IsColimit.exists_hom_corestrict
    [IsFinitelyPresentable.{w} M.X]
    [PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C N.X)]
    (f : (corestrict (c.ι.app j).hom).obj M ⟶ (corestrict (c.ι.app j).hom).obj N) :
    ∃ (k : J) (u : j ⟶ k)
      (g : (corestrict (K.map u).hom).obj M ⟶ (corestrict (K.map u).hom).obj N),
      g.hom = f.hom := by
  let φ : M.X ⟶ N.X := f.hom
  have hφ : φ ≫ N.coact ≫ (c.ι.app j).hom ⊵ₗ N.X =
      (M.coact ≫ (c.ι.app j).hom ⊵ₗ M.X) ≫ c.pt.X ⊴ₗ φ := by
    have h := f.hom_coact
    rw [corestrict_obj_coact, corestrict_obj_coact] at h
    -- Corestriction does not change the underlying objects, by `corestrict_obj_X`.
    exact h
  have h : (φ ≫ N.coact) ≫ (c.ι.app j).hom ⊵ₗ N.X =
      (M.coact ≫ (K.obj j).X ⊴ₗ φ) ≫ (c.ι.app j).hom ⊵ₗ N.X := by
    simpa [MonoidalLeftAction.action_exchange] using hφ
  -- The diagram `K ⋙ Comon.forget C` consists of the `(K.obj j).X` and the `(K.map u).hom`.
  obtain ⟨k, u, hu⟩ : ∃ (k : J) (u : j ⟶ k), (φ ≫ N.coact) ≫ (K.map u).hom ⊵ₗ N.X =
      (M.coact ≫ (K.obj j).X ⊴ₗ φ) ≫ (K.map u).hom ⊵ₗ N.X :=
    hc.exists_comp_actionHomLeft_eq _ _ h
  refine ⟨k, u, { hom := φ, hom_coact := ?_ }, rfl⟩
  rw [corestrict_obj_coact, corestrict_obj_coact]
  -- Corestriction does not change the underlying objects, by `corestrict_obj_X`.
  change φ ≫ N.coact ≫ (K.map u).hom ⊵ₗ N.X = (M.coact ≫ (K.map u).hom ⊵ₗ M.X) ≫ (K.obj k).X ⊴ₗ φ
  simpa [MonoidalLeftAction.action_exchange] using hu

/-- Let `H` be the colimit, computed on underlying objects, of a filtered diagram of comonoids `K`
of shape `J`, where the action preserves colimits of shape `J` in each variable. Every comodule over
`H` whose underlying object is finitely presentable is the corestriction of a comodule over some
`K j`. -/
theorem _root_.CategoryTheory.Limits.IsColimit.exists_essImage_corestrict
    [∀ X : D, PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C X)]
    [∀ X : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft D X)] (M : Comod D c.pt.X)
    [IsFinitelyPresentable.{w} M.X] :
    ∃ j, (corestrict (D := D) (c.ι.app j).hom).essImage M := by
  -- The coaction factors through some `K i`, as a morphism `a` which is automatically counital.
  obtain ⟨i, a, ha⟩ : ∃ (i : J) (a : M.X ⟶ (K.obj i).X ⊙ₗ M.X),
      a ≫ (c.ι.app i).hom ⊵ₗ M.X = M.coact :=
    IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitOfPreserves (MonoidalLeftAction.actionRight C M.X) hc) M.coact
  -- Both sides of the coassociativity law are natural in the comonoid.
  have key {L : C} [ComonObj L] (f : (K.obj i).X ⟶ L) [IsComonHom f] :
      (a ≫ Δ ⊵ₗ M.X ≫ (αₗ _ _ M.X).hom) ≫ f ⊵ₗ _ ≫ L ⊴ₗ f ⊵ₗ M.X =
          (a ≫ (K.obj i).X ⊴ₗ a) ≫ f ⊵ₗ _ ≫ L ⊴ₗ f ⊵ₗ M.X ↔
        (a ≫ f ⊵ₗ M.X) ≫ Δ ⊵ₗ M.X ≫ (αₗ _ _ M.X).hom =
          (a ≫ f ⊵ₗ M.X) ≫ L ⊴ₗ (a ≫ f ⊵ₗ M.X) := by
    simp only [Category.assoc, IsComonHom.hom_comul_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.action_exchange_assoc]
  -- So `a` is coassociative after passing to some later `K k`, because `M` is. The diagram
  -- `K ⋙ Comon.forget C` consists of the `(K.obj j).X` and the `(K.map u).hom`.
  obtain ⟨k, u, hu⟩ : ∃ (k : J) (u : i ⟶ k),
      (a ≫ Δ ⊵ₗ M.X ≫ (αₗ _ _ M.X).hom) ≫ (K.map u).hom ⊵ₗ _ ≫
          (K.obj k).X ⊴ₗ (K.map u).hom ⊵ₗ M.X =
        (a ≫ (K.obj i).X ⊴ₗ a) ≫ (K.map u).hom ⊵ₗ _ ≫ (K.obj k).X ⊴ₗ (K.map u).hom ⊵ₗ M.X :=
    hc.exists_comp_actionHomLeft_actionHomRight_eq _ _ <| (key (c.ι.app i).hom).2 <| by simp [ha]
  rw [key] at hu
  let N : Comod D (K.obj k).X :=
    { X := M.X
      coact := a ≫ (K.map u).hom ⊵ₗ M.X
      coact_counit := by
        rw [← M.coact_counit, ← ha]
        simp only [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft, IsComonHom.hom_counit]
      coact_comul := by
        rw [← cancel_mono (αₗ _ _ M.X).hom]
        simpa using hu }
  refine ⟨k, N, ⟨isoMk (M := (corestrict (c.ι.app k).hom).obj N) (N := M) (Iso.refl M.X) ?_⟩⟩
  -- Write out the corestricted coaction. After rewriting with `corestrict_obj_coact`, the source of
  -- `𝟙 M.X` would still be the underlying object of a corestriction, and `Category.id_comp` and
  -- `actionHomRight_id` would not apply.
  change 𝟙 M.X ≫ M.coact = ((a ≫ (K.map u).hom ⊵ₗ M.X) ≫ (c.ι.app k).hom ⊵ₗ M.X) ≫ _ ⊴ₗ 𝟙 M.X
  rw [← ha]
  simp only [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft, c.map_hom_comp_ι_app_hom,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id]

end

end TauCeti.Comod
