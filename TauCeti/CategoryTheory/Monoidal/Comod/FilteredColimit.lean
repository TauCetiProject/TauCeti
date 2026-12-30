/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Comod.Basic
public import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Comodules over a filtered colimit of comonoids

Let `H` be a filtered colimit of comonoid objects `K j` of a monoidal category `C`, which acts on a
category `D` by functors preserving filtered colimits. A comodule over `H` whose underlying object
is finitely presentable is defined at a finite stage, and so is a morphism out of it:

* every such comodule is the corestriction of a comodule over some `K j`
  (`TauCeti.Comod.exists_essImage_corestrict_of_isColimit`);
* every morphism between the corestrictions to `H` of two comodules over `K j` is a morphism between
  their corestrictions to some later `K k` (`TauCeti.Comod.exists_hom_corestrict_of_isColimit`).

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

section Coassociativity

variable {H K : C} (f : H ⟶ K) {X : D} (a : X ⟶ H ⊙ₗ X)

/-- Comultiplying and then mapping along a morphism of comonoids `f`, or in the other order. -/
private theorem comul_actionHomLeft_actionHomRight [ComonObj H] [ComonObj K] [IsComonHom f] :
    (a ≫ Δ[H] ⊵ₗ X ≫ (αₗ H H X).hom) ≫ f ⊵ₗ (H ⊙ₗ X) ≫ K ⊴ₗ (f ⊵ₗ X) =
      (a ≫ f ⊵ₗ X) ≫ Δ[K] ⊵ₗ X ≫ (αₗ K K X).hom := by
  have h : Δ[H] ⊵ₗ X ≫ (f ⊗ₘ f) ⊵ₗ X = f ⊵ₗ X ≫ Δ[K] ⊵ₗ X := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
      IsComonHom.hom_comul]
  rw [Category.assoc a (f ⊵ₗ X), ← reassoc_of% h, tensorHom_def]
  simp

/-- Applying a coaction twice and then mapping along `f`, or in the other order. -/
private theorem actionHomRight_actionHomLeft_actionHomRight :
    (a ≫ H ⊴ₗ a) ≫ f ⊵ₗ (H ⊙ₗ X) ≫ K ⊴ₗ (f ⊵ₗ X) =
      (a ≫ f ⊵ₗ X) ≫ K ⊴ₗ (a ≫ f ⊵ₗ X) := by
  rw [Category.assoc, Category.assoc, MonoidalLeftAction.action_exchange_assoc,
    MonoidalLeftAction.actionHomRight_comp]

end Coassociativity

variable {J : Type w} [SmallCategory J] {K : J ⥤ Comon C} {c : Cocone K}
  (hc : IsColimit ((Comon.forget C).mapCocone c)) {j : J}

/-- A coprojection of a cocone of comonoids, with the underlying object of `c.pt` as its target. -/
private abbrev coproj (c : Cocone K) (j : J) : (K.obj j).X ⟶ c.pt.X :=
  (c.ι.app j).hom

/-- The coprojections of a cocone of comonoids are compatible with the transition morphisms. -/
private theorem map_coproj {i j : J} (u : i ⟶ j) : (K.map u).hom ≫ coproj c j = coproj c i :=
  congr($(c.w u).hom)

section

variable [IsFiltered J] {X : D} [IsFinitelyPresentable.{w} X]

include hc

omit [MonoidalLeftAction C D] in
/-- Let `G : C ⥤ D` preserve the colimit of the `K j`. Two morphisms `X ⟶ G (K j)` which agree over
the colimit agree at a finite stage. -/
private theorem exists_comp_map_eq (G : C ⥤ D) [PreservesColimitsOfShape J G]
    (f g : X ⟶ G.obj (K.obj j).X) (h : f ≫ G.map (coproj c j) = g ≫ G.map (coproj c j)) :
    ∃ (k : J) (u : j ⟶ k), f ≫ G.map (K.map u).hom = g ≫ G.map (K.map u).hom :=
  have := (isCardinalFiltered_aleph0_iff.{w} J).2 inferInstance
  IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{w} (isColimitOfPreserves G hc)
    f g h

variable {Y : D}

/-- Two morphisms `X ⟶ K j ⊙ₗ Y` which agree over the colimit agree at a finite stage. -/
private theorem exists_comp_actionHomLeft_eq
    [PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C Y)] (f g : X ⟶ (K.obj j).X ⊙ₗ Y)
    (h : f ≫ coproj c j ⊵ₗ Y = g ≫ coproj c j ⊵ₗ Y) :
    ∃ (k : J) (u : j ⟶ k), f ≫ (K.map u).hom ⊵ₗ Y = g ≫ (K.map u).hom ⊵ₗ Y :=
  exists_comp_map_eq hc (MonoidalLeftAction.actionRight C Y) f g h

/-- Two morphisms `X ⟶ A ⊙ₗ K j ⊙ₗ Y` which agree over the colimit agree at a finite stage. -/
private theorem exists_comp_actionHomRight_actionHomLeft_eq {A : C}
    [PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C Y)]
    [PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft D A)]
    (f g : X ⟶ A ⊙ₗ (K.obj j).X ⊙ₗ Y)
    (h : f ≫ A ⊴ₗ (coproj c j ⊵ₗ Y) = g ≫ A ⊴ₗ (coproj c j ⊵ₗ Y)) :
    ∃ (k : J) (u : j ⟶ k), f ≫ A ⊴ₗ ((K.map u).hom ⊵ₗ Y) = g ≫ A ⊴ₗ ((K.map u).hom ⊵ₗ Y) :=
  exists_comp_map_eq hc
    (MonoidalLeftAction.actionRight C Y ⋙ MonoidalLeftAction.actionLeft D A) f g h

/-- Two morphisms `X ⟶ K j ⊙ₗ K j ⊙ₗ Y` which agree over the colimit agree at a finite stage. -/
private theorem exists_comp_actionHomLeft_actionHomRight_eq
    [∀ X : D, PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C X)]
    [∀ X : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft D X)]
    (f g : X ⟶ (K.obj j).X ⊙ₗ (K.obj j).X ⊙ₗ Y)
    (h : f ≫ coproj c j ⊵ₗ _ ≫ c.pt.X ⊴ₗ (coproj c j ⊵ₗ Y) =
      g ≫ coproj c j ⊵ₗ _ ≫ c.pt.X ⊴ₗ (coproj c j ⊵ₗ Y)) :
    ∃ (k : J) (u : j ⟶ k),
      f ≫ (K.map u).hom ⊵ₗ _ ≫ (K.obj k).X ⊴ₗ ((K.map u).hom ⊵ₗ Y) =
        g ≫ (K.map u).hom ⊵ₗ _ ≫ (K.obj k).X ⊴ₗ ((K.map u).hom ⊵ₗ Y) := by
  -- First pass to a finite stage in the left factor, then in the right factor.
  obtain ⟨k, u, hu⟩ := exists_comp_actionHomLeft_eq hc
    (f ≫ (K.obj j).X ⊴ₗ (coproj c j ⊵ₗ Y)) (g ≫ (K.obj j).X ⊴ₗ (coproj c j ⊵ₗ Y)) (by
      rwa [Category.assoc, Category.assoc, MonoidalLeftAction.action_exchange])
  obtain ⟨l, v, hv⟩ := exists_comp_actionHomRight_actionHomLeft_eq hc
    (f ≫ (K.map u).hom ⊵ₗ _) (g ≫ (K.map u).hom ⊵ₗ _) (by
      rwa [Category.assoc, Category.assoc, MonoidalLeftAction.action_exchange,
        ← Category.assoc, ← Category.assoc] at hu)
  -- Then compare the two stages.
  obtain ⟨m, a, b, hab⟩ := IsFiltered.span u v
  have key (f : X ⟶ (K.obj j).X ⊙ₗ (K.obj j).X ⊙ₗ Y) :
      f ≫ (K.map (u ≫ a)).hom ⊵ₗ _ ≫ (K.obj m).X ⊴ₗ ((K.map (v ≫ b)).hom ⊵ₗ Y) =
        ((f ≫ (K.map u).hom ⊵ₗ _) ≫ (K.obj k).X ⊴ₗ ((K.map v).hom ⊵ₗ Y)) ≫
          (K.map a).hom ⊵ₗ _ ≫ (K.obj m).X ⊴ₗ ((K.map b).hom ⊵ₗ Y) := by
    simp only [K.map_comp, Comon.comp_hom', MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      MonoidalLeftAction.action_exchange_assoc]
  rw [← hab] at key
  exact ⟨m, u ≫ a, by rw [key, key, hv]⟩

variable {M N : Comod D (K.obj j).X}

/-- Let `H` be the colimit of a filtered diagram of comonoids `K`, and let `M` and `N` be comodules
over `K j`, with `M` finitely presentable. Every morphism between their corestrictions to `H` is a
morphism between their corestrictions to some later `K k`. -/
theorem exists_hom_corestrict_of_isColimit [IsFinitelyPresentable.{w} M.X]
    [PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C N.X)]
    (f : (corestrict (c.ι.app j).hom).obj M ⟶ (corestrict (c.ι.app j).hom).obj N) :
    ∃ (k : J) (u : j ⟶ k)
      (g : (corestrict (K.map u).hom).obj M ⟶ (corestrict (K.map u).hom).obj N),
      g.hom = f.hom := by
  let φ : M.X ⟶ N.X := f.hom
  have hφ : φ ≫ N.coact ≫ coproj c j ⊵ₗ N.X = (M.coact ≫ coproj c j ⊵ₗ M.X) ≫ c.pt.X ⊴ₗ φ := by
    have h := f.hom_coact
    rw [corestrict_obj_coact, corestrict_obj_coact] at h
    -- Corestriction does not change the underlying objects, by `corestrict_obj_X`.
    exact h
  obtain ⟨k, u, hu⟩ : ∃ (k : J) (u : j ⟶ k), (φ ≫ N.coact) ≫ (K.map u).hom ⊵ₗ N.X =
      (M.coact ≫ (K.obj j).X ⊴ₗ φ) ≫ (K.map u).hom ⊵ₗ N.X :=
    exists_comp_actionHomLeft_eq hc _ _ <| by
      rw [Category.assoc, Category.assoc, hφ, Category.assoc, MonoidalLeftAction.action_exchange]
  refine ⟨k, u, { hom := φ, hom_coact := ?_ }, rfl⟩
  -- Write out the corestricted coactions.
  change φ ≫ N.coact ≫ (K.map u).hom ⊵ₗ N.X = (M.coact ≫ (K.map u).hom ⊵ₗ M.X) ≫ _ ⊴ₗ φ
  rw [← Category.assoc, hu, Category.assoc, Category.assoc, MonoidalLeftAction.action_exchange]

/-- Let `H` be the colimit of a filtered diagram of comonoids `K`. Every comodule over `H` whose
underlying object is finitely presentable is the corestriction of a comodule over some `K j`. -/
theorem exists_essImage_corestrict_of_isColimit
    [∀ X : D, PreservesColimitsOfShape J (MonoidalLeftAction.actionRight C X)]
    [∀ X : C, PreservesColimitsOfShape J (MonoidalLeftAction.actionLeft D X)] (M : Comod D c.pt.X)
    [IsFinitelyPresentable.{w} M.X] :
    ∃ j, (corestrict (D := D) (c.ι.app j).hom).essImage M := by
  -- The coaction factors through some `K i`, as a morphism `a` which is automatically counital.
  obtain ⟨i, a, ha⟩ : ∃ (i : J) (a : M.X ⟶ (K.obj i).X ⊙ₗ M.X),
      a ≫ coproj c i ⊵ₗ M.X = M.coact :=
    IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitOfPreserves (MonoidalLeftAction.actionRight C M.X) hc) M.coact
  -- It is coassociative after passing to some later `K k`.
  obtain ⟨k, u, hu⟩ := exists_comp_actionHomLeft_actionHomRight_eq hc
    (a ≫ Δ ⊵ₗ M.X ≫ (αₗ _ _ M.X).hom) (a ≫ (K.obj i).X ⊴ₗ a) <| by
      rw [comul_actionHomLeft_actionHomRight, actionHomRight_actionHomLeft_actionHomRight, ha,
        coact_comul_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [comul_actionHomLeft_actionHomRight, actionHomRight_actionHomLeft_actionHomRight] at hu
  let N : Comod D (K.obj k).X :=
    { X := M.X
      coact := a ≫ (K.map u).hom ⊵ₗ M.X
      coact_counit := by
        rw [← M.coact_counit, ← ha, Category.assoc, Category.assoc,
          ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
          IsComonHom.hom_counit, IsComonHom.hom_counit]
      coact_comul := by
        rw [← Category.assoc _ _ (αₗ _ _ _).inv, Iso.eq_comp_inv, Category.assoc, hu] }
  refine ⟨k, N, ⟨isoMk (M := (corestrict (c.ι.app k).hom).obj N) (N := M) (Iso.refl M.X) ?_⟩⟩
  -- Write out the corestricted coaction.
  change 𝟙 M.X ≫ M.coact = ((a ≫ (K.map u).hom ⊵ₗ M.X) ≫ coproj c k ⊵ₗ M.X) ≫ _ ⊴ₗ 𝟙 M.X
  rw [MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.id_comp, Category.assoc,
    ← MonoidalLeftAction.comp_actionHomLeft, map_coproj, ha]

end

end TauCeti.Comod
