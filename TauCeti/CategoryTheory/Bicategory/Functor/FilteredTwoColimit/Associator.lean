/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Monoidal
import Mathlib.Data.Fin.VecNotation

/-!
# The associator on a filtered 2-colimit

Let a monoidal pseudofunctor on a filtered or empty category take values in monoidal categories
with strong monoidal transition functors. This file constructs the associator of the tensor
bifunctor `TauCeti.CategoryTheory.FilteredTwoColimit.tensor` on its 2-colimit, and proves
naturality and the pentagon identity. Units are not treated here.

Two arrows from objects of the 2-colimit to the images of objects `X` and `Y` of one stage have a
tensor product `tensorToStage` with values in the image of `X ⊗ Y`. The associator is the unique
isomorphism that is compatible with the associators of all stages under these arrows.

## Main definitions

* `TauCeti.CategoryTheory.FilteredTwoColimit.tensorToStage`: the tensor product of two arrows to
  the images of objects of one stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.associator`: the associator of `tensor F`.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.associator_hom_comp_tensorToStage`: the associator is
  computed by the associator of any stage.
* `TauCeti.CategoryTheory.FilteredTwoColimit.associator_naturality`: naturality in three objects.
* `TauCeti.CategoryTheory.FilteredTwoColimit.pentagon`: the pentagon identity.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory IsFiltered
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  [IsFilteredOrEmpty J] {i j k : J}

/-- The associators of two stages are compatible with the tensor of colimit arrows between the
images of their objects. -/
@[reassoc]
theorem tensorHom_tensorHom_comp_ι_map_associator_hom
    {X X' X'' : F.obj (.mk i)} {Y Y' Y'' : F.obj (.mk j)}
    (f : (ι F i).obj X ⟶ (ι F j).obj Y) (g : (ι F i).obj X' ⟶ (ι F j).obj Y')
    (h : (ι F i).obj X'' ⟶ (ι F j).obj Y'') :
    tensorHom (tensorHom f g) h ≫ (ι F j).map (α_ Y Y' Y'').hom =
      (ι F i).map (α_ X X' X'').hom ≫ tensorHom f (tensorHom g h) := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk_pair f g
  obtain ⟨l, a', b', χ, rfl⟩ := exists_homMk h
  obtain ⟨m, c, d, ha, hb⟩ := IsFiltered.bowtie a a' b b'
  rw [← homMk_pushHom (X := (ι F i).obj X) (Y := (ι F j).obj Y) φ c _ _ rfl rfl,
    ← homMk_pushHom (X := (ι F i).obj X') (Y := (ι F j).obj Y') ψ c _ _ rfl rfl,
    ← homMk_pushHom (X := (ι F i).obj X'') (Y := (ι F j).obj Y'') χ d _ _ ha.symm hb.symm]
  generalize pushHom φ c _ _ rfl rfl = φ, pushHom ψ c _ _ rfl rfl = ψ,
    pushHom χ d _ _ ha.symm hb.symm = χ
  rw [tensorHom_homMk, tensorHom_homMk, tensorHom_homMk, tensorHom_homMk,
    ι_map_eq_homMk _ (a ≫ c), ι_map_eq_homMk _ (b ≫ c), homMk_comp_homMk, homMk_comp_homMk]
  congr 1
  have hl {P Q R S : F.obj (.mk m)} {U V : F.obj (.mk m)} (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ S)
      (t : U ⟶ V) : (p ≫ q ≫ r) ⊗ₘ t = p ▷ U ≫ (q ⊗ₘ t) ≫ r ▷ V := by
    simp only [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hr {P Q R S : F.obj (.mk m)} {U V : F.obj (.mk m)} (p : P ⟶ Q) (q : Q ⟶ R) (r : R ⟶ S)
      (t : U ⟶ V) : t ⊗ₘ (p ≫ q ≫ r) = U ◁ p ≫ (t ⊗ₘ q) ≫ V ◁ r := by
    simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [hl, hr]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.associativity, associator_naturality_assoc,
    Functor.OplaxMonoidal.associativity_assoc]

variable {A A' B B' C C' : FilteredTwoColimit F}

/-- The tensor of two arrows from objects of the 2-colimit to the images of two objects of one
stage. Its target is the image of the tensor product at that stage. -/
noncomputable def tensorToStage {X Y : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) :
    (tensor F).obj (A, B) ⟶ (ι F k).obj (X ⊗ Y) :=
  tensorHom ((ιCompIso (F := F) (leftToMax A.stage B.stage)).hom.app A.obj ≫ f)
    ((ιCompIso (F := F) (rightToMax A.stage B.stage)).hom.app B.obj ≫ g)

-- Not a simp lemma: `tensor_map` rewrites the left-hand side first.
/-- Precomposition with a value of the tensor bifunctor acts on each factor. -/
@[reassoc]
theorem tensor_map_comp_tensorToStage {X Y : F.obj (.mk k)} (p : A ⟶ A') (q : B ⟶ B')
    (f : A' ⟶ (ι F k).obj X) (g : B' ⟶ (ι F k).obj Y) :
    (tensor F).map (Prod.mkHom p q) ≫ tensorToStage f g = tensorToStage (p ≫ f) (q ≫ g) :=
  (tensorHom_comp_tensorHom _ _ _ _).trans <| by
    simp only [tensorToStage, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Postcomposition with the tensor of two arrows between stages acts on each factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_tensorHom {X Y : F.obj (.mk i)} {X' Y' : F.obj (.mk j)}
    (f : A ⟶ (ι F i).obj X) (g : B ⟶ (ι F i).obj Y)
    (u : (ι F i).obj X ⟶ (ι F j).obj X') (v : (ι F i).obj Y ⟶ (ι F j).obj Y') :
    tensorToStage f g ≫ tensorHom u v = tensorToStage (f ≫ u) (g ≫ v) :=
  (tensorHom_comp_tensorHom _ _ _ _).trans <| by
    simp only [tensorToStage, Category.assoc]

/-- Postcomposition with the image of a tensor of two arrows of one stage acts on each factor. -/
@[reassoc (attr := simp)]
theorem tensorToStage_comp_ι_map_tensorHom {X Y X' Y' : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (u : X ⟶ X') (v : Y ⟶ Y') :
    tensorToStage f g ≫ (ι F k).map (u ⊗ₘ v) =
      tensorToStage (f ≫ (ι F k).map u) (g ≫ (ι F k).map v) := by
  rw [← tensorHom_ι_map, tensorToStage_comp_tensorHom]

/-- The tensor of two isomorphisms to the images of objects of one stage is an isomorphism. -/
instance isIso_tensorToStage {X Y : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) [IsIso f] [IsIso g] :
    IsIso (tensorToStage f g) :=
  ⟨tensorHom (inv f ≫ (ιCompIso (F := F) (leftToMax A.stage B.stage)).inv.app A.obj)
    (inv g ≫ (ιCompIso (F := F) (rightToMax A.stage B.stage)).inv.app B.obj),
    (tensorHom_comp_tensorHom _ _ _ _).trans <| by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.hom_inv_id_app]
      exact tensorHom_id _ _,
    (tensorHom_comp_tensorHom _ _ _ _).trans <| by
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id]
      exact tensorHom_id _ _⟩

/-- One isomorphism is compatible with the associators of all stages. -/
private theorem associator_exists (A B C : FilteredTwoColimit F) :
    ∃ e : (tensor F).obj ((tensor F).obj (A, B), C) ≅ (tensor F).obj (A, (tensor F).obj (B, C)),
      ∀ ⦃k : J⦄ ⦃X Y Z : F.obj (.mk k)⦄ (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y)
        (h : C ⟶ (ι F k).obj Z),
        e.hom ≫ tensorToStage f (tensorToStage g h) =
          tensorToStage (tensorToStage f g) h ≫ (ι F k).map (α_ X Y Z).hom := by
  obtain ⟨k, X, hX⟩ := exists_forall_nonempty_iso_ι_obj ![A, B, C]
  obtain ⟨a⟩ : Nonempty (A ≅ (ι F k).obj (X 0)) := hX 0
  obtain ⟨b⟩ : Nonempty (B ≅ (ι F k).obj (X 1)) := hX 1
  obtain ⟨c⟩ : Nonempty (C ≅ (ι F k).obj (X 2)) := hX 2
  refine ⟨asIso (tensorToStage (tensorToStage a.hom b.hom) c.hom) ≪≫
    (ι F k).mapIso (α_ (X 0) (X 1) (X 2)) ≪≫
      (asIso (tensorToStage a.hom (tensorToStage b.hom c.hom))).symm, fun l U V W f g h ↦ ?_⟩
  have hr : tensorToStage f (tensorToStage g h) =
      tensorToStage a.hom (tensorToStage b.hom c.hom) ≫
        tensorHom (a.inv ≫ f) (tensorHom (b.inv ≫ g) (c.inv ≫ h)) := by simp
  have hl : tensorToStage (tensorToStage f g) h =
      tensorToStage (tensorToStage a.hom b.hom) c.hom ≫
        tensorHom (tensorHom (a.inv ≫ f) (b.inv ≫ g)) (c.inv ≫ h) := by simp
  rw [hr, hl, Category.assoc, tensorHom_tensorHom_comp_ι_map_associator_hom]
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id_assoc]

/-- The associator of the tensor bifunctor on the filtered 2-colimit. It is the associator of a
common stage of the three objects, and it does not depend on the stage by
`TauCeti.CategoryTheory.FilteredTwoColimit.associator_hom_comp_tensorToStage`. -/
noncomputable def associator (A B C : FilteredTwoColimit F) :
    (tensor F).obj ((tensor F).obj (A, B), C) ≅ (tensor F).obj (A, (tensor F).obj (B, C)) :=
  (associator_exists A B C).choose

/-- For arrows from three objects to the images of objects of any one stage, the associator is
compatible with the associator of that stage. -/
@[reassoc (attr := simp)]
theorem associator_hom_comp_tensorToStage {X Y Z : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (h : C ⟶ (ι F k).obj Z) :
    (associator A B C).hom ≫ tensorToStage f (tensorToStage g h) =
      tensorToStage (tensorToStage f g) h ≫ (ι F k).map (α_ X Y Z).hom :=
  (associator_exists A B C).choose_spec f g h

/-- The inverse of the associator is compatible with the inverse associator of any one stage. -/
@[reassoc (attr := simp)]
theorem associator_inv_comp_tensorToStage {X Y Z : F.obj (.mk k)}
    (f : A ⟶ (ι F k).obj X) (g : B ⟶ (ι F k).obj Y) (h : C ⟶ (ι F k).obj Z) :
    (associator A B C).inv ≫ tensorToStage (tensorToStage f g) h =
      tensorToStage f (tensorToStage g h) ≫ (ι F k).map (α_ X Y Z).inv := by
  rw [Iso.inv_comp_eq, associator_hom_comp_tensorToStage_assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The associator is natural in the three objects. -/
@[reassoc]
theorem associator_naturality (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    (tensor F).map (Prod.mkHom ((tensor F).map (Prod.mkHom f g)) h) ≫ (associator A' B' C').hom =
      (associator A B C).hom ≫
        (tensor F).map (Prod.mkHom f ((tensor F).map (Prod.mkHom g h))) := by
  obtain ⟨k, X, hX⟩ := exists_forall_nonempty_iso_ι_obj ![A', B', C']
  obtain ⟨a⟩ : Nonempty (A' ≅ (ι F k).obj (X 0)) := hX 0
  obtain ⟨b⟩ : Nonempty (B' ≅ (ι F k).obj (X 1)) := hX 1
  obtain ⟨c⟩ : Nonempty (C' ≅ (ι F k).obj (X 2)) := hX 2
  rw [← cancel_mono (tensorToStage a.hom (tensorToStage b.hom c.hom))]
  simp only [Category.assoc, associator_hom_comp_tensorToStage, tensor_map_comp_tensorToStage,
    tensor_map_comp_tensorToStage_assoc]

/-- The associator satisfies the pentagon identity. -/
@[reassoc]
theorem pentagon (A B C D : FilteredTwoColimit F) :
    (tensor F).map (Prod.mkHom (associator A B C).hom (𝟙 D)) ≫
        (associator A ((tensor F).obj (B, C)) D).hom ≫
          (tensor F).map (Prod.mkHom (𝟙 A) (associator B C D).hom) =
      (associator ((tensor F).obj (A, B)) C D).hom ≫
        (associator A B ((tensor F).obj (C, D))).hom := by
  obtain ⟨k, X, hX⟩ := exists_forall_nonempty_iso_ι_obj ![A, B, C, D]
  obtain ⟨a⟩ : Nonempty (A ≅ (ι F k).obj (X 0)) := hX 0
  obtain ⟨b⟩ : Nonempty (B ≅ (ι F k).obj (X 1)) := hX 1
  obtain ⟨c⟩ : Nonempty (C ≅ (ι F k).obj (X 2)) := hX 2
  obtain ⟨d⟩ : Nonempty (D ≅ (ι F k).obj (X 3)) := hX 3
  -- Move an associator of the stage out of one factor of `tensorToStage`.
  have hl {P Q : FilteredTwoColimit F} {U V W : F.obj (.mk k)} (p : P ⟶ (ι F k).obj U)
      (q : Q ⟶ (ι F k).obj W) (u : U ⟶ V) :
      tensorToStage (p ≫ (ι F k).map u) q = tensorToStage p q ≫ (ι F k).map (u ▷ W) := by
    simp [← MonoidalCategory.tensorHom_id]
  have hr {P Q : FilteredTwoColimit F} {U V W : F.obj (.mk k)} (p : P ⟶ (ι F k).obj W)
      (q : Q ⟶ (ι F k).obj U) (u : U ⟶ V) :
      tensorToStage p (q ≫ (ι F k).map u) = tensorToStage p q ≫ (ι F k).map (W ◁ u) := by
    simp [← id_tensorHom]
  rw [← cancel_mono (tensorToStage a.hom (tensorToStage b.hom (tensorToStage c.hom d.hom)))]
  simp only [Category.assoc, tensor_map_comp_tensorToStage, Category.id_comp,
    associator_hom_comp_tensorToStage, associator_hom_comp_tensorToStage_assoc, hr,
    tensor_map_comp_tensorToStage_assoc, hl, ← Functor.map_comp, MonoidalCategory.pentagon]

end TauCeti.CategoryTheory.FilteredTwoColimit
