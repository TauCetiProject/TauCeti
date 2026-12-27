/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap

/-!
# Functoriality of the functor on module objects induced by a lax monoidal functor

A lax monoidal functor `F` induces `F.mapMod A : Mod C A ⥤ Mod D (F.obj A)`. This file records how
this construction depends on `F` and on the monoid object `A`.

## Main declarations

* `CategoryTheory.Functor.mapModIsoComap` and `CategoryTheory.Functor.mapModCompIso`: the case of a
  monoidal isomorphism to the identity functor, or to a composite of lax monoidal functors.
* `CategoryTheory.Functor.mapModNatIso`: a monoidal isomorphism `F ≅ G` identifies `F.mapMod A`
  with `G.mapMod A` followed by restriction of scalars.
* `CategoryTheory.Functor.comapMapModIso`: `F.mapMod` commutes with restriction of scalars.
* `CategoryTheory.Equivalence.mapMod` and `CategoryTheory.Functor.isEquivalence_mapMod`: if the
  monoidal functor `F` is an equivalence,
  then so is `F.mapMod A`, as for `CategoryTheory.Equivalence.mapMon` on monoid objects.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open MonoidalCategory MonObj Functor.LaxMonoidal
open scoped Obj

namespace Equivalence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal equivalence of categories lifts to an equivalence of the categories of modules over
a monoid object `A` and over its image. -/
-- Exposed so that `.functor` reduces to `e.functor.mapMod A` in the types of later statements.
@[expose, simps! functor]
noncomputable def mapMod (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (A : C) [MonObj A] : Mod C A ≌ Mod D (e.functor.obj A) :=
  have (M : Mod C A) : IsIso ((e.toAdjunction.mapMod A).unit.app M) := by
    have : IsIso ((Mod.forget A).map ((e.toAdjunction.mapMod A).unit.app M)) := by
      rw [Mod.forget_map, Adjunction.mapMod_unit_app_hom]
      exact inferInstanceAs (IsIso (e.unit.app M.X))
    exact isIso_of_reflects_iso _ (Mod.forget A)
  haveI : IsIso (e.toAdjunction.mapMod A).unit := NatIso.isIso_of_isIso_app _
  haveI : IsIso (e.toAdjunction.mapMod A).counit :=
    inferInstanceAs (IsIso (e.toAdjunction.mapMod A).counit)
  (e.toAdjunction.mapMod A).toEquivalence

end Equivalence

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- The component at a monoid object `A` of a monoidal transformation of lax monoidal functors is
a morphism of the transported monoid objects. -/
instance isMonHom_app_obj {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ⟶ G)
    [NatTrans.IsMonoidal e] (A : C) [MonObj A] : IsMonHom (e.app A) where
  one_hom := by
    simp [Functor.obj.η_def, NatTrans.IsMonoidal.unit_assoc]
  mul_hom := by
    simp [Functor.obj.μ_def, NatTrans.IsMonoidal.tensor_assoc]

/-- Isomorphisms of modules built by `Mod.mkIso` are natural if their underlying isomorphisms
are. -/
private theorem mkIso_naturality {A : C} [MonObj A] {M M' N N' : Mod C A} {f : M ⟶ M'}
    {g : N ⟶ N'} {e : M.X ≅ N.X} {e' : M'.X ≅ N'.X} (h) (h')
    (w : f.hom ≫ e'.hom = e.hom ≫ g.hom) :
    f ≫ (Mod.mkIso e' h').hom = (Mod.mkIso e h).hom ≫ g := by
  ext
  simpa [Mod.mkIso_hom_hom] using w

/-- A monoidal transformation `e : F ⟶ G` is linear for the actions on the image of a module `M`,
along its component at the monoid object. -/
private theorem smul_comp_app {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ⟶ G)
    [NatTrans.IsMonoidal e] (A X : C) (a : A ⊗ X ⟶ X) :
    (LaxMonoidal.μ F A X ≫ F.map a) ≫ e.app X =
      F.obj A ◁ e.app X ≫ e.app A ▷ G.obj X ≫ LaxMonoidal.μ G A X ≫ G.map a := by
  rw [Category.assoc, e.naturality, NatTrans.IsMonoidal.tensor_assoc, tensorHom_def',
    Category.assoc]

/-- A monoidal isomorphism `e : F ≅ G` of lax monoidal functors identifies `F.mapMod A` with
`G.mapMod A` followed by restriction of scalars along `e.hom.app A`. -/
def mapModNatIso {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A] :
    F.mapMod A ≅ G.mapMod A ⋙ Mod.comap (e.hom.app A) :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, comp_obj, mapMod_obj_smul, Iso.app_hom,
        Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
      exact smul_comp_app e.hom A M.X γ[A, M.X]))
    (fun f ↦ mkIso_naturality _ _ (e.hom.naturality f.hom))

/-- The underlying morphism of a component of `mapModNatIso`. -/
@[simp]
theorem mapModNatIso_hom_app_hom {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A]
    (M : Mod C A) : ((mapModNatIso e A).hom.app M).hom = e.hom.app M.X :=
  Mod.mkIso_hom_hom _ _

/-- The underlying inverse morphism of a component of `mapModNatIso`. -/
@[simp]
theorem mapModNatIso_inv_app_hom {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A]
    (M : Mod C A) : ((mapModNatIso e A).inv.app M).hom = e.inv.app M.X :=
  Mod.mkIso_inv_hom _ _

/-- The component at a monoid object of a monoidal transformation into the identity functor is a
morphism of monoid objects. The target carries its own monoid structure. -/
theorem isMonHom_app_id {H : C ⥤ C} [H.LaxMonoidal] (e : H ⟶ 𝟭 C) [NatTrans.IsMonoidal e]
    (A : C) [MonObj A] : IsMonHom (M := H.obj A) (N := A) (e.app A) := by
  have h : IsMonHom (M := H.obj A) (N := (𝟭 C).obj A) (e.app A) := isMonHom_app_obj e A
  exact ⟨h.one_hom.trans (Category.id_comp _),
    h.mul_hom.trans (congrArg _ (Category.id_comp _))⟩

/-- The component at a monoid object of a monoidal transformation into a composite `F ⋙ G` is a
morphism of monoid objects. The target carries the structure transported by `F`, then by `G`. -/
theorem isMonHom_app_comp {F : C ⥤ D} [F.LaxMonoidal] {G : D ⥤ E} [G.LaxMonoidal] {H : C ⥤ E}
    [H.LaxMonoidal] (e : H ⟶ F ⋙ G) [NatTrans.IsMonoidal e] (A : C) [MonObj A] :
    IsMonHom (M := H.obj A) (N := G.obj (F.obj A)) (e.app A) := by
  have h : IsMonHom (M := H.obj A) (N := (F ⋙ G).obj A) (e.app A) := isMonHom_app_obj e A
  have one : η[(F ⋙ G).obj A] = η[G.obj (F.obj A)] :=
    (Category.assoc _ _ _).trans (congrArg _ (G.map_comp _ _).symm)
  have mul : μ[(F ⋙ G).obj A] = μ[G.obj (F.obj A)] :=
    (Category.assoc _ _ _).trans (congrArg _ (G.map_comp _ _).symm)
  exact ⟨h.one_hom.trans one, h.mul_hom.trans (congrArg _ mul)⟩

/-- A monoidal isomorphism `e : H ≅ 𝟭 C` identifies `H.mapMod A` with restriction of scalars
along `e.hom.app A`. -/
def mapModIsoComap {H : C ⥤ C} [H.LaxMonoidal] (e : H ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom]
    (A : C) [MonObj A] :
    haveI := isMonHom_app_id e.hom A
    H.mapMod A ≅ Mod.comap (D := C) (e.hom.app A : H.obj A ⟶ A) :=
  haveI := isMonHom_app_id e.hom A
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, mapMod_obj_smul, Iso.app_hom, Mod.comap_obj_smul,
        selfLeftAction_actionHomLeft]
      exact (smul_comp_app e.hom A M.X γ[A, M.X]).trans
        (congrArg (fun a ↦ _ ◁ _ ≫ _ ▷ _ ≫ a) (Category.id_comp _))))
    (fun f ↦ mkIso_naturality _ _ (e.hom.naturality f.hom))

/-- The underlying morphism of a component of `mapModIsoComap`. -/
@[simp]
theorem mapModIsoComap_hom_app_hom {H : C ⥤ C} [H.LaxMonoidal]
    (e : H ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A]
    (M : Mod C A) : ((mapModIsoComap e A).hom.app M).hom = e.hom.app M.X :=
  Mod.mkIso_hom_hom _ _

/-- The underlying inverse morphism of a component of `mapModIsoComap`. -/
@[simp]
theorem mapModIsoComap_inv_app_hom {H : C ⥤ C} [H.LaxMonoidal]
    (e : H ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A]
    (M : Mod C A) : ((mapModIsoComap e A).inv.app M).hom = e.inv.app M.X :=
  Mod.mkIso_inv_hom _ _

/-- A monoidal isomorphism `e : H ≅ F ⋙ G` identifies `H.mapMod A` with `F.mapMod A`, then
`G.mapMod (F.obj A)`, then restriction of scalars along `e.hom.app A`. -/
def mapModCompIso {F : C ⥤ D} [F.LaxMonoidal] {G : D ⥤ E} [G.LaxMonoidal] {H : C ⥤ E}
    [H.LaxMonoidal] (e : H ≅ F ⋙ G) [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A] :
    haveI := isMonHom_app_comp e.hom A
    H.mapMod A ≅ (F.mapMod A ⋙ G.mapMod (F.obj A)) ⋙
      Mod.comap (D := E) (e.hom.app A : H.obj A ⟶ G.obj (F.obj A)) :=
  haveI := isMonHom_app_comp e.hom A
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, comp_obj, mapMod_obj_smul, Iso.app_hom,
        Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
      exact (smul_comp_app e.hom A M.X γ[A, M.X]).trans
        (congrArg (fun a ↦ _ ◁ _ ≫ _ ▷ _ ≫ a)
          ((Category.assoc _ _ _).trans (congrArg _ (G.map_comp _ _).symm)))))
    (fun f ↦ mkIso_naturality _ _ (e.hom.naturality f.hom))

/-- The underlying morphism of a component of `mapModCompIso`. -/
@[simp]
theorem mapModCompIso_hom_app_hom {F : C ⥤ D} [F.LaxMonoidal] {G : D ⥤ E}
    [G.LaxMonoidal] {H : C ⥤ E} [H.LaxMonoidal] (e : H ≅ F ⋙ G) [NatTrans.IsMonoidal e.hom]
    (A : C) [MonObj A] (M : Mod C A) : ((mapModCompIso e A).hom.app M).hom = e.hom.app M.X :=
  Mod.mkIso_hom_hom _ _

/-- The underlying inverse morphism of a component of `mapModCompIso`. -/
@[simp]
theorem mapModCompIso_inv_app_hom {F : C ⥤ D} [F.LaxMonoidal] {G : D ⥤ E}
    [G.LaxMonoidal] {H : C ⥤ E} [H.LaxMonoidal] (e : H ≅ F ⋙ G) [NatTrans.IsMonoidal e.hom]
    (A : C) [MonObj A] (M : Mod C A) : ((mapModCompIso e A).inv.app M).hom = e.inv.app M.X :=
  Mod.mkIso_inv_hom _ _

/-- The functor induced by a lax monoidal functor commutes with restriction of scalars. -/
def comapMapModIso (F : C ⥤ D) [F.LaxMonoidal] {A B : C} [MonObj A] [MonObj B] (f : A ⟶ B)
    [IsMonHom f] :
    Mod.comap f ⋙ F.mapMod A ≅ F.mapMod B ⋙ Mod.comap (F.map f) :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (Iso.refl (F.obj M.X)) (by
      simp only [selfLeftAction_actionObj, mapMod_obj_smul, Iso.refl_hom, Mod.comap_obj_smul,
        selfLeftAction_actionHomLeft]
      refine (Category.comp_id _).trans ?_
      exact (congrArg (_ ≫ ·) (F.map_comp _ _)).trans
        ((LaxMonoidal.μ_natural_left_assoc F f M.X _).symm.trans
          ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.id_comp _)).symm)))
    (fun f ↦ mkIso_naturality _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The underlying morphism of a component of `comapMapModIso`. -/
@[simp]
theorem comapMapModIso_hom_app_hom (F : C ⥤ D) [F.LaxMonoidal] {A B : C} [MonObj A]
    [MonObj B] (f : A ⟶ B) [IsMonHom f] (M : Mod C B) :
    ((comapMapModIso F f).hom.app M).hom = 𝟙 (F.obj M.X) :=
  Mod.mkIso_hom_hom _ _

/-- The underlying inverse morphism of a component of `comapMapModIso`. -/
@[simp]
theorem comapMapModIso_inv_app_hom (F : C ⥤ D) [F.LaxMonoidal] {A B : C} [MonObj A]
    [MonObj B] (f : A ⟶ B) [IsMonHom f] (M : Mod C B) :
    ((comapMapModIso F f).inv.app M).hom = 𝟙 (F.obj M.X) :=
  Mod.mkIso_inv_hom _ _

/-- A monoidal equivalence of categories induces an equivalence on module objects. -/
instance isEquivalence_mapMod (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (A : C) [MonObj A] :
    (F.mapMod A).IsEquivalence := by
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  exact (F.asEquivalence.mapMod A).isEquivalence_functor

end Functor

end CategoryTheory
