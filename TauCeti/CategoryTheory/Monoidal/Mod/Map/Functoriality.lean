/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.OfMap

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
  then so is `F.mapMod A`, with inverse given by transport and restriction along the unit.

## References

We follow `CategoryTheory.Functor.mapMonIdIso`, `CategoryTheory.Functor.mapMonCompIso`,
`CategoryTheory.Functor.mapMonNatIso` and `CategoryTheory.Equivalence.mapMon` in Mathlib.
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
  (e.toAdjunction.mapMod A).toEquivalence

variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  (A : C) [MonObj A]

/-- The inverse transports by the inverse functor and restricts scalars along the unit. -/
@[simp]
theorem mapMod_inverse : (e.mapMod A).inverse =
    e.inverse.mapMod (e.functor.obj A) ⋙
      Mod.comap (A := A) (B := e.inverse.obj (e.functor.obj A)) (e.toAdjunction.unit.app A) := by
  rfl

-- For both hom formulas, mapMod uses Adjunction.toEquivalence. Its asIso projections
-- reduce to the unit and counit of the lifted adjunction, and e.toAdjunction has
-- e.unitIso.hom and e.counitIso.hom as its unit and counit by definition.
/-- The underlying hom of the unit at `M`. -/
@[simp]
theorem mapMod_unitIso_hom_app_hom (M : Mod C A) :
    ((e.mapMod A).unitIso.hom.app M).hom = e.unitIso.hom.app M.X :=
  e.toAdjunction.mapMod_unit_app_hom A M

/-- The underlying inv of the unit at `M`. -/
@[simp]
theorem mapMod_unitIso_inv_app_hom (M : Mod C A) :
    ((e.mapMod A).unitIso.inv.app M).hom = e.unitIso.inv.app M.X :=
  (Iso.inv_eq_inv ((Mod.forget A).mapIso ((e.mapMod A).unitIso.app M))
    (e.unitIso.app M.X)).2 (e.mapMod_unitIso_hom_app_hom A M)

/-- The underlying hom of the counit at `M`. -/
@[simp]
theorem mapMod_counitIso_hom_app_hom (M : Mod D (e.functor.obj A)) :
    ((e.mapMod A).counitIso.hom.app M).hom = e.counitIso.hom.app M.X :=
  e.toAdjunction.mapMod_counit_app_hom A M

/-- The underlying inv of the counit at `M`. -/
@[simp]
theorem mapMod_counitIso_inv_app_hom (M : Mod D (e.functor.obj A)) :
    ((e.mapMod A).counitIso.inv.app M).hom = e.counitIso.inv.app M.X :=
  (Iso.inv_eq_inv ((Mod.forget (e.functor.obj A)).mapIso ((e.mapMod A).counitIso.app M))
    (e.counitIso.app M.X)).2 (e.mapMod_counitIso_hom_app_hom A M)

end Equivalence

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- Equivariance of a monoidal transformation after restricting the target action along its
component at the monoid. This whiskered form is local to the three comparisons below. -/
private theorem mapMod_smul_app {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ] {A X : C} {smul : A ⊗ X ⟶ X}
    [hFM : MonObj (F.obj A)] [hFX : ModObj (F.obj A) (F.obj X)]
    [hGM : MonObj (G.obj A)] [hGX : ModObj (G.obj A) (G.obj X)]
    (hF : γ[F.obj A,F.obj X] = LaxMonoidal.μ F A X ≫ F.map smul)
    (hG : γ[G.obj A,G.obj X] = LaxMonoidal.μ G A X ≫ G.map smul) :
    γ[F.obj A,F.obj X] ≫ τ.app X =
      F.obj A ◁ τ.app X ≫ τ.app A ▷ G.obj X ≫ γ[G.obj A,G.obj X] := by
  have linear := τ.tensorHom_app_comp_smul (hFM := hFM) (hFX := hFX)
    (hGM := hGM) (hGX := hGX) hF hG
  rw [tensorHom_def', Category.assoc] at linear
  exact linear.symm

-- In the next three comparisons, NatIso.ofComponents projects definitionally to the
-- hom and inv of the corresponding Mod.mkIso at each object.
/-- A monoidal isomorphism `e : F ≅ G` of lax monoidal functors identifies `F.mapMod A` with
`G.mapMod A` followed by restriction of scalars along `e.hom.app A`. -/
def mapModNatIso {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (e : F ≅ G)
    [NatTrans.IsMonoidal e.hom] (A : C) [MonObj A] :
    F.mapMod A ≅ G.mapMod A ⋙ Mod.comap (e.hom.app A) :=
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, comp_obj, Iso.app_hom,
        Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
      exact mapMod_smul_app e.hom
        (A := A) (X := M.X) (smul := γ[A, M.X])
        (hFM := F.monObjObj A) (hFX := ((F.mapMod A).obj M).mod)
        (hGM := G.monObjObj A) (hGX := ((G.mapMod A).obj M).mod)
        (F.mapMod_obj_smul A M) (G.mapMod_obj_smul A M)))
    (fun f ↦ Mod.mkIso_naturality _ _ (e.hom.naturality f.hom))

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

/-- A monoidal isomorphism `e : H ≅ 𝟭 C` identifies `H.mapMod A` with restriction of scalars
along `e.hom.app A`. -/
def mapModIsoComap {H : C ⥤ C} [H.LaxMonoidal] (e : H ≅ 𝟭 C) [NatTrans.IsMonoidal e.hom]
    (A : C) [MonObj A] :
    haveI := e.hom.isMonHom_app_id A
    H.mapMod A ≅ Mod.comap (D := C) (e.hom.app A : H.obj A ⟶ A) :=
  haveI := e.hom.isMonHom_app_id A
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, Iso.app_hom, Mod.comap_obj_smul,
        selfLeftAction_actionHomLeft]
      have h : LaxMonoidal.μ (𝟭 C) A M.X ≫ (𝟭 C).map γ[A, M.X] = γ[A, M.X] := by
        rw [id_μ, Functor.id_map, Category.id_comp]
      exact mapMod_smul_app e.hom
        (A := A) (X := M.X) (smul := γ[A, M.X])
        (hFM := H.monObjObj A) (hFX := ((H.mapMod A).obj M).mod)
        (hGM := inferInstanceAs (MonObj A)) (hGX := M.mod)
        (H.mapMod_obj_smul A M) (h.symm)))
    (fun f ↦ Mod.mkIso_naturality _ _ (e.hom.naturality f.hom))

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
    haveI := e.hom.isMonHom_app_comp A
    H.mapMod A ≅ (F.mapMod A ⋙ G.mapMod (F.obj A)) ⋙
      Mod.comap (D := E) (e.hom.app A : H.obj A ⟶ G.obj (F.obj A)) :=
  haveI := e.hom.isMonHom_app_comp A
  NatIso.ofComponents (fun M ↦ Mod.mkIso (e.app M.X) (by
      simp only [selfLeftAction_actionObj, comp_obj, Iso.app_hom,
        Mod.comap_obj_smul, selfLeftAction_actionHomLeft]
      have h : LaxMonoidal.μ (F ⋙ G) A M.X ≫ (F ⋙ G).map γ[A, M.X] =
          LaxMonoidal.μ G (F.obj A) (F.obj M.X) ≫
            G.map (LaxMonoidal.μ F A M.X ≫ F.map γ[A, M.X]) := by
        rw [comp_μ, Functor.comp_map, Functor.map_comp, Category.assoc]
      have hG := (G.mapMod_obj_smul (F.obj A) ((F.mapMod A).obj M)).trans
        (congrArg (fun t ↦ LaxMonoidal.μ G (F.obj A) (F.obj M.X) ≫ G.map t)
          (F.mapMod_obj_smul A M))
      exact mapMod_smul_app e.hom
        (A := A) (X := M.X) (smul := γ[A, M.X])
        (hFM := H.monObjObj A) (hFX := ((H.mapMod A).obj M).mod)
        (hGM := G.monObjObj (F.obj A)) (hGX := ((G.mapMod (F.obj A)).obj ((F.mapMod A).obj M)).mod)
        (H.mapMod_obj_smul A M)
        (hG.trans h.symm)))
    (fun f ↦ Mod.mkIso_naturality _ _ (e.hom.naturality f.hom))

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
    Mod.comap f ⋙ F.mapMod A ≅ F.mapMod B ⋙ Mod.comap (F.map f) := by
  have action (M : Mod C B) :
      (F.modObjObj A ((Mod.comap f).obj M).X).smul =
        (Mod.scalarRestriction (F.map f) ((F.mapMod B).obj M).X).smul := by
    -- Both functors retain the indicated underlying object by definition. Use the
    -- bundled actions first since rewriting scalarRestriction_smul misses their indices.
    have left : (F.modObjObj A ((Mod.comap f).obj M).X).smul =
        LaxMonoidal.μ F A M.X ≫ F.map (f ▷ M.X ≫ γ[B, M.X]) :=
      (F.mapMod_obj_smul A ((Mod.comap f).obj M)).trans
        (congrArg (LaxMonoidal.μ F A M.X ≫ F.map ·) (Mod.comap_obj_smul f M))
    have right : (Mod.scalarRestriction (F.map f) ((F.mapMod B).obj M).X).smul =
        F.map f ▷ F.obj M.X ≫ LaxMonoidal.μ F B M.X ≫ F.map γ[B, M.X] := by
      have h := Mod.comap_obj_smul (F.map f) ((F.mapMod B).obj M)
      rw [selfLeftAction_actionHomLeft, Functor.mapMod_obj_smul] at h
      exact h
    have naturality : LaxMonoidal.μ F A M.X ≫ F.map (f ▷ M.X ≫ γ[B, M.X]) =
        F.map f ▷ F.obj M.X ≫ LaxMonoidal.μ F B M.X ≫ F.map γ[B, M.X] := by
      rw [Functor.map_comp, LaxMonoidal.μ_natural_left_assoc]
    exact left.trans (naturality.trans right.symm)
  exact NatIso.ofComponents (fun M ↦ Mod.isoOfSmulEq
      (F.modObjObj A ((Mod.comap f).obj M).X)
      (Mod.scalarRestriction (F.map f) ((F.mapMod B).obj M).X) (action M))
    (fun {X Y} g ↦ by
      apply Mod.hom_ext
      simp only [Mod.comp_hom', comp_map, mapMod_map_hom, Mod.comap_map_hom]
      -- Fix the carrier explicitly since the two functors present it differently.
      let h (M : Mod C B) := Mod.isoOfSmulEq_hom_hom (X := F.obj M.X)
        (F.modObjObj A ((Mod.comap f).obj M).X)
        (Mod.scalarRestriction (F.map f) ((F.mapMod B).obj M).X) (action M)
      -- Rewriting cannot match the bundled carrier types. Apply the equalities as terms.
      calc
        _ = F.map g.hom ≫ 𝟙 (F.obj Y.X) := congrArg (F.map g.hom ≫ ·) (h Y)
        _ = F.map g.hom := Category.comp_id _
        _ = 𝟙 (F.obj X.X) ≫ F.map g.hom := (Category.id_comp _).symm
        _ = _ := congrArg (· ≫ F.map g.hom) (h X).symm)

-- The projections of NatIso.ofComponents here reduce to those of Mod.isoOfSmulEq.
/-- The underlying morphism of a component of `comapMapModIso`. -/
@[simp]
theorem comapMapModIso_hom_app_hom (F : C ⥤ D) [F.LaxMonoidal] {A B : C} [MonObj A]
    [MonObj B] (f : A ⟶ B) [IsMonHom f] (M : Mod C B) :
    ((comapMapModIso F f).hom.app M).hom = 𝟙 (F.obj M.X) :=
  Mod.isoOfSmulEq_hom_hom _ _ _

/-- The underlying inverse morphism of a component of `comapMapModIso`. -/
@[simp]
theorem comapMapModIso_inv_app_hom (F : C ⥤ D) [F.LaxMonoidal] {A B : C} [MonObj A]
    [MonObj B] (f : A ⟶ B) [IsMonHom f] (M : Mod C B) :
    ((comapMapModIso F f).inv.app M).hom = 𝟙 (F.obj M.X) :=
  Mod.isoOfSmulEq_inv_hom _ _ _

/-- A monoidal equivalence of categories induces an equivalence on module objects. -/
instance isEquivalence_mapMod (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (A : C) [MonObj A] :
    (F.mapMod A).IsEquivalence := by
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  exact (F.asEquivalence.mapMod A).isEquivalence_functor

end Functor

end CategoryTheory
