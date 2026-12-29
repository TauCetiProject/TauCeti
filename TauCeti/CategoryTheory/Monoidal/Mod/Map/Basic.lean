/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mon

/-!
# Lax monoidal functors on categories of module objects

A lax monoidal functor `F : C ⥤ D` sends a module over a monoid object `A` of `C` to a module over
the monoid object `F.obj A`. This file bundles this construction, which on objects is
`CategoryTheory.Functor.modObjObj`, as a functor `F.mapMod A : Mod C A ⥤ Mod D (F.obj A)`, as
`CategoryTheory.Functor.mapMon` does for monoid objects.

If `F ⊣ G` is a monoidal adjunction with `F` strong monoidal, then `F.mapMod A` has a right
adjoint: it applies `G` and restricts the scalars along the unit `A ⟶ G.obj (F.obj A)`. This
compares module objects in a monoidal category with those in a monoidal localization of it, for
example modules with almost modules.

## Main declarations

* `CategoryTheory.Functor.mapMod`: the functor `Mod C A ⥤ Mod D (F.obj A)`.
* `CategoryTheory.Adjunction.mapMod`: for such an adjunction `F ⊣ G`, the adjunction between
  `F.mapMod A` and `G.mapMod (F.obj A)` followed by restriction of scalars along the unit.
* `CategoryTheory.Adjunction.isIso_mapMod_unit`: if the unit of `F ⊣ G` is an isomorphism, so
  is the unit of `CategoryTheory.Adjunction.mapMod`.
* `CategoryTheory.Adjunction.isIso_mapMod_counit`: if the counit of `F ⊣ G` is an isomorphism, so
  is the counit of `CategoryTheory.Adjunction.mapMod`.

## References

* The construction follows `CategoryTheory.Functor.mapMon` and `CategoryTheory.Adjunction.mapMon`
  in Mathlib.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory MonObj Functor.OplaxMonoidal
open scoped Obj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace Functor

variable (F : C ⥤ D) [F.LaxMonoidal] (A : C) [MonObj A]

/-- A lax monoidal functor `F` sends `A`-modules to `F.obj A`-modules. The action on `F.obj M.X` is
the tensorator followed by the image of the action on `M.X`. -/
@[expose, simps obj_X map_hom]
def mapMod : Mod C A ⥤ Mod D (F.obj A) where
  obj M :=
    { X := F.obj M.X
      mod := F.modObjObj A M.X }
  map f :=
    { hom := F.map f.hom
      isModHom := F.modObjObj_isModHom A f.hom }

/-- The action of `F.obj A` on `(F.mapMod A).obj M`. -/
@[simp]
theorem mapMod_obj_smul (M : Mod C A) :
    γ[F.obj A, ((F.mapMod A).obj M).X] = Functor.LaxMonoidal.μ F A M.X ≫ F.map γ[A, M.X] :=
  F.modObjObj_smul A M.X

instance [F.Faithful] : (F.mapMod A).Faithful where
  map_injective h := Mod.hom_ext _ _ (F.map_injective (congrArg Mod.Hom.hom h))

end Functor

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Monoidal] [G.LaxMonoidal] [adj.IsMonoidal]
  (A : C) [MonObj A]

/-- The unit of a monoidal adjunction `F ⊣ G` is equivariant for the action of `A` on
`G.obj (F.obj X)` through the unit `A ⟶ G.obj (F.obj A)`. -/
private theorem smul_comp_unit_app (X : C) [ModObj A X] :
    letI := F.modObjObj A X
    letI := G.modObjObj (F.obj A) (F.obj X)
    γ[A, X] ≫ adj.unit.app X =
      A ◁ adj.unit.app X ≫ adj.unit.app A ▷ G.obj (F.obj X) ≫
        γ[G.obj (F.obj A), G.obj (F.obj X)] := by
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [Functor.modObjObj_smul, Functor.modObjObj_smul, ← tensorHom_def'_assoc,
    ← adj.unit_app_tensor_comp_map_δ_assoc, ← G.map_comp, Functor.Monoidal.δ_μ_assoc,
    adj.unit_naturality]

/-- The counit of a monoidal adjunction `F ⊣ G` is equivariant for the action of `F.obj A` on
`F.obj (G.obj Y)` induced by the action of `A` on `G.obj Y` through the unit
`A ⟶ G.obj (F.obj A)`. -/
private theorem smul_comp_counit_app (Y : D) [ModObj (F.obj A) Y] :
    letI := G.modObjObj (F.obj A) Y
    (Functor.LaxMonoidal.μ F A (G.obj Y) ≫
      F.map (adj.unit.app A ▷ G.obj Y ≫ γ[G.obj (F.obj A), G.obj Y])) ≫ adj.counit.app Y =
      F.obj A ◁ adj.counit.app Y ≫ γ[F.obj A, Y] := by
  dsimp only [Functor.id_obj, Functor.comp_obj]
  simp only [Functor.modObjObj_smul, Functor.map_comp, Category.assoc, adj.counit_naturality,
    adj.map_μ_comp_counit_app_tensor_assoc]
  rw [← δ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def_assoc,
    ← comp_whiskerRight_assoc, adj.left_triangle_components, id_whiskerRight, Category.id_comp]

/-- **Adjunctions lift to module objects.** For a monoidal adjunction `F ⊣ G` with `F` strong
monoidal and a monoid object `A`, the functor `F.mapMod A` from `A`-modules to `F.obj A`-modules is
left adjoint to `G`, followed by restriction of scalars along the unit `A ⟶ G.obj (F.obj A)`. -/
def mapMod : F.mapMod A ⊣ G.mapMod (F.obj A) ⋙ Mod.comap (adj.unit.app A) where
  unit.app M :=
    { hom := adj.unit.app M.X
      isModHom.smul_hom := by
        -- The module object `(Mod.comap f).obj N` carries `Mod.scalarRestriction f N.X` by
        -- definition, so this lemma gives its action.
        have h := Mod.scalarRestriction_smul (A := A) (B := G.obj (F.obj A)) (adj.unit.app A)
          ((G.mapMod (F.obj A)).obj ((F.mapMod A).obj M)).X
        exact (adj.smul_comp_unit_app A M.X).trans (congrArg (A ◁ adj.unit.app M.X ≫ ·) h.symm) }
  unit.naturality _ _ f := Mod.hom_ext _ _ (adj.unit.naturality f.hom)
  counit.app N :=
    { hom := adj.counit.app N.X
      isModHom.smul_hom := by
        let M := (Mod.comap (A := A) (B := G.obj (F.obj A)) (adj.unit.app A)).obj
          ((G.mapMod (F.obj A)).obj N)
        -- As for the unit, the action on `M` is that of `Mod.scalarRestriction` by definition.
        have h : γ[A, M.X] = adj.unit.app A ▷ G.obj N.X ≫
            γ[G.obj (F.obj A), ((G.mapMod (F.obj A)).obj N).X] :=
          Mod.scalarRestriction_smul (A := A) (B := G.obj (F.obj A)) (adj.unit.app A)
            ((G.mapMod (F.obj A)).obj N).X
        have h' := (F.mapMod_obj_smul A M).trans
          (congrArg (Functor.LaxMonoidal.μ F A (G.obj N.X) ≫ F.map ·) h)
        exact (h' =≫ adj.counit.app N.X).trans (adj.smul_comp_counit_app A N.X) }
  counit.naturality _ _ f := Mod.hom_ext _ _ (adj.counit.naturality f.hom)
  left_triangle_components M := Mod.hom_ext _ _ (adj.left_triangle_components M.X)
  right_triangle_components N := Mod.hom_ext _ _ (adj.right_triangle_components N.X)

/-- The unit of `adj.mapMod A` is the unit of `adj` on underlying objects. -/
@[simp]
theorem mapMod_unit_app_hom (M : Mod C A) :
    ((adj.mapMod A).unit.app M).hom = adj.unit.app M.X :=
  (rfl)

/-- The counit of `adj.mapMod A` is the counit of `adj` on underlying objects. -/
@[simp]
theorem mapMod_counit_app_hom (N : Mod D (F.obj A)) :
    ((adj.mapMod A).counit.app N).hom = adj.counit.app N.X :=
  (rfl)

/-- If the unit is an isomorphism, so is the unit of the adjunction on module objects. -/
instance isIso_mapMod_unit [IsIso adj.unit] : IsIso (adj.mapMod A).unit := by
  have (M : Mod C A) : IsIso ((adj.mapMod A).unit.app M) := by
    have : IsIso ((Mod.forget A).map ((adj.mapMod A).unit.app M)) := by
      rw [Mod.forget_map, mapMod_unit_app_hom]
      exact inferInstanceAs (IsIso (adj.unit.app M.X))
    exact isIso_of_reflects_iso _ (Mod.forget A)
  exact NatIso.isIso_of_isIso_app _

/-- If the counit of a monoidal adjunction is an isomorphism, so is the counit of the adjunction on
module objects. -/
instance isIso_mapMod_counit [IsIso adj.counit] : IsIso (adj.mapMod A).counit := by
  have (N : Mod D (F.obj A)) : IsIso ((adj.mapMod A).counit.app N) := by
    have : IsIso ((Mod.forget (F.obj A)).map ((adj.mapMod A).counit.app N)) := by
      rw [Mod.forget_map, mapMod_counit_app_hom]
      exact inferInstanceAs (IsIso (adj.counit.app N.X))
    exact isIso_of_reflects_iso _ (Mod.forget (F.obj A))
  exact NatIso.isIso_of_isIso_app _

end Adjunction

end CategoryTheory
