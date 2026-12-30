/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Monoidal.Basic
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Dagger.QSystem.Hom
public import TauCeti.CategoryTheory.Monoidal.Bimod.Functor

/-!
# Q-systems and their bimodules under dagger tensor functors

Let `F : C ⥤ D` be a dagger tensor functor: a dagger-preserving functor with a lax monoidal
structure whose comparison maps `F²` and `F¹` are unitary. For a Q-system `Q` of `C` with
multiplication `m` and unit `i`, the object `F Q` with multiplication `F(m) F²` and unit `F(i) F¹`
is a Q-system of `D`. A bimodule `X` between Q-systems with actions `λ` and `ρ` is sent to the
bimodule `F X` with actions `F(λ) F²` and `F(ρ) F²`, and an intertwiner `f` to `F(f)`. On the
bimodules between two fixed Q-systems this is a dagger-preserving functor.

The Frobenius equations and the equation `m m† = 1` are transported separately, so that the
statements hold for dagger Frobenius objects as well as for Q-systems. The conditions on a morphism
of Q-systems involve `F²` and `F¹` only through their naturality, so its image is a morphism of
Q-systems also when `F²` and `F¹` are not unitary.

## Main declarations

* `CategoryTheory.Functor.daggerFrobeniusObj_obj`, `CategoryTheory.Functor.isQSystem_obj`: the
  image of a dagger Frobenius object is one, and the image of a Q-system is a Q-system.
* `CategoryTheory.Functor.isQSystemHom_map`, `CategoryTheory.Functor.isQSystemEquiv_map`: the image
  of a morphism, respectively a unitary equivalence, of Q-systems is one.
* `CategoryTheory.Functor.daggerFrobeniusBimod_mapBimod_obj`: the image of a dagger Frobenius
  bimodule is a dagger Frobenius bimodule.
* `CategoryTheory.Functor.mapDaggerFrobeniusBimod`: the functor on dagger Frobenius bimodules, which
  preserves daggers and is faithful when `F` is.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Construction 3.29, which applies a dagger 2-functor to
  Q-systems, their bimodules and intertwiners. The case of a 2-category with one object is that of
  a dagger tensor functor.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj Obj

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [DaggerCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.IsUnitaryMonoidal] [F.PreservesDagger]

/-! ### Q-systems -/

/-- The Frobenius equation `r†r = (r ⊗ 1)(1 ⊗ m†)` is preserved by `F`. -/
private theorem frobenius_right_map {X Q : C} {r : X ⊗ Q ⟶ X} {m : Q ⊗ Q ⟶ Q}
    (h : r ≫ dagger r = X ◁ dagger m ≫ (α_ X Q Q).inv ≫ r ▷ Q) :
    (LaxMonoidal.μ F X Q ≫ F.map r) ≫ dagger (LaxMonoidal.μ F X Q ≫ F.map r) =
      F.obj X ◁ dagger (LaxMonoidal.μ F Q Q ≫ F.map m) ≫ (α_ (F.obj X) (F.obj Q) (F.obj Q)).inv ≫
        (LaxMonoidal.μ F X Q ≫ F.map r) ▷ F.obj Q := by
  let := Functor.Monoidal.ofLaxMonoidal F
  simp only [dagger_comp, Functor.Monoidal.dagger_μ, ← Functor.map_dagger, Category.assoc,
    ← F.map_comp_assoc, h]
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerRight]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.map_dagger, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

/-- The Frobenius equation `l†l = (1 ⊗ l)(m† ⊗ 1)` is preserved by `F`. -/
private theorem frobenius_left_map {P X : C} {l : P ⊗ X ⟶ X} {m : P ⊗ P ⟶ P}
    (h : l ≫ dagger l = dagger m ▷ X ≫ (α_ P P X).hom ≫ P ◁ l) :
    (LaxMonoidal.μ F P X ≫ F.map l) ≫ dagger (LaxMonoidal.μ F P X ≫ F.map l) =
      dagger (LaxMonoidal.μ F P P ≫ F.map m) ▷ F.obj X ≫ (α_ (F.obj P) (F.obj P) (F.obj X)).hom ≫
        F.obj P ◁ (LaxMonoidal.μ F P X ≫ F.map l) := by
  let := Functor.Monoidal.ofLaxMonoidal F
  simp only [dagger_comp, Functor.Monoidal.dagger_μ, ← Functor.map_dagger, Category.assoc,
    ← F.map_comp_assoc, h]
  rw [F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_whiskerLeft]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    Functor.map_dagger, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable {P Q : C} [MonObj P] [MonObj Q]

/-- The image of a dagger Frobenius object is a dagger Frobenius object. -/
instance daggerFrobeniusObj_obj [DaggerFrobeniusObj Q] : DaggerFrobeniusObj (F.obj Q) where
  frobenius_right := F.frobenius_right_map (DaggerFrobeniusObj.frobenius_right Q)

/-- The image of a Q-system is a Q-system. -/
instance isQSystem_obj [IsQSystem Q] : IsQSystem (F.obj Q) where
  dagger_mul_comp_mul := by
    let := Functor.Monoidal.ofLaxMonoidal F
    simp only [obj.μ_def, dagger_comp, Functor.Monoidal.dagger_μ, ← Functor.map_dagger,
      Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp, IsQSystem.dagger_mul_comp_mul,
      F.map_id]

omit [F.IsUnitaryMonoidal] in
/-- The image of a morphism of Q-systems is a morphism of Q-systems. -/
instance isQSystemHom_map (f : P ⟶ Q) [IsQSystemHom f] : IsQSystemHom (F.map f) where
  whiskerRight_comp_pairing := by
    simp only [obj.μ_def, obj.η_def, dagger_comp, ← Functor.map_dagger, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp_assoc, IsQSystemHom.whiskerRight_comp_pairing]

omit [F.IsUnitaryMonoidal] in
/-- The image of a unitary equivalence of Q-systems is a unitary equivalence of Q-systems. -/
instance isQSystemEquiv_map (u : P ⟶ Q) [IsQSystemEquiv u] : IsQSystemEquiv (F.map u) where
  isUnitary := F.map_isUnitary (IsQSystemEquiv.isUnitary u)

/-! ### Bimodules between Q-systems -/

section Bimod

variable {P Q : Mon C}

/-- The image of a dagger Frobenius bimodule is a dagger Frobenius bimodule. -/
instance daggerFrobeniusBimod_mapBimod_obj (M : Bimod P Q) [DaggerFrobeniusBimod M] :
    DaggerFrobeniusBimod ((F.mapBimod P Q).obj M) where
  actLeft_comp_dagger_actLeft :=
    F.frobenius_left_map (DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft M)
  actRight_comp_dagger_actRight :=
    F.frobenius_right_map (DaggerFrobeniusBimod.actRight_comp_dagger_actRight M)

/-- A dagger tensor functor `F` sends dagger Frobenius bimodules to dagger Frobenius bimodules over
the images of the monoid objects. -/
-- Exposed because the type of `mapDaggerFrobeniusBimod_map_hom` uses the values on objects.
@[expose]
def mapDaggerFrobeniusBimod (P Q : Mon C) :
    ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q)) ⥤
      ObjectProperty.FullSubcategory
        (DaggerFrobeniusBimod (P := F.mapMon.obj P) (Q := F.mapMon.obj Q)) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F.mapBimod P Q) fun M =>
    have := M.property
    F.daggerFrobeniusBimod_mapBimod_obj M.obj

/-- The bimodule underlying `(F.mapDaggerFrobeniusBimod P Q).obj M`. -/
@[simp]
theorem mapDaggerFrobeniusBimod_obj_obj
    (M : ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))) :
    ((F.mapDaggerFrobeniusBimod P Q).obj M).obj = (F.mapBimod P Q).obj M.obj := (rfl)

/-- The morphism of bimodules underlying `(F.mapDaggerFrobeniusBimod P Q).map f`. -/
@[simp]
theorem mapDaggerFrobeniusBimod_map_hom
    {M N : ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := Q))} (f : M ⟶ N) :
    ((F.mapDaggerFrobeniusBimod P Q).map f).hom = (F.mapBimod P Q).map f.hom := (rfl)

/-- The functor on dagger Frobenius bimodules preserves daggers. -/
instance [DaggerMonoidalCategory C] [DaggerMonoidalCategory D] :
    (F.mapDaggerFrobeniusBimod P Q).PreservesDagger where
  map_dagger f := ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ (F.map_dagger f.hom.hom))

instance [F.Faithful] : (F.mapDaggerFrobeniusBimod P Q).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

end Bimod

end CategoryTheory.Functor
