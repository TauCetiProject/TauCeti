/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Monoidal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax

/-!
# Lax monoidal functors as lax double functors

A lax monoidal functor gives a lax double functor between the associated monoidal double
categories. Conversely, evaluation at the unique tight object recovers a lax monoidal functor.
These constructions are inverse, including the unit and tensor comparison morphisms. An internal
monoid `A : Mon C` likewise gives a lax double functor `A.toLaxDoubleFunctor`, which is normal
iff the unit morphism `η[A.X]` is an isomorphism.

The tight category of `MonoidalDouble C` has one object and only its identity tight arrow.
Its cells are defined to be morphisms of `C`, so no additional action on cells with nonidentity
tight frames is needed.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, §2 and Definition 6.1.
-/

public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

open CategoryTheory MonoidalCategory
open TauCeti PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]
  {E : Type w₂} [Category.{v₂} E] [MonoidalCategory E]

namespace TauCeti.PrelaxDoubleFunctor

/-- Globular frame transport into a monoidal double category leaves the morphism unchanged. -/
@[simp]
theorem mapGlobular_monoidalDouble
    {D : Type*} [Category D] [PseudoDoubleCategory D]
    (F : PrelaxDoubleFunctor D (MonoidalDouble.{u₂} E))
    {a b : D} {m n : Loose a b} (α : Globular m n) :
    F.mapGlobular α = F.mapCell α := by
  simp only [mapGlobular_def, MonoidalDouble.cast_cell]

/-- Evaluate a prelax double functor at the unique tight object to recover its loose functor. -/
-- Keep the object and cell formulas computable in C and E; reuse mapHomFunctor for the laws.
-- Exposed so the types of the monoidal comparisons compute to the loose-arrow images.
@[expose]
def looseFunctor
    (F : PrelaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) : C ⥤ E where
  obj m := F.mapLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
  map α := F.mapCell (f := 𝟙 (MonoidalDouble.star C)) (g := 𝟙 (MonoidalDouble.star C)) α
  map_id m := by
    have h := (F.mapHomFunctor (MonoidalDouble.star C) (MonoidalDouble.star C)).map_id m
    dsimp only [mapHomFunctor] at h
    simpa only [LooseHom.id_def (a := MonoidalDouble.star C) (b := MonoidalDouble.star C),
      LooseHom.id_def (a := F.obj (MonoidalDouble.star C)) (b := F.obj (MonoidalDouble.star C)),
      MonoidalDouble.cellId_def, mapGlobular_monoidalDouble] using h
  map_comp α β := by
    have h := (F.mapHomFunctor (MonoidalDouble.star C) (MonoidalDouble.star C)).map_comp α β
    dsimp only [mapHomFunctor] at h
    simpa only [LooseHom.comp_def (a := MonoidalDouble.star C) (b := MonoidalDouble.star C),
      LooseHom.comp_def (a := F.obj (MonoidalDouble.star C)) (b := F.obj (MonoidalDouble.star C)),
      MonoidalDouble.vcomp_def, mapGlobular_monoidalDouble] using h

@[simp]
theorem looseFunctor_obj
    (F : PrelaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) (m : C) :
    F.looseFunctor.obj m =
      F.mapLoose (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m := (rfl)

@[simp]
theorem looseFunctor_map
    (F : PrelaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))
    {m n : C} (α : m ⟶ n) :
    F.looseFunctor.map α =
      F.mapCell (f := 𝟙 (MonoidalDouble.star C)) (g := 𝟙 (MonoidalDouble.star C)) α := (rfl)

end TauCeti.PrelaxDoubleFunctor

namespace CategoryTheory.LaxMonoidalFunctor

/-- Regard a lax monoidal functor as a lax double functor on monoidal double categories. -/
-- Exposed so loose-arrow and cell types compute to the monoidal functor's objects and morphisms.
@[expose]
def toLaxDoubleFunctor (F : LaxMonoidalFunctor C E) :
    LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E) where
  toFunctor := (Functor.const _).obj (MonoidalDouble.star E)
  mapLoose m := F.obj m
  mapCell α := F.toFunctor.map α
  mapCell_id m := by simp
  mapCell_vcomp α β _ _ := F.toFunctor.map_comp α β
  mapUnit _ := Functor.LaxMonoidal.ε F.toFunctor
  mapComp m n := Functor.LaxMonoidal.μ F.toFunctor m n
  mapUnit_naturality _ := by
    simp only [MonoidalDouble.unitCell_def, MonoidalDouble.vcomp_def]
    exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (fun α ↦ Functor.LaxMonoidal.ε F.toFunctor ≫ α)
        (F.toFunctor.map_id (𝟙_ C)).symm))
  mapComp_naturality α β := Functor.LaxMonoidal.μ_natural F.toFunctor α β
  mapComp_assoc m n p := by
    simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerLeft,
      MonoidalDouble.globular_whiskerRight, PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
      MonoidalDouble.associator_def]
    exact Functor.LaxMonoidal.associativity F.toFunctor m n p
  mapUnit_left m := by
    simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerRight,
      PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
      MonoidalDouble.leftUnitor_def]
    exact (Functor.LaxMonoidal.left_unitality F.toFunctor m).symm
  mapUnit_right m := by
    simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerLeft,
      PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
      MonoidalDouble.rightUnitor_def]
    exact (Functor.LaxMonoidal.right_unitality F.toFunctor m).symm

@[simp]
theorem toLaxDoubleFunctor_obj (F : LaxMonoidalFunctor C E) (a : MonoidalDouble.{u₁} C) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).obj a = MonoidalDouble.star E := (rfl)

@[simp]
theorem toLaxDoubleFunctor_map (F : LaxMonoidalFunctor C E)
    {a b : MonoidalDouble.{u₁} C} (f : a ⟶ b) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).map f =
        𝟙 (MonoidalDouble.star E) := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapLoose (F : LaxMonoidalFunctor C E)
    {a b : MonoidalDouble.{u₁} C} (m : Loose a b) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapLoose m = F.obj m := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapCell (F : LaxMonoidalFunctor C E)
    {a b c d : MonoidalDouble.{u₁} C} {m : Loose a b} {n : Loose c d}
    {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapCell α = F.toFunctor.map α := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapUnit (F : LaxMonoidalFunctor C E) (a : MonoidalDouble.{u₁} C) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapUnit a =
      Functor.LaxMonoidal.ε F.toFunctor := (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapComp (F : LaxMonoidalFunctor C E)
    {a b c : MonoidalDouble.{u₁} C} (m : Loose a b) (n : Loose b c) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).mapComp m n =
      Functor.LaxMonoidal.μ F.toFunctor m n := (rfl)

/-- The monoidal identity functor induces the identity double functor. -/
@[simp]
theorem toLaxDoubleFunctor_id :
    ((of (𝟭 C)).toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₁} C)) =
        LaxDoubleFunctor.id (MonoidalDouble.{u₁} C) := by
  apply LaxDoubleFunctor.hext
  · apply PrelaxDoubleFunctor.hext
    · exact Functor.hext (fun _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _))
    · intro a b m
      rfl
    · intro a b c d m n f g α
      rfl
  · intro a
    rfl
  · intro a b c m n
    rfl

variable {K : Type w₃} [Category.{v₃} K] [MonoidalCategory K]

/-- The double construction preserves composition, including the lax comparison cells. -/
-- Use explicit rewriting: the intermediate tight universe occurs only on the right-hand side.
theorem toLaxDoubleFunctor_comp (F : LaxMonoidalFunctor C E) (G : LaxMonoidalFunctor E K) :
    ((of (F.toFunctor ⋙ G.toFunctor)).toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₃} K)) =
        (F.toLaxDoubleFunctor : LaxDoubleFunctor
          (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).comp G.toLaxDoubleFunctor := by
  apply LaxDoubleFunctor.hext
  · rfl
  · intro a
    apply heq_of_eq
    rw [LaxDoubleFunctor.comp_mapUnit]
    -- The intermediate tight object is the unique object of the monoidal double.
    erw [MonoidalDouble.globular_comp, PrelaxDoubleFunctor.mapGlobular_monoidalDouble]
    rfl
  · intro a b c m n
    apply heq_of_eq
    rw [LaxDoubleFunctor.comp_mapComp]
    -- Identify globular composition in the target with composition in K.
    erw [MonoidalDouble.globular_comp, PrelaxDoubleFunctor.mapGlobular_monoidalDouble]
    rfl

end CategoryTheory.LaxMonoidalFunctor

namespace TauCeti.LaxDoubleFunctor

variable (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E))

/-- Recover a bundled lax monoidal functor from a lax double functor of monoidal doubles. -/
-- Exposed so its underlying functor and comparison data compute in transformation types.
@[expose]
def toLaxMonoidalFunctor : LaxMonoidalFunctor C E :=
  let inst : F.toPrelaxDoubleFunctor.looseFunctor.LaxMonoidal :=
    Functor.LaxMonoidal.ofTensorHom
      (F.mapUnit (MonoidalDouble.star C))
      (fun m n ↦ F.mapComp (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
        (c := MonoidalDouble.star C) m n)
      (fun α β ↦ F.mapComp_naturality α β)
      (fun m n p ↦ by
        have h := F.mapComp_assoc (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
          (c := MonoidalDouble.star C) (d := MonoidalDouble.star C) m n p
        simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerLeft,
          MonoidalDouble.globular_whiskerRight, PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
          MonoidalDouble.associator_def, ← tensorHom_id, ← id_tensorHom] at h
        exact h)
      (fun m ↦ by
        have h := F.mapUnit_left (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
        simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerRight,
          PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
          MonoidalDouble.leftUnitor_def, ← tensorHom_id] at h
        exact h.symm)
      (fun m ↦ by
        have h := F.mapUnit_right (a := MonoidalDouble.star C) (b := MonoidalDouble.star C) m
        simp only [MonoidalDouble.globular_comp, MonoidalDouble.globular_whiskerLeft,
          PrelaxDoubleFunctor.mapGlobular_monoidalDouble,
          MonoidalDouble.rightUnitor_def, ← id_tensorHom] at h
        exact h.symm)
  ⟨F.toPrelaxDoubleFunctor.looseFunctor, inst⟩

@[simp]
theorem toLaxMonoidalFunctor_toFunctor : F.toLaxMonoidalFunctor.toFunctor =
      F.toPrelaxDoubleFunctor.looseFunctor :=
  (rfl)

@[simp]
theorem toLaxMonoidalFunctor_ε :
    Functor.LaxMonoidal.ε F.toLaxMonoidalFunctor.toFunctor = F.mapUnit (MonoidalDouble.star C) :=
  (rfl)

@[simp]
theorem toLaxMonoidalFunctor_μ (m n : C) :
    Functor.LaxMonoidal.μ F.toLaxMonoidalFunctor.toFunctor m n =
      F.mapComp (a := MonoidalDouble.star C) (b := MonoidalDouble.star C)
        (c := MonoidalDouble.star C) m n := (rfl)

end TauCeti.LaxDoubleFunctor

namespace CategoryTheory.LaxMonoidalFunctor

/-- Passing to monoidal double categories and back recovers the entire lax monoidal functor. -/
@[simp]
theorem toLaxDoubleFunctor_toLaxMonoidalFunctor (F : LaxMonoidalFunctor C E) :
    (F.toLaxDoubleFunctor : LaxDoubleFunctor
      (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)).toLaxMonoidalFunctor = F := by
  -- ofTensorHom copies the unit and tensorator; coherence fields agree by proof irrelevance.
  cases F
  rfl

end CategoryTheory.LaxMonoidalFunctor

namespace TauCeti.LaxDoubleFunctor

/-- Recovering the monoidal functor loses no data, since all tight objects and frames are unique. -/
@[simp]
theorem toLaxMonoidalFunctor_toLaxDoubleFunctor
    (F : LaxDoubleFunctor (MonoidalDouble.{u₁} C) (MonoidalDouble.{u₂} E)) :
    F.toLaxMonoidalFunctor.toLaxDoubleFunctor = F := by
  apply LaxDoubleFunctor.hext
  · apply PrelaxDoubleFunctor.hext
    · apply Functor.hext
      · intro a
        exact Subsingleton.elim _ _
      · intro a b f
        exact heq_of_eq (Subsingleton.elim _ _)
    · intro a b m
      obtain rfl := Unique.eq_default a
      obtain rfl := Unique.eq_default b
      exact heq_of_eq (F.toPrelaxDoubleFunctor.looseFunctor_obj m)
    · intro a b c d m n f g α
      obtain rfl := Unique.eq_default a
      obtain rfl := Unique.eq_default b
      obtain rfl := Unique.eq_default c
      obtain rfl := Unique.eq_default d
      obtain rfl : f = 𝟙 default := Subsingleton.elim _ _
      obtain rfl : g = 𝟙 default := Subsingleton.elim _ _
      exact heq_of_eq (F.toPrelaxDoubleFunctor.looseFunctor_map α)
  · intro a
    obtain rfl := Unique.eq_default a
    exact heq_of_eq F.toLaxMonoidalFunctor_ε
  · intro a b c m n
    obtain rfl := Unique.eq_default a
    obtain rfl := Unique.eq_default b
    obtain rfl := Unique.eq_default c
    exact heq_of_eq (F.toLaxMonoidalFunctor_μ m n)

end TauCeti.LaxDoubleFunctor

namespace CategoryTheory.Mon

open scoped MonoidalCategory MonObj

variable {C : Type w₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The lax double functor between monoidal double categories induced by an internal monoid
`A : Mon C`, via the equivalence between internal monoids in `C` and lax monoidal functors out of
`Discrete PUnit`. -/
-- Exposed so `mapLoose` computes to `A.X` in the types of
-- `toLaxDoubleFunctor_mapCell`/`mapUnit`/`mapComp`.
@[expose] noncomputable def toLaxDoubleFunctor (A : Mon C) :
    LaxDoubleFunctor (MonoidalDouble.{u₁} (Discrete PUnit.{w₂ + 1})) (MonoidalDouble.{u₂} C) :=
  ((EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal.{w₂} C).obj A).toLaxDoubleFunctor

@[simp]
theorem toLaxDoubleFunctor_mapLoose (A : Mon C)
    (a b : MonoidalDouble.{u₁} (Discrete PUnit.{w₂ + 1})) (m : Loose a b) :
    (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapLoose m = A.X :=
  (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapCell (A : Mon C)
    {a b c d : MonoidalDouble.{u₁} (Discrete PUnit.{w₂ + 1})}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapCell α = 𝟙 A.X :=
  (rfl)

@[simp]
theorem toLaxDoubleFunctor_mapUnit (A : Mon C)
    (a : MonoidalDouble.{u₁} (Discrete PUnit.{w₂ + 1})) :
    (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapUnit a = η[A.X] := by
  dsimp only [toLaxDoubleFunctor, LaxMonoidalFunctor.toLaxDoubleFunctor_mapUnit,
    EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal]
  exact EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj_ε.{v₁, w₁, w₂} A

@[simp]
theorem toLaxDoubleFunctor_mapComp (A : Mon C)
    {a b c : MonoidalDouble.{u₁} (Discrete PUnit.{w₂ + 1})}
    (m : Loose a b) (n : Loose b c) :
    (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).mapComp m n = μ[A.X] := by
  dsimp only [toLaxDoubleFunctor, LaxMonoidalFunctor.toLaxDoubleFunctor_mapComp,
    EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal]
  exact EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj_μ.{v₁, w₁, w₂} A m n

/-- `A.toLaxDoubleFunctor` is normal if and only if the unit morphism `η[A.X] : 𝟙_ C ⟶ A.X`
is an isomorphism in `C`. -/
theorem isNormal_toLaxDoubleFunctor_iff (A : Mon C) :
    (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).IsNormal ↔ IsIso (η[A.X]) := by
  constructor
  · intro h
    have hi := h.isIsoCell_mapUnit default
    rw [MonoidalDouble.isIsoCell_iff, toLaxDoubleFunctor_mapUnit] at hi
    exact hi
  · intro h
    refine ⟨fun a => ?_⟩
    rw [MonoidalDouble.isIsoCell_iff, toLaxDoubleFunctor_mapUnit]
    exact h

/-- If `A.X` is not isomorphic to `𝟙_ C`, then `A.toLaxDoubleFunctor` is not normal. -/
theorem not_isNormal_toLaxDoubleFunctor (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ (A.toLaxDoubleFunctor.{u₁, u₂, v₁, w₁, w₂}).IsNormal := by
  intro hn
  have : IsIso (η[A.X]) := (A.isNormal_toLaxDoubleFunctor_iff.{u₁, u₂, v₁, w₁, w₂}).mp hn
  exact h.false (asIso η[A.X]).symm

end CategoryTheory.Mon
