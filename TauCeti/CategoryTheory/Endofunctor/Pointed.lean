/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# Algebras for pointed and coalgebras for copointed endofunctors

An algebra for a pointed endofunctor `(R, η)` is an endofunctor algebra whose structure map is a
retraction of the pointing `η`. Dually, a coalgebra for a copointed endofunctor `(L, ε)` has a
structure map which is a section of `ε`. No monad or comonad multiplication is assumed.

The forgetful functors to the base category are `PointedEndofunctor.Algebra.forget` and
`CopointedEndofunctor.Coalgebra.forget`; they are faithful and reflect isomorphisms. The identity
structures at the end of each section give concrete objects.
-/

public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- An algebra for a pointed endofunctor `(R, η)`: an object `X` with a retraction `R X ⟶ X`
of `η_X`. -/
structure PointedEndofunctor.Algebra (R : C ⥤ C) (η : 𝟭 C ⟶ R) where
  /-- The underlying object. -/
  obj : C
  /-- The structure map. -/
  str : R.obj obj ⟶ obj
  /-- The structure map is a retraction of the pointing. -/
  unit : η.app obj ≫ str = 𝟙 obj

attribute [reassoc (attr := simp)] PointedEndofunctor.Algebra.unit

namespace PointedEndofunctor.Algebra

variable {R : C ⥤ C} {η : 𝟭 C ⟶ R}

/-- A morphism of algebras for a pointed endofunctor commutes with the structure maps. -/
@[ext]
structure Hom (A B : PointedEndofunctor.Algebra R η) where
  /-- The underlying morphism. -/
  f : A.obj ⟶ B.obj
  /-- Compatibility with the two structure maps. -/
  comm : R.map f ≫ B.str = A.str ≫ f

attribute [reassoc (attr := simp)] Hom.comm

instance category : Category (PointedEndofunctor.Algebra R η) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, by simp⟩
  comp u v :=
    ⟨u.f ≫ v.f, by rw [Functor.map_comp, Category.assoc, v.comm, reassoc_of% u.comm]⟩
  id_comp u := Hom.ext (Category.id_comp u.f)
  comp_id u := Hom.ext (Category.comp_id u.f)
  assoc u v x := Hom.ext (Category.assoc u.f v.f x.f)

/-- Two morphisms of algebras are equal if their underlying morphisms are equal. -/
@[ext]
lemma hom_ext {A B : PointedEndofunctor.Algebra R η} {f g : A ⟶ B} (h : f.f = g.f) : f = g :=
  Hom.ext h

@[simp]
lemma id_f (A : PointedEndofunctor.Algebra R η) : (𝟙 A : A ⟶ A).f = 𝟙 A.obj :=
  rfl

@[simp]
lemma comp_f {A B D : PointedEndofunctor.Algebra R η} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).f = f.f ≫ g.f :=
  rfl

/-- An isomorphism of underlying objects that commutes with the structure maps is an isomorphism
of algebras for a pointed endofunctor. -/
def isoMk {A B : PointedEndofunctor.Algebra R η} (e : A.obj ≅ B.obj)
    (h : R.map e.hom ≫ B.str = A.str ≫ e.hom := by cat_disch) : A ≅ B where
  hom := { f := e.hom, comm := h }
  inv := { f := e.inv, comm := by simp [← cancel_mono e.hom, ← h, ← R.map_comp_assoc] }

/-- The forward morphism of `isoMk e h` has underlying morphism `e.hom`. -/
@[simp]
lemma isoMk_hom_f {A B : PointedEndofunctor.Algebra R η} (e : A.obj ≅ B.obj)
    (h : R.map e.hom ≫ B.str = A.str ≫ e.hom) : (isoMk e h).hom.f = e.hom :=
  (rfl)

/-- The inverse morphism of `isoMk e h` has underlying morphism `e.inv`. -/
@[simp]
lemma isoMk_inv_f {A B : PointedEndofunctor.Algebra R η} (e : A.obj ≅ B.obj)
    (h : R.map e.hom ≫ B.str = A.str ≫ e.hom) : (isoMk e h).inv.f = e.inv :=
  (rfl)

/-- The forgetful functor from algebras for a pointed endofunctor to the base category. -/
@[expose, simps]
def forget (R : C ⥤ C) (η : 𝟭 C ⟶ R) : PointedEndofunctor.Algebra R η ⥤ C where
  obj A := A.obj
  map f := f.f

/-- A morphism of algebras for a pointed endofunctor is determined by its underlying morphism. -/
instance forget_faithful : (forget R η).Faithful where
  map_injective h := hom_ext h

/-- A morphism of algebras for a pointed endofunctor is invertible if its underlying morphism is. -/
instance forget_reflects_iso : (forget R η).ReflectsIsomorphisms where
  reflects f (_ : IsIso f.f) := (isoMk (asIso f.f) f.comm).isIso_hom

/-- Every object carries the identity algebra for the identity pointed endofunctor. -/
@[expose]
def identity (X : C) : PointedEndofunctor.Algebra (𝟭 C) (𝟙 (𝟭 C)) where
  obj := X
  str := 𝟙 X
  unit := by simp

@[simp]
lemma identity_obj (X : C) : (identity X).obj = X :=
  rfl

@[simp]
lemma identity_str (X : C) : (identity X).str = 𝟙 X :=
  rfl

end PointedEndofunctor.Algebra

/-- A coalgebra for a copointed endofunctor `(L, ε)`: an object `X` with a section `X ⟶ L X`
of `ε_X`. -/
structure CopointedEndofunctor.Coalgebra (L : C ⥤ C) (ε : L ⟶ 𝟭 C) where
  /-- The underlying object. -/
  obj : C
  /-- The structure map. -/
  str : obj ⟶ L.obj obj
  /-- The structure map is a section of the copointing. -/
  counit : str ≫ ε.app obj = 𝟙 obj

attribute [reassoc (attr := simp)] CopointedEndofunctor.Coalgebra.counit

namespace CopointedEndofunctor.Coalgebra

variable {L : C ⥤ C} {ε : L ⟶ 𝟭 C}

/-- A morphism of coalgebras for a copointed endofunctor commutes with the structure maps. -/
@[ext]
structure Hom (A B : CopointedEndofunctor.Coalgebra L ε) where
  /-- The underlying morphism. -/
  f : A.obj ⟶ B.obj
  /-- Compatibility with the two structure maps. -/
  comm : A.str ≫ L.map f = f ≫ B.str

attribute [reassoc (attr := simp)] Hom.comm

instance category : Category (CopointedEndofunctor.Coalgebra L ε) where
  Hom := Hom
  id A := ⟨𝟙 A.obj, by simp⟩
  comp u v :=
    ⟨u.f ≫ v.f, by rw [Functor.map_comp, reassoc_of% u.comm, v.comm, Category.assoc]⟩
  id_comp u := Hom.ext (Category.id_comp u.f)
  comp_id u := Hom.ext (Category.comp_id u.f)
  assoc u v x := Hom.ext (Category.assoc u.f v.f x.f)

/-- Two morphisms of coalgebras are equal if their underlying morphisms are equal. -/
@[ext]
lemma hom_ext {A B : CopointedEndofunctor.Coalgebra L ε} {f g : A ⟶ B} (h : f.f = g.f) : f = g :=
  Hom.ext h

@[simp]
lemma id_f (A : CopointedEndofunctor.Coalgebra L ε) : (𝟙 A : A ⟶ A).f = 𝟙 A.obj :=
  rfl

@[simp]
lemma comp_f {A B D : CopointedEndofunctor.Coalgebra L ε} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).f = f.f ≫ g.f :=
  rfl

/-- An isomorphism of underlying objects that commutes with the structure maps is an isomorphism
of coalgebras for a copointed endofunctor. -/
def isoMk {A B : CopointedEndofunctor.Coalgebra L ε} (e : A.obj ≅ B.obj)
    (h : A.str ≫ L.map e.hom = e.hom ≫ B.str := by cat_disch) : A ≅ B where
  hom := { f := e.hom, comm := h }
  inv := { f := e.inv, comm := by simp [← cancel_epi e.hom, ← reassoc_of% h, ← L.map_comp] }

/-- The forward morphism of `isoMk e h` has underlying morphism `e.hom`. -/
@[simp]
lemma isoMk_hom_f {A B : CopointedEndofunctor.Coalgebra L ε} (e : A.obj ≅ B.obj)
    (h : A.str ≫ L.map e.hom = e.hom ≫ B.str) : (isoMk e h).hom.f = e.hom :=
  (rfl)

/-- The inverse morphism of `isoMk e h` has underlying morphism `e.inv`. -/
@[simp]
lemma isoMk_inv_f {A B : CopointedEndofunctor.Coalgebra L ε} (e : A.obj ≅ B.obj)
    (h : A.str ≫ L.map e.hom = e.hom ≫ B.str) : (isoMk e h).inv.f = e.inv :=
  (rfl)

/-- The forgetful functor from coalgebras for a copointed endofunctor to the base category. -/
@[expose, simps]
def forget (L : C ⥤ C) (ε : L ⟶ 𝟭 C) : CopointedEndofunctor.Coalgebra L ε ⥤ C where
  obj A := A.obj
  map f := f.f

/-- A morphism of coalgebras for a copointed endofunctor is determined by its underlying
morphism. -/
instance forget_faithful : (forget L ε).Faithful where
  map_injective h := hom_ext h

/-- A morphism of coalgebras for a copointed endofunctor is invertible if its underlying morphism
is. -/
instance forget_reflects_iso : (forget L ε).ReflectsIsomorphisms where
  reflects f (_ : IsIso f.f) := (isoMk (asIso f.f) f.comm).isIso_hom

/-- Every object carries the identity coalgebra for the identity copointed endofunctor. -/
@[expose]
def identity (X : C) : CopointedEndofunctor.Coalgebra (𝟭 C) (𝟙 (𝟭 C)) where
  obj := X
  str := 𝟙 X
  counit := by simp

@[simp]
lemma identity_obj (X : C) : (identity X).obj = X :=
  rfl

@[simp]
lemma identity_str (X : C) : (identity X).str = 𝟙 X :=
  rfl

end CopointedEndofunctor.Coalgebra

end CategoryTheory
