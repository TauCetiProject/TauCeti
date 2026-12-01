/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Internal gradings of linear categories

`TauCeti.HomGrading` equips the morphism modules of a linear category with internal
integer gradings. Identities have degree zero and composition adds degrees. The underlying
category retains all morphisms; `HomGrading.DegreeZero` selects the degree-zero morphisms.
In particular, forgetting the grading and selecting degree zero are different operations.

Degree-preserving functors restrict to the degree-zero categories, preserving additivity
and linearity. A graded algebra gives a one-object example. These data also allow formal
shifts of objects, whose degree-zero morphisms may have nonzero degree in the original category.
-/

universe v u v' u' w

public section

namespace TauCeti

open CategoryTheory


variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- Internal gradings of the morphism modules, compatible with identities and composition.
The coefficient ring `k` acts in degree zero; additional graded coefficient actions can be
specified on the same underlying morphism modules. -/
@[ext]
structure HomGrading where
  /-- The full internal grading of each morphism module. -/
  hom : ∀ X Y : C, InternalGrading k (X ⟶ Y) ℤ
  /-- Identity morphisms have degree zero. -/
  id_mem : ∀ X, 𝟙 X ∈ (hom X X).piece 0
  /-- Composition adds degrees, without a sign. -/
  comp_mem : ∀ {X Y Z : C} {p q : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z},
    f ∈ (hom X Y).piece p → g ∈ (hom Y Z).piece q →
      f ≫ g ∈ (hom X Z).piece (p + q)

namespace HomGrading

variable {k C} (G : HomGrading k C)

/-- Composition has any degree equal to the sum of the degrees of its factors. -/
theorem comp_mem_of_eq {X Y Z : C} {p q r : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : f ∈ (G.hom X Y).piece p) (hg : g ∈ (G.hom Y Z).piece q)
    (h : p + q = r) : f ≫ g ∈ (G.hom X Z).piece r :=
  h ▸ G.comp_mem hf hg

/-- The inverse of a homogeneous isomorphism has the opposite degree. -/
theorem inv_mem_of_hom_mem {X Y : C} {a : ℤ} (e : X ≅ Y)
    (h : e.hom ∈ (G.hom X Y).piece (-a)) : e.inv ∈ (G.hom Y X).piece a := by
  have hf : LinearMap.IsHomogeneous (CategoryTheory.Linear.leftComp k X e.hom)
      (G.hom Y X).piece (G.hom X X).piece (-a) := by
    rw [LinearMap.isHomogeneous_def]
    intro p f hf
    simpa only [CategoryTheory.Linear.leftComp_apply, add_comm] using G.comp_mem h hf
  apply hf.mem_of_injective (fun _ _ hfg ↦ (cancel_epi e.hom).mp hfg)
  simpa using G.id_mem X

/-- The objects of the degree-zero category associated to an internally graded category. -/
@[ext]
structure DegreeZero (G : HomGrading k C) where
  /-- The underlying object. -/
  obj : C

instance : Category G.DegreeZero where
  Hom X Y := (G.hom X.obj Y.obj).piece 0
  id X := ⟨𝟙 X.obj, G.id_mem X.obj⟩
  comp f g := ⟨f.val ≫ g.val, by simpa using G.comp_mem f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

instance : Preadditive G.DegreeZero where
  homGroup X Y := inferInstanceAs (AddCommGroup ((G.hom X.obj Y.obj).piece 0))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance : Linear k G.DegreeZero where
  homModule X Y := inferInstanceAs (Module k ((G.hom X.obj Y.obj).piece 0))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

namespace DegreeZero

/-- The underlying identity in the degree-zero category is the original identity. -/
@[simp] theorem val_id (X : G.DegreeZero) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj := (rfl)

/-- Degree-zero composition is the original composition. -/
@[simp] theorem val_comp {X Y Z : G.DegreeZero} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := (rfl)

/-- Degree-zero addition is the original addition. -/
@[simp] theorem val_add {X Y : G.DegreeZero} (f g : X ⟶ Y) :
    (f + g).val = f.val + g.val := (rfl)

/-- Degree-zero scalar multiplication is the original scalar multiplication. -/
@[simp] theorem val_smul {X Y : G.DegreeZero} (r : k) (f : X ⟶ Y) :
    (r • f).val = r • f.val := (rfl)

end DegreeZero

/-- Selecting degree zero includes faithfully into the category of all morphisms. -/
@[expose, implicit_reducible] def forget : G.DegreeZero ⥤ C where
  obj X := X.obj
  map f := f.val

@[simp] theorem forget_obj (X : G.DegreeZero) : G.forget.obj X = X.obj := (rfl)

@[simp] theorem forget_map {X Y : G.DegreeZero} (f : X ⟶ Y) : G.forget.map f = f.val := (rfl)

instance : G.forget.Faithful where
  map_injective h := Subtype.ext (by simpa [forget] using h)

instance : G.forget.Additive where
  map_add := rfl

instance : G.forget.Linear k where
  map_smul _ _ := rfl

variable (k) in
/-- A graded algebra, viewed as the internally graded one-object linear category.
Composition in `SingleObj` is multiplication in reverse order. -/
noncomputable def singleObj {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] : HomGrading k (SingleObj A) where
  hom _ _ := InternalGrading.ofDecomposition 𝒜
  id_mem _ := by
    simpa only [InternalGrading.ofDecomposition_piece, SingleObj.id_as_one] using
      SetLike.one_mem_graded 𝒜
  comp_mem hf hg := by
    simpa only [InternalGrading.ofDecomposition_piece, SingleObj.comp_as_mul, add_comm] using
      SetLike.mul_mem_graded hg hf

/-- The homogeneous pieces of the one-object example are the original algebra pieces. -/
@[simp] theorem singleObj_hom_piece {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (X Y : SingleObj A) (p : ℤ) :
    ((singleObj k 𝒜).hom X Y).piece p = 𝒜 p := by simp [singleObj]

end HomGrading
end TauCeti

open TauCeti

namespace CategoryTheory.Functor

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [CategoryTheory.Linear k D]
  (F : C ⥤ D) (G : HomGrading k C) (H : HomGrading k D)
  (hF : ∀ {X Y : C} {p : ℤ} {f : X ⟶ Y},
    f ∈ (G.hom X Y).piece p → F.map f ∈ (H.hom (F.obj X) (F.obj Y)).piece p)

/-- Restrict a degree-preserving functor to the degree-zero categories. -/
@[expose, implicit_reducible]
def mapDegreeZero : G.DegreeZero ⥤ H.DegreeZero where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.val, hF f.property⟩
  map_id X := Subtype.ext (F.map_id X.obj)
  map_comp f g := Subtype.ext (F.map_comp f.val g.val)

@[simp] theorem mapDegreeZero_obj (X : G.DegreeZero) :
    (F.mapDegreeZero G H hF).obj X = ⟨F.obj X.obj⟩ := (rfl)

@[simp] theorem mapDegreeZero_map_val {X Y : G.DegreeZero} (f : X ⟶ Y) :
    ((F.mapDegreeZero G H hF).map f).val = F.map f.val := (rfl)

instance [F.Additive] : (F.mapDegreeZero G H hF).Additive where
  map_add := Subtype.ext F.map_add

instance [F.Linear k] : (F.mapDegreeZero G H hF).Linear k where
  map_smul f c := Subtype.ext (F.map_smul c f.val)

end CategoryTheory.Functor
