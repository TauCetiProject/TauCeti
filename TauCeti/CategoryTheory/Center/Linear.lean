/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The centre of a preadditive or linear category and its scalar action

Mathlib makes the centre `CatCenter C` of a preadditive category `C` a ring and records that it is
commutative (`IsMulCommutative (CatCenter C)`). This file bundles the two into a `CommRing`
instance. For an `R`-linear category `C`, the centre is the endomorphism ring of the identity
functor in the `R`-linear category `C ⥤ C`, so Mathlib makes it an `R`-module, and for a
commutative semiring `R` an `R`-algebra (`CategoryTheory.Linear.instAlgebraEnd`), in which `a : R`
acts on every object as the scalar `a`. The lemmas `CatCenter.app_smul` and
`CatCenter.algebraMap_app` evaluate scalar multiples and scalars on an object. The evaluation at an
object is the homomorphism of algebras `CatCenter.appAlgHom`.

Conversely, every preadditive category is linear over its centre. Mathlib's `CatCenter.smul_eq`
uses postcomposition, whereas `Linear.ofRingMorphism` uses precomposition. We use naturality to
transport the module structure along the identity, preserving the existing action on morphisms
definitionally.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.CatCenter

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The centre of a preadditive category is a commutative ring. -/
instance instCommRing : CommRing (CatCenter C) where
  mul_comm := mul_comm'

/-- The canonical linear structure over the centre, with scalar action by postcomposition. -/
instance instLinear : Linear (CatCenter C) C where
  homModule X Y := by
    letI := Linear.homModuleOfRingMorphism (RingHom.id (CatCenter C)) X Y
    exact Function.Injective.module (CatCenter C) (AddMonoidHom.id (X ⟶ Y))
      Function.injective_id (fun z f ↦ z.naturality f)
  smul_comp X Y Z z f g := by rw [smul_eq', smul_eq', Category.assoc]
  comp_smul X Y Z f z g := by rw [smul_eq, smul_eq, Category.assoc]

variable {R : Type w}

/-- A scalar multiple of an element of the centre acts on every object `X` as the scalar multiple
of its component at `X`. -/
@[simp]
lemma app_smul [Semiring R] [Linear R C] (r : R) (z : CatCenter C) (X : C) :
    (r • z).app X = r • z.app X := by
  rw [CatCenter.app, End.smul_asHom, NatTrans.app_smul]

/-- The image of `a : R` in the centre acts on every object `X` as `a • 𝟙 X`.

This is not a simp lemma: categories of concrete objects state the action on elements instead. -/
lemma algebraMap_app [CommSemiring R] [Linear R C] (a : R) (X : C) :
    (algebraMap R (CatCenter C) a).app X = a • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one, app_smul, app_one]

end CategoryTheory.CatCenter

end

public section

namespace CategoryTheory

/-- Evaluation at an object is a linear functor on the category of functors. -/
instance evaluation_obj_linear {R J C : Type*} [Semiring R] [Category* J] [Category* C]
    [Preadditive C] [Linear R C] (j : J) : ((evaluation J C).obj j).Linear R where
  map_smul _ _ := NatTrans.app_smul _ _ _

namespace CatCenter

variable {R : Type w} {C : Type u} [Category.{v} C] [Preadditive C]

/-- The action of the centre of a linear category on an object, as a homomorphism of algebras. -/
def appAlgHom (R : Type w) [CommSemiring R] [Linear R C] (X : C) : CatCenter C →ₐ[R] End X :=
  ((evaluation C C).obj X).mapEndAlgHom R (𝟭 C)

@[simp]
theorem appAlgHom_asHom [CommSemiring R] [Linear R C] (X : C) (z : CatCenter C) :
    (appAlgHom R X z).asHom = z.app X :=
  ((evaluation C C).obj X).mapEndAlgHom_asHom R (𝟭 C) z

end CatCenter

end CategoryTheory
