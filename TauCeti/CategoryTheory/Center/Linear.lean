/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Linear

/-!
# The centre of a preadditive or linear category and its scalar action

Mathlib makes the centre `CatCenter C` of a preadditive category `C` a ring and records that it is
commutative (`IsMulCommutative (CatCenter C)`). This file bundles the two into a `CommRing`
instance. For an `R`-linear category `C`, Mathlib's ring morphism `Linear.toCatCenter R C`,
`a ↦ (a • 𝟙 X)_X`, then makes `CatCenter C` an `R`-algebra.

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

variable (R : Type w) [CommRing R] [Linear R C]

/-- The centre of an `R`-linear category is an `R`-algebra: `a : R` acts on every object as the
scalar `a` (Mathlib's `CategoryTheory.Linear.toCatCenter`). -/
instance instAlgebra : Algebra R (CatCenter C) :=
  (Linear.toCatCenter R C).toAlgebra

variable {R}

/-- The image of `a : R` in the centre acts on every object `X` as `a • 𝟙 X`.

This is not a simp lemma: categories of concrete objects state the action on elements instead. -/
lemma algebraMap_app (a : R) (X : C) :
    (algebraMap R (CatCenter C) a).app X = a • 𝟙 X :=
  rfl

end CategoryTheory.CatCenter
