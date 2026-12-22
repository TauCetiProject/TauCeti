/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Augmented simplicial commutative algebras as augmented simplicial rings

An augmented simplicial commutative algebra over a commutative ring `A` has an underlying augmented
simplicial commutative ring, obtained by forgetting the algebra structures degreewise
(`CategoryTheory.SimplicialObject.Augmented.toCommRingCat`). This lets augmented simplicial
algebras over different base rings be compared by morphisms of augmented simplicial rings.
-/

public section

open CategoryTheory

universe u

namespace CategoryTheory.SimplicialObject.Augmented

variable (A : Type u) [CommRing A]

/-- The underlying augmented simplicial commutative ring of an augmented simplicial algebra. -/
abbrev toCommRingCat : SimplicialObject.Augmented (CommAlgCat.{u} A) ⥤
    SimplicialObject.Augmented CommRingCat.{u} :=
  (SimplicialObject.Augmented.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u})

/-- In each degree, the augmentation of the underlying augmented simplicial ring is the ring
homomorphism underlying the augmentation of the simplicial algebra. -/
lemma toCommRingCat_obj_hom_app (P : SimplicialObject.Augmented (CommAlgCat.{u} A))
    (n : SimplexCategoryᵒᵖ) :
    ((toCommRingCat A).obj P).hom.app n =
      (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).map (P.hom.app n) :=
  -- Whiskering composes with the identity which compares the two constant simplicial objects.
  Category.comp_id _

end CategoryTheory.SimplicialObject.Augmented
