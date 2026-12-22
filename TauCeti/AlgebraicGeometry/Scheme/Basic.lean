/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Basic facts about morphisms of schemes

Basic facts about the underlying spaces and global section maps of morphisms of schemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.image_comp`: the image under a composite is the image of the
  image.
* `AlgebraicGeometry.Scheme.Hom.appTop_hom_eq_comp`: a commuting triangle induces the opposite
  commuting triangle of global section rings.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}}

/-- The image of a set under a composite of morphisms of schemes is the image of its image. -/
theorem image_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : Set X) : (f ≫ g) '' s = g '' (f '' s) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.image_comp]

/-- A commuting triangle of schemes induces the opposite triangle of global section rings. -/
lemma appTop_hom_eq_comp {p : Z ⟶ Y} {f : Y ⟶ X} {q : Z ⟶ X} (h : p ≫ f = q) :
    q.appTop.hom = p.appTop.hom.comp f.appTop.hom := by
  rw [← h, comp_appTop, CommRingCat.hom_comp]

end AlgebraicGeometry.Scheme.Hom
