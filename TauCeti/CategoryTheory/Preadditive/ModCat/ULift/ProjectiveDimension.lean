/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.Projective

import TauCeti.CategoryTheory.Preadditive.ModCat.Grothendieck

/-!
# Projective dimension under universe lifting of modules

For an essentially small source, the module-value lift preserves and reflects strict
projective-dimension bounds (`hasProjectiveDimensionLT_uliftFunctor_obj_iff`), hence preserves
projective dimension (`projectiveDimension_uliftFunctor_obj`). This lets us compare global
dimensions by computing the projective dimensions of cyclic modules in either value universe.
-/

public section

open CategoryTheory

noncomputable section

universe v u w t

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Lifting values preserves and reflects strict projective-dimension bounds when the source
is essentially small in the original module-value universe. -/
@[simp]
theorem hasProjectiveDimensionLT_uliftFunctor_obj_iff (M : ModCat.{w} C) (n : ℕ) :
    HasProjectiveDimensionLT (uliftFunctor.{w, v, u, t}.obj M) n ↔
      HasProjectiveDimensionLT M n :=
  (uliftFunctor.{w, v, u, t} (C := C)).hasProjectiveDimensionLT_obj_iff M n

/-- Lifting the values of a module preserves its projective dimension when the source is
essentially small in the original value universe. -/
@[simp]
theorem projectiveDimension_uliftFunctor_obj (M : ModCat.{w} C) :
    projectiveDimension (uliftFunctor.{w, v, u, t}.obj M) = projectiveDimension M :=
  le_antisymm
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_uliftFunctor_obj_iff.{v, u, w, t} M n).2)
    (projectiveDimension_le_projectiveDimension_iff.2 fun n ↦
      (hasProjectiveDimensionLT_uliftFunctor_obj_iff.{v, u, w, t} M n).1)

end TauCeti.ModCat
