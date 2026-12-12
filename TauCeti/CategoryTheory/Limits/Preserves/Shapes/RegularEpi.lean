/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Preservation of regular epimorphisms

A functor preserving coequalizers carries the presenting coequalizer of a regular epimorphism
to a presentation of its image.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {X Y : C}

/-- A functor preserving coequalizers preserves regular epimorphisms. -/
instance Functor.isRegularEpi_map (F : C ⥤ D) [PreservesColimitsOfShape WalkingParallelPair F]
    (f : X ⟶ Y) [IsRegularEpi f] : IsRegularEpi (F.map f) :=
  isRegularEpi_of_regularEpi (Cofork.IsColimit.regularEpi
    (isColimitCoforkMapOfIsColimit F (IsRegularEpi.w f) (IsRegularEpi.isColimit f)))

end CategoryTheory
