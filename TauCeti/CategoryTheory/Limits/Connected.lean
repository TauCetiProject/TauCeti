/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Connected

/-!
# Connected limits and products on the right

The braiding transfers Mathlib's preservation result for products on the left
to products on the right.
-/

public section

namespace CategoryTheory

open Limits

universe u v

/-- Taking the product with a fixed right factor preserves limits of connected shape.
For the empty shape this can fail, since the product of a terminal object with `S`
is isomorphic to `S`. -/
lemma prod_flip_preservesConnectedLimits {J : Type u} [SmallCategory J] [IsConnected J]
    {C : Type v} [Category.{u} C] [HasBinaryProducts C] (S : C) :
    PreservesLimitsOfShape J (prod.functor.flip.obj S) :=
  let swap : prod.functor.obj S ≅ prod.functor.flip.obj S :=
    NatIso.ofComponents (fun X => prod.braiding S X) (fun f ↦ braid_natural (𝟙 S) f)
  (preservesLimitsOfShape_iff_of_natIso (J := J) swap).mp (prod_preservesConnectedLimits S)

end CategoryTheory
