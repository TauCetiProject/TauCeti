/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Morphisms out of one-point schemes are affine

A morphism out of a scheme with at most one point is affine
(`AlgebraicGeometry.isAffineHom_of_subsingleton`), since the inverse image of an open is empty or
everything. The target need not have affine diagonal. For a point `s` of a scheme `S` this applies
to `Spec κ(s) ⟶ S`, and to `Spec K ⟶ S` for every field `K`.
-/

public section

namespace AlgebraicGeometry

universe u

/-- A morphism out of a scheme with at most one point is affine: the inverse image of an open is
empty or everything. This applies to `Spec κ(s) ⟶ S` and to `Spec K ⟶ S` for a field `K`. -/
instance isAffineHom_of_subsingleton {X Y : Scheme.{u}} [Subsingleton X] (f : X ⟶ Y) :
    IsAffineHom f :=
  ⟨fun _ _ ↦ .of_subsingleton Set.subsingleton_of_subsingleton⟩

end AlgebraicGeometry
