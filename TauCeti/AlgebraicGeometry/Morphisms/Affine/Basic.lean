/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Criteria for affine morphisms and affine schemes

A morphism out of a scheme with at most one point is affine
(`AlgebraicGeometry.isAffineHom_of_subsingleton`), since the inverse image of an open is empty or
everything. The target need not have affine diagonal. For a point `s` of a scheme `S` this applies
to `Spec κ(s) ⟶ S`, and to `Spec K ⟶ S` for every field `K`.

If the range of an affine morphism lies in an affine open, then its source is affine
(`AlgebraicGeometry.IsAffineOpen.isAffine_of_range_subset`).
-/

public section

namespace AlgebraicGeometry

universe u

/-- A morphism out of a scheme with at most one point is affine: the inverse image of an open is
empty or everything. This applies to `Spec κ(s) ⟶ S` and to `Spec K ⟶ S` for a field `K`. -/
instance isAffineHom_of_subsingleton {X Y : Scheme.{u}} [Subsingleton X] (f : X ⟶ Y) :
    IsAffineHom f :=
  ⟨fun _ _ ↦ .of_subsingleton Set.subsingleton_of_subsingleton⟩

/-- If the range of an affine morphism lies in an affine open, then its source is affine. -/
theorem IsAffineOpen.isAffine_of_range_subset {X Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) (f : X ⟶ Y) [IsAffineHom f] (hf : Set.range f ⊆ U) : IsAffine X := by
  have htop := (f.preimage_eq_top_iff_range_subset U).mpr hf
  -- `IsAffineOpen ⊤` is by definition `IsAffine ↑⊤`.
  have : IsAffine (⊤ : X.Opens) := (htop ▸ hU.preimage f : IsAffineOpen (⊤ : X.Opens))
  exact .of_isIso X.topIso.inv

end AlgebraicGeometry
