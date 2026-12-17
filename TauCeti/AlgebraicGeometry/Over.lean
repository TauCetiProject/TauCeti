/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Properties of schemes viewed over a base

The bundled object `X.asOver S` retains local finite type of the structure morphism and
compactness of the underlying scheme. The instances below transfer these properties from
the unbundled scheme and its structure morphism.

The canonical residue-field point at `t` also lifts to a morphism over the base.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- The canonical residue-field point of `T`, viewed as a morphism over the same base. -/
noncomputable def fromSpecResidueFieldOver {S : Scheme.{u}} (T : CategoryTheory.Over S)
    (t : T.left) : CategoryTheory.Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
  CategoryTheory.Over.homMk _ rfl

/-- The underlying morphism of the residue-field point over the base. -/
@[simp]
theorem fromSpecResidueFieldOver_left {S : Scheme.{u}} (T : CategoryTheory.Over S)
    (t : T.left) : (fromSpecResidueFieldOver T t).left = T.left.fromSpecResidueField t :=
  (rfl)

/-- The image of the residue-field point over the base contains the original point. -/
theorem mem_range_fromSpecResidueFieldOver {S : Scheme.{u}} (T : CategoryTheory.Over S)
    (t : T.left) : t ∈ Set.range (fromSpecResidueFieldOver T t).left := by
  rw [fromSpecResidueFieldOver_left, Scheme.range_fromSpecResidueField]
  exact Set.mem_singleton t

variable (X S : Scheme.{u}) [X.Over S]

/-- Viewing a scheme over its base preserves local finite type of its structure morphism. -/
instance locallyOfFiniteType_asOver [LocallyOfFiniteType (X ↘ S)] :
    LocallyOfFiniteType (X.asOver S).hom :=
  inferInstanceAs (LocallyOfFiniteType (X ↘ S))

/-- Viewing a scheme over a base preserves compactness of its underlying space. -/
instance compactSpace_asOver [CompactSpace X] : CompactSpace (X.asOver S).left :=
  inferInstanceAs (CompactSpace X)

end AlgebraicGeometry.Scheme
