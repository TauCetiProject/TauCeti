/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The spectrum of a ring over itself

For a commutative ring `R`, a scheme over `Spec R` given by an `R`-algebra has structure morphism
`Spec.map (CommRingCat.ofHom (algebraMap R A))`. For `A = R` this is an isomorphism onto the unit
`𝟙_ (Over (Spec R))` of the cartesian monoidal structure, whose structure morphism is the identity.
It translates between `R`-valued points, written with `algebraMap R R`, and sections of a scheme
over `Spec R`, which are morphisms from the unit.

## Main definitions

* `CategoryTheory.Over.specSelfIso`: the isomorphism of `Spec R`, with structure morphism given by
  `algebraMap R R`, with the unit of `Over (Spec R)`.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

namespace CategoryTheory.Over

/-- `Spec R`, with structure morphism given by `algebraMap R R`, is the unit of the monoidal
structure of schemes over `Spec R`. -/
noncomputable def specSelfIso (R : Type u) [CommRing R] :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R R))) ≅ 𝟙_ (Over (Spec (.of R))) :=
  Over.isoMk (Iso.refl (Spec (.of R))) (by simp)

/-- The morphism of schemes underlying `specSelfIso` is the identity. -/
@[simp]
theorem specSelfIso_hom_left (R : Type u) [CommRing R] :
    (specSelfIso R).hom.left = 𝟙 (Spec (.of R)) :=
  Over.isoMk_hom_left _ _

/-- The morphism of schemes underlying the inverse of `specSelfIso` is the identity. -/
@[simp]
theorem specSelfIso_inv_left (R : Type u) [CommRing R] :
    (specSelfIso R).inv.left = 𝟙 (Spec (.of R)) :=
  Over.isoMk_inv_left _ _

end CategoryTheory.Over
