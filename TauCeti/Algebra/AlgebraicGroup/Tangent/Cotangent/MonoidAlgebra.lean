/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# The cotangent classes of the standard basis of a monoid algebra

For a commutative monoid `G`, the standard basis elements `[g]` of the monoid algebra `R[G]` are
group-like, so `g ↦ [[g] - 1]` is an additive map from `G` to the cotangent space at the identity
of `R[G]`.

## Main declarations

* `TauCeti.Bialgebra.monoidAlgebraCotangentHom`: the additive map `g ↦ [[g] - 1]` into the
  cotangent space of a commutative monoid algebra.
-/

public section

namespace TauCeti.Bialgebra

variable (R : Type*) [CommRing R]

/-- The additive map `g ↦ [[g] - 1]` from a commutative monoid `G` to the cotangent space of its
monoid algebra: `groupLikeCotangentHom` on the standard basis elements. -/
noncomputable def monoidAlgebraCotangentHom (G : Type*) [CommMonoid G] :
    Additive G →+ CotangentSpace R (MonoidAlgebra R G) :=
  (groupLikeCotangentHom R (MonoidAlgebra R G)).comp (MonoidAlgebra.groupLikeOf R G).toAdditive

/-- `monoidAlgebraCotangentHom` sends `g` to the class of `[g] - 1`. -/
@[simp]
theorem monoidAlgebraCotangentHom_apply {G : Type*} [CommMonoid G] (g : Additive G) :
    monoidAlgebraCotangentHom R G g =
      cotangentMap R (MonoidAlgebra R G) (MonoidAlgebra.single g.toMul 1) := by
  simp [monoidAlgebraCotangentHom]

end TauCeti.Bialgebra
