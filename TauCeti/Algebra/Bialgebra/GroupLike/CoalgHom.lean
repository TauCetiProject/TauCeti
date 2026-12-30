/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.GroupLike.CoalgHom

/-!
# Multiplication by a group-like element as a coalgebra map

Let `a` be a group-like element of a bialgebra `H`. Multiplication by `a` on the right is a
coalgebra map `H → H`. For the coordinate ring of an affine group scheme and a character `a` this
twists by the character.

## Main definitions

* `IsGroupLikeElem.mulRightCoalgHom`: the coalgebra map `x ↦ x * a`.
-/

public section

namespace IsGroupLikeElem

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] {a : H}

/-- Right multiplication by a group-like element `a` of a bialgebra, as a coalgebra map: the
composite `H ≃ H ⊗ R → H ⊗ H → H` of `id ⊗ (r ↦ r • a)` and the multiplication. -/
noncomputable def mulRightCoalgHom (ha : IsGroupLikeElem R a) : H →ₗc[R] H :=
  (Bialgebra.mulCoalgHom R H).comp
    ((Coalgebra.TensorProduct.map (.id R H) ha.toCoalgHom).comp
      (Coalgebra.TensorProduct.rid R R H).symm.toCoalgHom)

/-- The coalgebra map `ha.mulRightCoalgHom` multiplies by `a` on the right. -/
@[simp]
theorem mulRightCoalgHom_apply (ha : IsGroupLikeElem R a) (x : H) :
    ha.mulRightCoalgHom x = x * a := by
  simp [mulRightCoalgHom]

end IsGroupLikeElem
