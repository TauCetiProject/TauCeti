/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.StarProjection

/-!
# Scalar multiples of a star projection

For a star projection `p` of a star algebra `B` over a commutative star semiring `R`, the map
`R → B`, `z ↦ z • p` is a star homomorphism (`TauCeti.smulProjection`).
-/

public section

namespace TauCeti

variable {R B : Type*} [CommSemiring R] [StarRing R] [NonUnitalSemiring B] [StarRing B]
  [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] [StarModule R B] {p : B}

variable (R) in
/-- The star homomorphism `R → B`, `z ↦ z • p`, of a star projection `p`. -/
def smulProjection (hp : IsStarProjection p) : R →⋆ₙₐ[R] B where
  toFun z := z • p
  map_smul' := by simp [smul_smul]
  map_zero' := zero_smul ..
  map_add' z w := add_smul ..
  map_mul' z w := by rw [smul_mul_smul_comm, hp.isIdempotentElem.eq]
  map_star' z := by rw [star_smul, hp.isSelfAdjoint.star_eq]

@[simp]
theorem smulProjection_apply (hp : IsStarProjection p) (z : R) :
    smulProjection R hp z = z • p :=
  (rfl)

end TauCeti
