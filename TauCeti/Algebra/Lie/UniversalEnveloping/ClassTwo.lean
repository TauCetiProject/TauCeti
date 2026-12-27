/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Algebra.Ring.Commutator

/-!
# Nilpotency of represented brackets

A bracket commuting with its second factor has nilpotent image in a ring without
additive torsion whenever the first factor does. This is the enveloping-algebra form of
`TauCeti.Associative.isNilpotent_of_commutator_eq`. It supplies nilpotency for the
class-two root-subgroup exponential without requiring the bracket to be a root generator.
-/

public section

open UniversalEnvelopingAlgebra (ι)

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L B F : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [Ring B] [HasUniqueDiv B] [FunLike F (UniversalEnvelopingAlgebra R L) B]
  [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra R L) B]

/-- Under a ring homomorphism from an enveloping algebra to a ring without additive torsion,
a bracket centralizing the second factor has nilpotent image if the first factor does. -/
theorem isNilpotent_map_ι_lie_of_isNilpotent (ρ : F) {x y : L}
    (hy : ⁅y, ⁅x, y⁆⁆ = 0)
    (hn : IsNilpotent (ρ (ι R x))) :
    IsNilpotent (ρ (ι R ⁅x, y⁆)) :=
  Associative.isNilpotent_of_commutator_eq
    (lie_eq_iff_mul_eq_mul_add.mp (lie_map_ι ρ x y)) (commute_of_lie_eq_zero ρ hy) hn

end TauCeti.UniversalEnvelopingAlgebra
