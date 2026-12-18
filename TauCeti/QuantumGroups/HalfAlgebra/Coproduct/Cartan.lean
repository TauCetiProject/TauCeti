/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

/-!
# The coideal property for the Cartan bicharacter

The coideal property of Lusztig's radical gives a sum of two families satisfying its relations
when they commute according to the Cartan bicharacter.
-/

public section

namespace TauCeti

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- The coideal property of Lusztig's radical for two families commuting up to the bicharacter of
the Cartan datum. -/
theorem lift_add_eq_zero_of_mem_halfRadical_cartanBraiding {A : Type*}
    [Semiring A] [Algebra K A] {a b : ι → A}
    (hab : ∀ i j, b j * a i = cartanBraiding D q j i • (a i * b j))
    (ha : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K a x = 0)
    (hb : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K b x = 0)
    {x : FreeAlgebra K ι} (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (a + b) x = 0 :=
  lift_add_eq_zero_of_mem_halfRadical (cartanBraiding D q) (cartanBraiding_symm D q) hab ha hb hx

end TauCeti
