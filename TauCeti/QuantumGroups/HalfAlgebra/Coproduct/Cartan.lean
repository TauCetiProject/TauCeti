/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct

import TauCeti.QuantumGroups.HalfAlgebra.Grading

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
theorem lift_add_eq_zero_of_mem_halfRadical_cartanBraiding (hq : q ≠ 0) {A : Type*}
    [Semiring A] [Algebra K A] {a b : ι → A}
    (hab : ∀ i j, b j * a i = cartanBraiding D q j i • (a i * b j))
    (ha : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K a x = 0)
    (hb : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K b x = 0)
    {x : FreeAlgebra K ι} (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (a + b) x = 0 := by
  have hχ : (fun i j => cartanBicharacter D q hq (Finsupp.single i 1) (Finsupp.single j 1)) =
      cartanBraiding D q := by ext; simp
  refine lift_add_eq_zero_of_mem_halfRadical
    (GradedAlgebra.wordSpan K (FreeAlgebra.ι K) fun i => Finsupp.single i 1)
    (GradedAlgebra.mem_wordSpan_self _ _) (cartanBicharacter D q hq)
    (fun _ _ => cartanBicharacter_comm D q hq _ _) (fun i j => by simp [hab]) ?_ ?_ ?_ <;>
  rwa [hχ]

end TauCeti
