/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.DeltaRing.FreeAlgebra
import TauCeti.RingTheory.Prismatic.Envelope.Basic

/-!
# An example of a general prismatic envelope

For an orientable prism `(A, (d))` and the free `δ`-algebra `B` on `x`, `y` over `A`, which is not
completed, the pair of `B` and `J = (d, x², xy, y²)` has an envelope. The generators of `J` other
than `d` do not form a regular sequence.
-/

open TauCeti.DeltaRing

namespace TauCeti.PrismaticEnvelopeChecks

universe u

/-- The pair `(d, x², xy, y²)` in the uncompleted free `δ`-algebra on two generators has an
envelope. -/
example {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}
    (d : P.Orientation) :
    let x (i : Fin 2) : FreeDeltaAlgebra p A (Fin 2) := .X i 0
    ∃ (C : Type u) (_ : CommRing C) (_ : DeltaRing p C)
      (_ : Algebra (FreeDeltaAlgebra p A (Fin 2)) C) (Q : Prism p C),
      Prism.IsEnvelope.{u, u, u} (Ideal.span {algebraMap A _ d.gen, x 0 ^ 2, x 0 * x 1, x 1 ^ 2})
        Q := by
  intro x
  obtain ⟨C, _, _, _, Q, h, -⟩ := d.isOrientable.exists_isEnvelope
    (J := Ideal.span {algebraMap A _ d.gen, x 0 ^ 2, x 0 * x 1, x 1 ^ 2})
    FreeDeltaAlgebra.isDeltaMap_algebraMap (by
      rw [d.ideal_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (by simp))
  exact ⟨C, _, _, _, Q, h⟩

end TauCeti.PrismaticEnvelopeChecks
