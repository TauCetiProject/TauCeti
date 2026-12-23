/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.DeltaRing.FreeAlgebra
import TauCeti.RingTheory.Prismatic.Envelope.Basic

/-!
# Examples of general prismatic envelopes

* For an orientable prism `(A, (d))` and the free `δ`-algebra `B` on `x`, `y` over `A`, which is not
  completed, the pair of `B` and `J = (d, x², xy, y²)` has an envelope. The generators of `J` other
  than `d` do not form a regular sequence.
* The telescope maps on sequences of integers: for `f = 0` the map is the identity, for `f = 1`
  both constant sequences `0` and `1` lie in the kernel, so `ℤ` is not derived complete for the unit
  ideal, and for `f = 2` the constant sequence `-1` is sent to the constant sequence `1`. The sign
  is the one of `xₙ - f xₙ₊₁`; with a sum in place of the difference the value would be `-3`.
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

/-- The constant sequences `0` and `1` lie in the kernel of the telescope map of `1`. -/
example : telescope ℤ (1 : ℤ) (fun _ ↦ 0) = 0 ∧ telescope ℤ (1 : ℤ) (fun _ ↦ 1) = 0 := by
  constructor <;> ext n <;> simp

/-- The integers are not derived complete for the unit ideal. -/
example : ¬IsDerivedComplete (⊤ : Ideal ℤ) ℤ := by
  rw [isDerivedComplete_top_iff]
  exact not_subsingleton ℤ

/-- The telescope map of `0` is the identity. -/
example : telescope ℤ (0 : ℤ) = LinearMap.id := by
  ext x n
  simp

/-- The telescope map of `2` sends the constant sequence `-1` to the constant sequence `1`. -/
example : telescope ℤ (2 : ℤ) (fun _ ↦ -1) = fun _ ↦ 1 := by
  ext n
  norm_num [telescope_apply]

end TauCeti.PrismaticEnvelopeChecks
