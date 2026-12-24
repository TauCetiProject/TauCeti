/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Flip
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Inversions on roots and on coroots

The Weyl group of a root pairing `P` is identified with that of the flipped pairing `P.flip` by
`RootPairing.weylGroupFlipEquiv`, and a base `b` of `P` is also a base `b.flip` of `P.flip`. A root
is positive exactly when its coroot is, so an element of the Weyl group has the same inversions on
the roots and on the coroots. This transports statements about inversions and weights to statements
about inversions and coweights.

## Main results

* `TauCeti.inversions_weylGroupFlipEquiv`: the inversions for `P.flip` are those for `P`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.6.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] (P : _root_.RootPairing ι R M N) [P.IsCrystallographic]
  (b : P.Base)

/-- **The inversions of a Weyl-group element are the same for the roots and for the coroots.** -/
@[simp]
theorem inversions_weylGroupFlipEquiv (w : P.weylGroup) :
    inversions P.flip b.flip (P.weylGroupFlipEquiv w) = inversions P b w := by
  have := b.isReduced
  have := b.flip.isReduced
  ext i
  simp only [mem_inversions, Base.isPos_flip_iff, weylGroupToPerm_apply,
    coe_weylGroupFlipEquiv_apply, Equiv.indexEquiv_autFlip]

end TauCeti
