/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.Decoration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.WhiteheadGroup.TorsionFree

/-!
# Decorations over torsion-free abelian groups

The Whitehead group of a torsion-free abelian group `π`, for instance of a free abelian group, is
trivial, so the decorations `s` and `h` of `ℤ[π]` agree for every orientation character.

## Main results

* `TauCeti.Decoration.s_eq_h_of_isMulTorsionFree`: `s = h` for a torsion-free abelian group.

## References

* C. T. C. Wall, *Surgery on compact manifolds*, second edition (1999), §17D.
-/

public section

namespace TauCeti

namespace Decoration

variable {π : Type*} [CommGroup π] [IsMulTorsionFree π] (w : π →* ℤˣ)

/-- For a torsion-free abelian group `π`, the decorations `s` and `h` of `ℤ[π]` agree, since
`Wh(π)` is trivial. -/
theorem s_eq_h_of_isMulTorsionFree : s w = h (TwistedGroupRing π w) :=
  s_eq_h_iff w |>.2 inferInstance

end Decoration

end TauCeti
