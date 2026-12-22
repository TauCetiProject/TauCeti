/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Positive

/-!
# The height of the highest root of type `F₄`

The heights of the roots of the pinned `F₄` datum are given by the functional `(11, 21, 15, 8)` on
their fundamental-weight coordinates (`TauCeti.DynkinType.height_f4SimplyConnectedBase`). A finite
check over the root table shows that the largest of them is `11`, the height of the highest root
`2α₁ + 3α₂ + 4α₃ + 2α₄`.

## Main results

* `TauCeti.DynkinType.height_highestRoot_f4SimplyConnectedBase`: the highest root of the pinned
  `F₄` datum has height `11`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VIII.
-/

public section

namespace TauCeti.DynkinType

/-- **The highest root of `F₄` has height `11`.** -/
theorem height_highestRoot_f4SimplyConnectedBase :
    f4SimplyConnectedBase.height f4SimplyConnectedBase.highestRoot = 11 := by
  -- A finite check over the root table: every height is at most `11`, and `11` occurs.
  have hle : ∀ i : Fin 48,
      11 * f4Root i 0 + 21 * f4Root i 1 + 15 * f4Root i 2 + 8 * f4Root i 3 ≤ 11 := by
    decide +kernel
  have hex : ∃ i : Fin 48,
      11 * f4Root i 0 + 21 * f4Root i 1 + 15 * f4Root i 2 + 8 * f4Root i 3 = 11 := by
    decide +kernel
  obtain ⟨i, hi⟩ := hex
  refine le_antisymm ?_ ?_
  · rw [height_f4SimplyConnectedBase]
    exact hle _
  · simpa [hi] using f4SimplyConnectedBase.height_le_height_highestRoot i

end TauCeti.DynkinType

end
