/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Transversal
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Two.Stabilizer

/-!
# The order of the permutation model of the second Conway group

The permutation model `TauCeti.Sporadic.Co2` of the second Conway group on `2300` points has
order `42305421312000 = 2¹⁸ · 3⁶ · 5³ · 7 · 11 · 23` (`TauCeti.Sporadic.card_Co2`).

The model is isomorphic to the stabilizer in `Co₁` of the class of a minimal vector of the Leech
lattice (`TauCeti.Sporadic.Co1.stabilizerFixedClassEquiv`), and the order of this stabilizer
follows from the order of `Co₀`
(`TauCeti.Sporadic.Co1.natCard_stabilizer_of_mem_normClassesModTwo_four`). The construction of
the isomorphism uses that the model has at least `42305421312000` elements
(`TauCeti.Sporadic.le_natCard_Co2`), but not that it has at most this many.

## Main declarations

* `TauCeti.Sporadic.card_Co2`: the permutation model `Co2` has order `42305421312000`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* R. A. Wilson, R. A. Parker, J. N. Bray et al., *ATLAS of Finite Group Representations*,
  version 3, the page of `Co₂`, <https://brauer.maths.qmul.ac.uk/Atlas/v3/spor/Co2/>.
-/

public section

namespace TauCeti.Sporadic

/-- The permutation model of the second Conway group on `2300` points has order
`42305421312000`, the order of the stabilizer in `Co₁` of the class of a minimal vector of the
Leech lattice. -/
theorem card_Co2 : Nat.card Co2 = 42305421312000 := by
  rw [← Nat.card_congr Co1.stabilizerFixedClassEquiv.toEquiv,
    Co1.natCard_stabilizer_of_mem_normClassesModTwo_four Co2.fixedClass_mem_normClassesModTwo]

end TauCeti.Sporadic
