/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Golay
public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.Automorphism

/-!
# The standard automorphisms of the Parker loop

The Parker loop is the code loop of the extended binary Golay code. Its standard automorphisms,
the automorphisms lying above a coordinate permutation that preserves the code
(`TauCeti.BinaryCode.CodeLoop.standardAut`), form a group of shape `2 ^ 12 . M₂₄`: every
automorphism of the Golay code lifts to the loop, and the lifts of the identity are the `2 ^ 12`
diagonal automorphisms, one for each linear form on the code. The permutation automorphism group
of the Golay code is the permutation model of `M₂₄`, by
`TauCeti.Sporadic.M24.golayPermutationAutEquiv`, and it has `244823040` elements, so there are
`2 ^ 12 * 244823040 = 1002795171840` standard automorphisms.

The codewords of the Golay code separate the coordinates, so a standard automorphism is
determined by its automorphism of the loop: the standard automorphisms are a subgroup of order
`1002795171840` of the automorphism group of the loop.

The statements hold for the code loop of every factor set of the Golay code, in particular for
`TauCeti.BinaryGolay.ParkerLoop`.

## Main results

* `TauCeti.BinaryGolay.natCard_standardAut_codeLoop`: a code loop of the Golay code has
  `1002795171840` standard automorphisms.
* `TauCeti.BinaryGolay.natCard_range_standardAutToMulAut_codeLoop`: the automorphisms of a code
  loop of the Golay code that lie above an automorphism of the code form a subgroup of order
  `1002795171840`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540.
-/

public section

namespace TauCeti.BinaryGolay

open BinaryCode

/-- **The group of standard automorphisms of the Parker loop has order `2 ^ 12 * |M₂₄|`**: a code
loop of the extended binary Golay code has `4096 * 244823040 = 1002795171840` standard
automorphisms. -/
theorem natCard_standardAut_codeLoop (θ : LoopFactorSet code) :
    Nat.card (CodeLoop.standardAut θ) = 1002795171840 := by
  rw [CodeLoop.natCard_standardAut, natCard_code, natCard_permutationAut_code]

/-- **The standard automorphisms of the Parker loop are a subgroup of order `2 ^ 12 * |M₂₄|` of
its automorphism group**: the automorphisms of a code loop of the extended binary Golay code that
lie above a coordinate permutation preserving the code form a subgroup of order
`1002795171840`. -/
theorem natCard_range_standardAutToMulAut_codeLoop (θ : LoopFactorSet code) :
    Nat.card (CodeLoop.standardAutToMulAut θ).range = 1002795171840 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective CodeLoop.standardAutToMulAut_injective).toEquiv,
    natCard_standardAut_codeLoop]

end TauCeti.BinaryGolay
