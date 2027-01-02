/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.PermutationModel
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyThree.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyTwo.Basic
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.TwoTransitive.Sharp
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Golay
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.PointStabilizer

/-!
# Multiple transitivity of `M₂₂`, `M₂₃` and `M₂₄`

The permutation models of `M₂₄`, `M₂₃` and `M₂₂` are `5`-, `4`- and `3`-transitive, but not `6`-,
`5`- and `4`-transitive, respectively.

For `M₂₄`, the first statement is the `5`-transitivity of the automorphism group of the extended
binary Golay code. For `k ≤ n`, the order of a `k`-transitive group on `n` points is divisible by
`n (n - 1) ⋯ (n - k + 1)`; if `M₂₄` were `6`-transitive, this would give the factor `19`, which does
not divide its order.

A transitive group is `(k + 1)`-transitive if and only if the stabilizer of a point is
`k`-transitive on the other points. By `TauCeti.Sporadic.M23.mulEquivStabilizerM24` and
`TauCeti.Sporadic.M22.mulEquivStabilizerM23` this gives the results for `M₂₃` and `M₂₂`.

## Main declarations

* `TauCeti.Sporadic.isMultiplyPretransitive_five_M24`: `M24` is exactly `5`-transitive.
* `TauCeti.Sporadic.isMultiplyPretransitive_four_M23`: `M23` is exactly `4`-transitive.
* `TauCeti.Sporadic.isMultiplyPretransitive_three_M22`: `M22` is exactly `3`-transitive.
-/

public section

open MulAction

namespace TauCeti.Sporadic

/-- **`M₂₄` is `5`-transitive** on its `24` points, and not `6`-transitive. -/
theorem isMultiplyPretransitive_five_M24 :
    IsMultiplyPretransitive M24 (Fin 24) 5 ∧ ¬ IsMultiplyPretransitive M24 (Fin 24) 6 := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · exact (IsPretransitive.of_embedding_congr M24.golayAdditivePermutationAutEquiv.surjective
      (f := ⟨M24.golayCoordPerm, fun g i ↦
        (M24.golayAdditivePermutationAutEquiv_smul_golayCoordPerm g i).symm⟩)
      M24.golayCoordPerm.bijective).mpr BinaryGolay.isMultiplyPretransitive_permutationAut_five
  · have h := descFactorial_natCard_dvd_natCard (G := M24) (Ω := Fin 24) (k := 6) (by norm_num)
    rw [Nat.card_fin, card_M24] at h
    exact absurd h (by decide)

/-- **`M₂₃` is `4`-transitive** on its `23` points, and not `5`-transitive. -/
theorem isMultiplyPretransitive_four_M23 :
    IsMultiplyPretransitive M23 (Fin 23) 4 ∧ ¬ IsMultiplyPretransitive M23 (Fin 23) 5 := by
  have h (k : ℕ) := isMultiplyPretransitive_succ_iff_of_stabilizer (k := k)
    (f := ⟨M23.pointEquivM24, fun g i ↦ (M23.mulEquivStabilizerM24_smul_pointEquivM24 g i).symm⟩)
    M23.mulEquivStabilizerM24.surjective M23.pointEquivM24.bijective
  exact (and_congr (h 4) (not_congr (h 5))).mp isMultiplyPretransitive_five_M24

/-- **`M₂₂` is `3`-transitive** on its `22` points, and not `4`-transitive. -/
theorem isMultiplyPretransitive_three_M22 :
    IsMultiplyPretransitive M22 (Fin 22) 3 ∧ ¬ IsMultiplyPretransitive M22 (Fin 22) 4 := by
  have h (k : ℕ) := isMultiplyPretransitive_succ_iff_of_stabilizer (k := k)
    (f := ⟨M22.pointEquivM23, fun g i ↦ (M22.mulEquivStabilizerM23_smul_pointEquivM23 g i).symm⟩)
    M22.mulEquivStabilizerM23.surjective M22.pointEquivM23.bijective
  exact (and_congr (h 3) (not_congr (h 4))).mp isMultiplyPretransitive_four_M23

end TauCeti.Sporadic
