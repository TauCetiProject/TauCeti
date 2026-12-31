/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.PermutationModel
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyThree.Basic
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.TwentyTwo.Basic
import TauCeti.GroupTheory.GroupAction.TwoTransitive.Sharp
import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Golay
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Mathieu.PointStabilizer

/-!
# Multiple transitivity of `M₂₂`, `M₂₃` and `M₂₄`

The permutation models of `M₂₄`, `M₂₃` and `M₂₂` are `5`-, `4`- and `3`-transitive, and not more.
For `M₂₄` this is the `5`-transitivity of the automorphism group of the extended binary Golay code.
The stabilizer of a point in a `(k + 1)`-transitive group is `k`-transitive on the other points, and
by `TauCeti.Sporadic.M23.mulEquivStabilizerM24` and `TauCeti.Sporadic.M22.mulEquivStabilizerM23`
this gives the results for `M₂₃` and `M₂₂`. The order of a `k`-transitive group on `n` points is
divisible by `n (n - 1) ⋯ (n - k + 1)`; one degree more would give the factor `19`, which divides
none of the three orders.

## Main declarations

* `TauCeti.Sporadic.isMultiplyPretransitive_five_M24`: `M24` is exactly `5`-transitive.
* `TauCeti.Sporadic.isMultiplyPretransitive_four_M23`: `M23` is exactly `4`-transitive.
* `TauCeti.Sporadic.isMultiplyPretransitive_three_M22`: `M22` is exactly `3`-transitive.
-/

public section

open MulAction SubMulAction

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
  refine ⟨?_, fun _ ↦ ?_⟩
  · exact (IsPretransitive.of_embedding_congr M23.mulEquivStabilizerM24.surjective
      (f := ⟨M23.pointEquivM24, fun g i ↦ (M23.mulEquivStabilizerM24_smul_pointEquivM24 g i).symm⟩)
      M23.pointEquivM24.bijective).mpr
        (ofStabilizer.isMultiplyPretransitive.mp isMultiplyPretransitive_five_M24.1)
  · have h := descFactorial_natCard_dvd_natCard (G := M23) (Ω := Fin 23) (k := 5) (by norm_num)
    rw [Nat.card_fin, card_M23] at h
    exact absurd h (by decide)

/-- **`M₂₂` is `3`-transitive** on its `22` points, and not `4`-transitive. -/
theorem isMultiplyPretransitive_three_M22 :
    IsMultiplyPretransitive M22 (Fin 22) 3 ∧ ¬ IsMultiplyPretransitive M22 (Fin 22) 4 := by
  refine ⟨?_, fun _ ↦ ?_⟩
  · exact (IsPretransitive.of_embedding_congr M22.mulEquivStabilizerM23.surjective
      (f := ⟨M22.pointEquivM23, fun g i ↦ (M22.mulEquivStabilizerM23_smul_pointEquivM23 g i).symm⟩)
      M22.pointEquivM23.bijective).mpr
        (ofStabilizer.isMultiplyPretransitive.mp isMultiplyPretransitive_four_M23.1)
  · have h := descFactorial_natCard_dvd_natCard (G := M22) (Ω := Fin 22) (k := 4) (by norm_num)
    rw [Nat.card_fin, card_M22] at h
    exact absurd h (by decide)

end TauCeti.Sporadic
