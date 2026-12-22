/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo.Transport
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Recognition
import TauCeti.LinearAlgebra.RootSystem.RankTwo
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.HighestRoot

/-!
# The highest root, the highest short root and the lacing number of `B₂`

The simple roots of the pinned root system of type `B₂` are the long root `α₀` and the short root
`α₁`. The highest root is `α₀ + 2 α₁`, the highest short root is `α₀ + α₁`, and the lacing number is
`2`. The rank of `B 2` reduces to `2`; the `change` steps below replace sums and quantifiers over
`Fin (B 2).rank` by those over `Fin 2`.

## Main results

* `TauCeti.DynkinType.highestRoot_rationalBase_B_two`
* `TauCeti.DynkinType.highestShortRoot_rationalBase_B_two`
* `TauCeti.DynkinType.lacingNumber_rationalBase_B_two`

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate II.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

variable (ht : (B 2).Valid)

/-- `B₂` has a root, so that its highest root is defined. -/
instance : Nonempty (Fin (B 2).numRoots) := ⟨b2RootIndex 0⟩

/-- The highest root of `B₂` is `α₀ + 2 α₁`, for the long simple root `α₀` and the short simple root
`α₁`. -/
theorem highestRoot_rationalBase_B_two : ((B 2).rationalBase ht).highestRoot = b2RootIndex 3 := by
  refine highestRoot_rationalBase_eq _ ht two_pos ![4, 3] (fun k ↦ ?_) fun i ↦ ?_
  · rw [cartanMatrix_B_two_eq]
    change Fin 2 at k
    change ∑ m : Fin 2, _ = _
    fin_cases k <;> norm_num [Fin.sum_univ_two]
  · obtain ⟨a, rfl⟩ := b2RootIndex_surjective i
    rw [root_b2RootIndex, root_b2RootIndex]
    change ∑ m : Fin 2, _ ≤ ∑ m : Fin 2, _
    fin_cases a <;> norm_num [Fin.sum_univ_two, b2Root]

/-- The highest short root of `B₂` is `α₀ + α₁`, for the long simple root `α₀` and the short simple
root `α₁`. -/
theorem highestShortRoot_rationalBase_B_two :
    ((B 2).rationalBase ht).highestShortRoot = b2RootIndex 2 := by
  refine highestShortRoot_rationalBase_eq _ ht fun i ↦ ?_
  obtain ⟨a, rfl⟩ := b2RootIndex_surjective i
  rw [coroot_b2RootIndex, coroot_b2RootIndex]
  change ∑ m : Fin 2, _ ≤ ∑ m : Fin 2, _
  revert a
  decide

/-- The lacing number of `B₂` is `2`. -/
@[simp]
theorem lacingNumber_rationalBase_B_two : ((B 2).rationalBase ht).lacingNumber = 2 := by
  have h (a c : Fin 8) : ((B 2).rationalRootSystem ht).pairingIn ℤ (b2RootIndex a) (b2RootIndex c) =
      b2Root a ⬝ᵥ b2Coroot c := by
    rw [pairingIn_rationalRootSystem, ← pairing_b2RootIndex ht]
    exact RootPairing.algebraMap_pairingIn _ ℤ _ _
  apply RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul <;>
    rw [highestRoot_rationalBase_B_two, highestShortRoot_rationalBase_B_two, h]
  · decide
  · rw [h]; decide

end TauCeti.DynkinType
