/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Rational.Basic
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.CoxeterNumber
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Recognition
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.HighestRoot

/-!
# The highest root, the highest short root and the lacing number of `F₄`

In the pinned root system of type `F₄` the highest root is the first fundamental weight and the
highest short root is the fourth. The lacing number is `2` and the dual Coxeter number is `9`. The
rank of `F4` reduces to `4` and its number of roots to `48`; the `change` steps below replace
`Fin F4.rank` and `Fin F4.numRoots` by `Fin 4` and `Fin 48`.

## Main results

* `TauCeti.DynkinType.highestRoot_rationalBase_F4`
* `TauCeti.DynkinType.highestShortRoot_rationalBase_F4`
* `TauCeti.DynkinType.lacingNumber_rationalBase_F4`
* `TauCeti.DynkinType.dualCoxeterNumber_rationalBase_F4`

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plate VIII.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

variable (ht : F4.Valid)

/-- `F₄` has a root, so that its highest root is defined. -/
instance : Nonempty (Fin F4.numRoots) := ⟨(0 : Fin 48)⟩

/-- The highest root of `F₄` is the first fundamental weight, of index `23` in the pinned table. -/
theorem highestRoot_rationalBase_F4 :
    (F4.rationalBase ht).highestRoot = ⟨23, by decide⟩ := by
  have h11 := (hasCartanType_rationalRootSystem F4 ht).height_highestRoot_add_one ht
  rw [coxeterNumber_F4] at h11
  by_contra h
  have h1 := (F4.rationalBase ht).height_lt_height_highestRoot (Ne.symm h)
  rw [height_rationalBase_F4] at h1
  have h2 : 11 * f4Root 23 0 + 21 * f4Root 23 1 + 15 * f4Root 23 2 + 8 * f4Root 23 3 = 11 := by
    decide
  exact absurd (h2.symm.trans_lt h1) (by omega)

/-- The highest short root of `F₄` is the fourth fundamental weight, of index `20` in the pinned
table. -/
theorem highestShortRoot_rationalBase_F4 :
    (F4.rationalBase ht).highestShortRoot = ⟨20, by decide⟩ := by
  refine highestShortRoot_rationalBase_eq _ ht ?_
  rw [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_coroot]
  change ∀ i : Fin 48, ∑ m : Fin 4, f4Coroot i m ≤ ∑ m : Fin 4, f4Coroot 20 m
  decide +kernel

/-- The lacing number of `F₄` is `2`. -/
@[simp]
theorem lacingNumber_rationalBase_F4 : (F4.rationalBase ht).lacingNumber = 2 := by
  apply RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul <;>
    simp only [highestRoot_rationalBase_F4, highestShortRoot_rationalBase_F4,
      pairingIn_rationalRootSystem, simplyConnectedRootDatum_F4]
  · change f4SimplyConnectedRootDatum.pairingIn ℤ (20 : Fin 48) (23 : Fin 48) ≠ 0
    rw [RootPairing.pairingIn_eq_pairing, f4SimplyConnectedRootDatum_pairing]
    decide
  · change f4SimplyConnectedRootDatum.pairingIn ℤ (23 : Fin 48) (20 : Fin 48) =
      2 * f4SimplyConnectedRootDatum.pairingIn ℤ (20 : Fin 48) (23 : Fin 48)
    simp only [RootPairing.pairingIn_eq_pairing, f4SimplyConnectedRootDatum_pairing]
    decide

/-- **The dual Coxeter number of `F₄` is `9`.** -/
@[simp]
theorem dualCoxeterNumber_rationalBase_F4 : (F4.rationalBase ht).dualCoxeterNumber = 9 := by
  have h := (F4.rationalBase ht).coroot'_highestRoot_weylVector
  rw [highestRoot_rationalBase_F4, weylVector_rationalRootSystem, coroot'_rationalRootSystem_apply,
    simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_coroot] at h
  have h8 : ∑ k : Fin 4, (1 : ℚ) * (f4Coroot 23 k : ℚ) = 8 := by
    simp only [one_mul, ← Int.cast_sum]
    exact_mod_cast (by decide : ∑ k : Fin 4, f4Coroot 23 k = 8)
  change ∑ k : Fin 4, (1 : ℚ) * (f4Coroot 23 k : ℚ) = _ at h
  rw [h8] at h
  have h9 : ((F4.rationalBase ht).dualCoxeterNumber : ℚ) = 9 := by linarith
  exact_mod_cast h9

end TauCeti.DynkinType
