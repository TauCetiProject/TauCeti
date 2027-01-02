/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Recognition

/-!
# Highest roots and the Weyl vector of the pinned rational root systems

For the pinned rational root system of a valid Dynkin type, a weight is the vector of its values on
the simple coroots. In these coordinates every coordinate of the Weyl vector is `1`, and the highest
root and the highest short root are recognized by comparing the values of one linear form on the
table of roots, or of coroots.

## Main results

* `TauCeti.DynkinType.weylVector_rationalRootSystem`
* `TauCeti.DynkinType.highestRoot_rationalBase_eq`
* `TauCeti.DynkinType.highestShortRoot_rationalBase_eq`
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

variable (t : DynkinType) (ht : t.Valid)

/-- The Weyl vector of the pinned rational root system has every coordinate `1`. -/
theorem weylVector_rationalRootSystem :
    weylVector (t.rationalRootSystem ht) (t.rationalBase ht) = fun _ ↦ 1 := by
  ext k
  exact (coroot'_rationalRootSystem_simpleIndex t ht k _).symm.trans
    (coroot'_weylVector _ _ (simpleIndex_mem_support k))

variable [Nonempty (Fin t.numRoots)]

/-- **Recognizing the highest root in coordinates**: for the pinned root system of a valid Dynkin
type, suppose that `∑ₘ aₖₘ cₘ = a` for every row `k` of the Cartan matrix, with the same `a > 0`. If
`∑ₘ βₘ cₘ` is largest, among the roots `β` in fundamental-weight coordinates, at the root of index
`j`, then that is the highest root. -/
theorem highestRoot_rationalBase_eq {j : Fin t.numRoots} {a : ℚ} (ha : 0 < a)
    (c : Fin t.rank → ℚ) (hc : ∀ k, ∑ m, (t.cartanMatrix k m : ℚ) * c m = a)
    (hj : ∀ i, ∑ m, ((t.simplyConnectedRootDatum ht).root i m : ℚ) * c m ≤
      ∑ m, ((t.simplyConnectedRootDatum ht).root j m : ℚ) * c m) :
    (t.rationalBase ht).highestRoot = j := by
  have hf (i : Fin t.numRoots) :
      (t.rationalRootSystem ht).toLinearMap.flip c ((t.rationalRootSystem ht).root i) =
        ∑ m, ((t.simplyConnectedRootDatum ht).root i m : ℚ) * c m := by
    simp [dotProduct]
  refine RootPairing.Base.highestRoot_eq_of_forall_apply_le
    ((t.rationalRootSystem ht).toLinearMap.flip c) ha (fun i hi ↦ ?_) fun i ↦ ?_
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    rw [hf, ← hc k]
    simp only [root_simpleIndex]
  · rw [hf, hf]
    exact hj i

/-- **Recognizing the highest short root in coordinates**: for the pinned root system of a valid
Dynkin type, if the sum of the coefficients on the simple coroots is largest at the coroot of index
`j`, then `j` is the highest short root. -/
theorem highestShortRoot_rationalBase_eq {j : Fin t.numRoots}
    (hj : ∀ i, ∑ m, (t.simplyConnectedRootDatum ht).coroot i m ≤
      ∑ m, (t.simplyConnectedRootDatum ht).coroot j m) :
    (t.rationalBase ht).highestShortRoot = j := by
  refine RootPairing.Base.highestShortRoot_eq_of_forall_apply_le
    ((t.rationalRootSystem ht).toLinearMap 1) one_pos (fun i hi ↦ ?_) fun i ↦ ?_
  · obtain ⟨k, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
    simp
  · simpa [one_dotProduct] using (Int.cast_le (R := ℚ)).mpr (hj i)

end TauCeti.DynkinType
