/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LevelDilation

/-!
# Change of coordinates for the Bessel simple-root sum

Conjugating by the level dilation with parameter `t` scales the sum of the adjacent frame entries
by `t⁻¹` (`TauCeti.sum_inv_levelDilation_mul_mul_apply_besselFrame`). Together with the
compatibility of `besselS` and the simple-root sum with entrywise ring maps
(`TauCeti.mem_partialUnitriangularSubgroup_of_coe_eq_map`, which applies to `besselS`, and
`TauCeti.besselSimpleRootSum_eq_of_coe_eq_map`), this lets the same simple-root sum be compared
across a ring map and a level.

## References

* The dilation follows `New.Filling.simpleRootSum_adelicToInf` in grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), in the file
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean`.
* Adapted from [Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784)
  by sqrt-of-2.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The sum of adjacent frame entries of the image of `u` under a ring map, conjugated by the
level dilation with parameter `t`, is the image of the simple-root sum of `u` times `t⁻¹`. The
parameter `t` need not be self-adjoint. -/
theorem sum_inv_levelDilation_mul_mul_apply_besselFrame (u : unitaryGroupOf (splitGram ϱ T))
    {S : Type*} [CommSemiring S] (f : R →+* S) (t : Sˣ) :
    ∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) t)⁻¹ : GL (BesselIndex ϱ κ) S) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) *
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f *
        levelDilation ϱ (κ ⊕ Unit) t) (besselFrame a.castSucc) (besselFrame a.succ) =
      (↑t⁻¹ : S) * f (besselSimpleRootSum u) := by
  rw [besselSimpleRootSum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inv_levelDilation_mul_mul_apply, splitLevel_besselFrame, splitLevel_besselFrame]
  simp

end TauCeti
