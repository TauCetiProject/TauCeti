/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.LinearAlgebra.Projectivization.Reduction

/-!
# Checks for the reduction of points of the projective line

Over the `2`-adic integers `ℤ_[2]`, with fraction field `ℚ_[2]`:

* `[1/2 : 1]` reduces to `∞ = [1 : 0]`, since `1/2` is not a `2`-adic integer
  (`TauCeti.Examples.ProjectivizationReduction.reduction_mk_half_one`);
* `[3 : 1]` reduces to `[1 : 1]`, since `3 ≡ 1 mod 2`
  (`TauCeti.Examples.ProjectivizationReduction.reduction_mk_three_one`);
* `∞` reduces to `∞` (`TauCeti.Examples.ProjectivizationReduction.reduction_mk_one_zero`).
-/

open IsLocalRing Projectivization
open scoped LinearAlgebra.Projectivization

public section

namespace TauCeti.Examples.ProjectivizationReduction

/-- `2` is not a unit of `ℤ_[2]`. -/
theorem not_isUnit_two : ¬IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have h := PadicInt.norm_p (p := 2)
  push_cast at h
  rw [h]
  norm_num

/-- Over `ℤ_[2]`, the affine point `[1/2 : 1]` reduces to `∞`. -/
theorem reduction_mk_half_one :
    reduction ℤ_[2] (mk ℚ_[2] ![1 / 2, 1] (by simp)) = mk _ ![1, 0] (by simp) := by
  rw [reduction_mk_one_eq_mk_one_zero_iff]
  rintro ⟨a, ha⟩
  refine not_isUnit_two (IsUnit.of_mul_eq_one a (IsFractionRing.injective ℤ_[2] ℚ_[2] ?_))
  rw [map_mul, ha, map_ofNat, map_one]
  norm_num

/-- Over `ℤ_[2]`, the affine point `[3 : 1]` reduces to `[1 : 1]`. -/
theorem reduction_mk_three_one :
    reduction ℤ_[2] (mk ℚ_[2] ![3, 1] (by simp)) = mk _ ![1, 1] (by simp) := by
  have h := reduction_mk_algebraMap_one (K := ℚ_[2]) (3 : ℤ_[2])
  simp only [map_ofNat] at h
  -- `3 ≡ 1` modulo the maximal ideal, since `2` is not a unit.
  have h2 : residue ℤ_[2] 2 = 0 :=
    (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr not_isUnit_two)
  rw [map_ofNat] at h2
  rw [h]
  congr 1
  rw [show (3 : ResidueField ℤ_[2]) = 1 by linear_combination h2]

/-- Over `ℤ_[2]`, the point `∞ = [1 : 0]` reduces to `∞`. -/
theorem reduction_mk_one_zero :
    reduction ℤ_[2] (mk ℚ_[2] ![1, 0] (by simp)) = mk _ ![1, 0] (by simp) :=
  Projectivization.reduction_mk_one_zero

end TauCeti.Examples.ProjectivizationReduction
