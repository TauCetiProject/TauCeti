/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.TorusSurgery.Slope
public import TauCeti.LowDimTopology.TorusSurgery.ThreeTorus

/-!
# Examples of linear maps of the three-torus

* The reflection `diag(-1, 1, 1)` of the meridian coordinate sends the meridian class `μ` of
  `H₁(T³; ℤ)` to `-μ`.
* The map of `2 • 1`, doubling every coordinate, is a continuous homomorphism of the three-torus
  which is not injective, so not a homeomorphism: `2 • 1` is an integer matrix outside `GL₃(ℤ)`.
  It acts on `H₁(T³; ℤ)` with determinant `8`.
-/

open ContinuousMap (singularHomologyMap)
open Matrix

namespace TauCeti.TorusSurgeryThreeTorus.Examples

/-- The reflection `diag(-1, 1, 1)` sends the meridian class to its negative. -/
example : torus3FirstHomologyEquiv (singularHomologyMap ℤ 1
      (torus3Map (diagonal ![-1, 1, 1])).toContinuousMap
      (torus3FirstHomologyEquiv.symm meridianVec)) = -meridianVec := by
  rw [torus3FirstHomologyEquiv_singularHomologyMap_torus3Map, LinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [meridianVec_def]

/-- Doubling every coordinate of the three-torus is not injective: it sends `(1/2, 0, 0)` to `0`. -/
example : ¬ Function.Injective (torus3Map ((2 : ℤ) • 1)) := by
  intro h
  have hx : torus3Map ((2 : ℤ) • 1) (((1 / 2 : ℝ) : UnitAddCircle), 0, 0) =
      torus3Map ((2 : ℤ) • 1) 0 := by
    simp only [torus3Map_apply, map_zero]
    simp [← AddCircle.coe_zsmul, AddCircle.coe_period]
  -- The point `1/2` of the circle is not `0`, since `1/2` is not an integer.
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((AddCircle.coe_eq_zero_iff _).mp (congrArg Prod.fst (h hx)))
  have hk' : ((k * 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linear_combination 2 * (by simpa using hk : (k : ℝ) = 1 / 2)
  have := Int.cast_inj.mp hk'
  omega

/-- Doubling every coordinate of the three-torus acts on first homology with determinant `8`. -/
example :
    LinearMap.det (singularHomologyMap ℤ 1 (torus3Map ((2 : ℤ) • 1)).toContinuousMap) = 8 := by
  rw [det_singularHomologyMap_torus3Map, det_smul, det_one]
  norm_num

end TauCeti.TorusSurgeryThreeTorus.Examples
