/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.KakutaniTower

/-!
# Checks for Kakutani towers

Over the swap `not` of the two points of `Bool`, with counting measure and constant height `2`:

* the tower map is the cyclic permutation
  `(false, 0) ↦ (false, 1) ↦ (true, 0) ↦ (true, 1) ↦ (false, 0)` of the four points of the tower;
* every point of the tower has tower measure `1` and the tower has total mass `4`, so the
  normalized tower measure is uniform;
* the induced map of the tower on its base is the swap.

If instead the top of each column returned to the bottom of the same column (the tower over the
identity), the tower map would consist of two `2`-cycles and its induced map on the base would be
the identity.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.KakutaniTower

/-- The constant height `2`. -/
def heightTwo : Bool → ℕ+ := fun _ ↦ 2

theorem heightTwo_apply (b : Bool) : heightTwo b = 2 :=
  (rfl)

theorem measurable_heightTwo : Measurable fun b ↦ (heightTwo b : ℕ) :=
  measurable_const

/-- **Check.** Over the swap with height `2`, the tower map is a cyclic permutation of the four
points of the tower. -/
theorem kakutaniTowerMap_not_heightTwo :
    kakutaniTowerMap not heightTwo (false, 0) = (false, 1) ∧
      kakutaniTowerMap not heightTwo (false, 1) = (true, 0) ∧
        kakutaniTowerMap not heightTwo (true, 0) = (true, 1) ∧
          kakutaniTowerMap not heightTwo (true, 1) = (false, 0) := by
  simp [kakutaniTowerMap_def, heightTwo_apply]

/-- **Check.** Over the swap with height `2`, the fourth iterate of the tower map fixes every
point of the tower. -/
theorem iterate_four_kakutaniTowerMap_not_heightTwo {p : Bool × ℕ}
    (hp : p ∈ kakutaniTowerSet heightTwo) : (kakutaniTowerMap not heightTwo)^[4] p = p := by
  obtain ⟨b, k⟩ := p
  have hk : k < 2 := by simpa [heightTwo_apply] using hp
  interval_cases k <;> cases b <;> simp [kakutaniTowerMap_def, heightTwo_apply]

/-- **Check.** Every point of the tower over the swap with height `2` has tower measure `1` for
counting measure on the base. -/
theorem kakutaniTowerMeasure_singleton {b : Bool} {k : ℕ} (hk : k < 2) :
    kakutaniTowerMeasure Measure.count heightTwo {(b, k)} = 1 := by
  rw [kakutaniTowerMeasure_apply measurable_heightTwo (measurableSet_singleton _)]
  rw [tsum_eq_single k fun j hj ↦ by simp [hj]]
  simp [heightTwo_apply, hk]

/-- **Check.** The tower over the swap with height `2` has total mass `4`. -/
theorem kakutaniTowerMeasure_univ_heightTwo :
    kakutaniTowerMeasure Measure.count heightTwo univ = 4 := by
  rw [kakutaniTowerMeasure_univ measurable_heightTwo, lintegral_count]
  simp [heightTwo_apply]
  norm_num

/-- **Check.** The induced map of the tower over the swap on its base is the swap. -/
theorem inducedMap_not_heightTwo (b : Bool) :
    inducedMap (kakutaniTowerMap not heightTwo) kakutaniTowerBase (b, 0) = (!b, 0) :=
  inducedMap_kakutaniTowerMap b

/-- **Check.** Over the identity with height `2`, the top of each column returns to the bottom of
the same column: the tower map has the two `2`-cycles `(b, 0) ↦ (b, 1) ↦ (b, 0)`, and its induced
map on the base is the identity. -/
theorem kakutaniTowerMap_id_heightTwo (b : Bool) :
    kakutaniTowerMap id heightTwo (b, 0) = (b, 1) ∧
      kakutaniTowerMap id heightTwo (b, 1) = (b, 0) ∧
        inducedMap (kakutaniTowerMap id heightTwo) kakutaniTowerBase (b, 0) = (b, 0) :=
  ⟨by simp [kakutaniTowerMap_def, heightTwo_apply],
    by simp [kakutaniTowerMap_def, heightTwo_apply], inducedMap_kakutaniTowerMap b⟩

end TauCeti.Examples.KakutaniTower
