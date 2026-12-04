/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.FreeFlow.Basic
public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus

/-!
# Examples: free transport of hard spheres

Checks of the free flow `S_t(X, V) = (X + π(t V), V)` (`TauCeti.HardSphere.freeFlow`).

* **Unit torus.** In the unit flat torus of dimension `2`, `S_1(π 0, e₁) = (π 0, e₁)`: the
  displacement `e₁` lies in the lattice.
* **Euclidean plane.** `S_2(0, (1, 0)) = ((2, 0), (1, 0))`.
* **`S_t` does not preserve the hard-core set.** In the plane with `ε = 1`, positions `(2, 0)`,
  `0` and velocities `(−1, 0)`, `0` lie in the closed hard-core set `hardCoreSet 1 2`, but at
  time `1.5` the distance is `0.5` and the configuration has left it.
* **The boost needs the position correction.** For one particle on the line with `x = v = 0` and
  `t = c = 1`, `S_1 B_1(0, 0) = (1, 1)` while `B_1 S_1(0, 0) = (0, 1)`; the corrected right side
  `A_1 B_1 S_1(0, 0) = (1, 1)` agrees.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere _root_.HardSphere FlatPositionSpace

/-- The unit vector `(1, 0)` of `ℝ²`. -/
abbrev e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- **Check: free flow on the unit torus.** `S_1(π 0, e₁) = (π 0, e₁)` in `𝕋²`. -/
theorem freeFlow_unitTorus :
    freeFlow 2 (UnitFlatTorus 2) 1 1 ![(0, e₂)] = ![(0, e₂)] := by
  funext i
  fin_cases i
  simp [LatticeTorus.cover_eq]

/-- **Check: free flow in the plane.** `S_2(0, (1, 0)) = ((2, 0), (1, 0))`. -/
theorem freeFlow_euclidean_two :
    freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 1 2 ![(0, e₂)] = ![((2 : ℝ) • e₂, e₂)] := by
  funext i
  fin_cases i
  simp

/-- Two spheres at `(2, 0)` and `0` with velocities `(−1, 0)` and `0`. -/
def approaching : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![((2 : ℝ) • e₂, -e₂), (0, 0)]

theorem norm_smul_e₂ (r : ℝ) : ‖r • e₂‖ = |r| := by
  simp [norm_smul]

/-- The approaching pair starts in the closed hard-core set at `ε = 1`. -/
theorem approaching_mem_hardCoreSet : approaching ∈ hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_iff_norm]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [approaching, norm_smul_e₂]
  · simp [approaching, norm_smul_e₂]
  · exact absurd rfl hij

/-- **Check: `S_t` does not preserve the closed hard-core set.** At time `1.5` the approaching
pair is at distance `0.5 < 1`. -/
theorem freeFlow_approaching_notMem_hardCoreSet :
    freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 (3 / 2) approaching ∉ hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_iff_norm]
  intro h
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  have hpos : (2 : ℝ) • e₂ + (3 / 2 : ℝ) • -e₂ -
      (0 + (3 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2))) = (1 / 2 : ℝ) • e₂ := by
    module
  simp only [freeFlow_apply, approaching, Matrix.cons_val_zero, Matrix.cons_val_one,
    cover_euclidean] at h01
  rw [hpos, norm_smul_e₂] at h01
  norm_num at h01

/-- The unit vector of the line. -/
abbrev e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- **Check: the boost needs the position correction.** For one particle on the line at rest at
`0`, with `t = c = 1`: `S_1 B_1 = (1, 1)`, `B_1 S_1 = (0, 1)`, and `A_1 B_1 S_1 = (1, 1)`. -/
theorem freeFlow_boostVelocities_line :
    freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 (boostVelocities e₁ ![(0, 0)]) = ![(e₁, e₁)] ∧
      boostVelocities e₁ (freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 ![(0, 0)]) = ![(0, e₁)] ∧
      translatePositions (cover ((1 : ℝ) • e₁))
          (boostVelocities e₁ (freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 ![(0, 0)])) =
        ![(e₁, e₁)] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp

end TauCeti.Examples.HardSphere
