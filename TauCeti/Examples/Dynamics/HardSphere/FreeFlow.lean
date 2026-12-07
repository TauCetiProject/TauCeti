/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.Configurations
public import TauCeti.Dynamics.HardSphere.FreeFlow.Invariants
public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus
public import TauCeti.Examples.Dynamics.HardSphere.Scattering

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
* **Collision invariants.** The free flow moves the positions of the scattering witness pair,
  velocities `(0, 0.9)` and `(0.9, 0)`, but changes neither the total momentum `P = (0.9, 0.9)`
  nor the kinetic energy `H = 0.81`.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere _root_.HardSphere FlatPositionSpace

/-- **Check: free flow on the unit torus.** `S_1(π 0, e₁) = (π 0, e₁)` in `𝕋²`, where
`e₁ = EuclideanSpace.single 0 1 = (1, 0)`. -/
theorem freeFlow_unitTorus :
    freeFlow 2 (UnitFlatTorus 2) 1 1 ![(0, EuclideanSpace.single 0 1)] =
      ![(0, EuclideanSpace.single 0 1)] := by
  funext i
  fin_cases i
  simp [LatticeTorus.cover_eq]

/-- **Check: free flow in the plane.** `S_2(0, (1, 0)) = ((2, 0), (1, 0))`, where
`(1, 0) = EuclideanSpace.single 0 1`. -/
theorem freeFlow_euclidean_two :
    freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 1 2 ![(0, EuclideanSpace.single 0 1)] =
      ![((2 : ℝ) • EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)] := by
  funext i
  fin_cases i
  simp

/-- Two spheres at `(2, 0)` and `0` with velocities `(−1, 0)` and `0` start in the closed
hard-core set at `ε = 1`. -/
theorem approaching_mem_hardCoreSet :
    (![((2 : ℝ) • EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1), (0, 0)] :
      Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ∈ hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_iff_norm]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [norm_smul]
  · simp [norm_smul]
  · exact absurd rfl hij

/-- **Check: `S_t` does not preserve the closed hard-core set.** The two spheres of
`approaching_mem_hardCoreSet`, at `(2, 0)` and `0` with velocities `(−1, 0)` and `0`, are at
distance `0.5 < 1` at time `1.5`. -/
theorem freeFlow_approaching_notMem_hardCoreSet :
    freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 (3 / 2)
      ![((2 : ℝ) • EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1), (0, 0)] ∉
        hardCoreSet 1 2 := by
  rw [mem_hardCoreSet_iff_norm]
  intro h
  have h01 := h (show (0 : Fin 2) ≠ 1 by decide)
  simp [freeFlow_apply, ← neg_smul, ← add_smul, norm_smul] at h01
  norm_num at h01

/-- **Check: the boost needs the position correction.** For one particle on the line at rest at
`0`, with `t = c = 1` and the unit vector `EuclideanSpace.single 0 1` of the line:
`S_1 B_1 = (1, 1)`, `B_1 S_1 = (0, 1)`, and `A_1 B_1 S_1 = (1, 1)`. -/
theorem freeFlow_boostVelocities_line :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 (boostVelocities e ![(0, 0)]) = ![(e, e)] ∧
      boostVelocities e (freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 ![(0, 0)]) = ![(0, e)] ∧
      translatePositions (cover ((1 : ℝ) • e))
          (boostVelocities e (freeFlow 1 (EuclideanSpace ℝ (Fin 1)) 1 1 ![(0, 0)])) =
        ![(e, e)] := by
  intro e
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [e]

/-- The scattering witness pair `witnessV`, `witnessW` placed at the origin of the plane. -/
abbrev witnessState : Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  ![(0, witnessV), (0, witnessW)]

/-- **Check: the free flow moves positions.** At time `1` the first particle of the witness
state has moved from `0` to `(0, 0.9)`. -/
theorem freeFlow_witnessState_fst :
    (freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 1 witnessState 0).1 = witnessV := by
  simp

/-- **Check: the free flow keeps `P` and `H`** of the witness state, `(0.9, 0.9)` and `0.81`. -/
theorem totalMomentum_freeFlow_witnessState_and_kineticEnergy :
    totalMomentum (fun i ↦ (freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 1 witnessState i).2) =
        (9 / 10 : ℝ) • (e₀ + ey) ∧
      kineticEnergy (fun i ↦ (freeFlow 2 (EuclideanSpace ℝ (Fin 2)) 2 1 witnessState i).2) =
        81 / 100 := by
  rw [totalMomentum_freeFlow, kineticEnergy_freeFlow]
  have hv : (fun i ↦ (witnessState i).2) = ![witnessV, witnessW] := by
    funext i
    fin_cases i <;> simp
  rw [hv]
  exact ⟨totalMomentum_scatter_witness.2, kineticEnergy_scatter_witness.2⟩

end TauCeti.Examples.HardSphere
