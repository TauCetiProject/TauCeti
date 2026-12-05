/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.FreeFlow.Invariants
public import TauCeti.Dynamics.HardSphere.Scattering
public import TauCeti.Examples.Dynamics.HardSphere.ContactScatter
public import TauCeti.Examples.Dynamics.HardSphere.Contacts

/-!
# Examples: the scattering map and collision invariants

Checks of the scattering map `σ_ν(v, w) = (v − ⟨v − w, ν⟩ν, w + ⟨v − w, ν⟩ν)`
(`TauCeti.HardSphere.scatter`) in the plane, with `e₀ = (1, 0)` (`TauCeti.Examples.HardSphere.e₀`),
`ey = (0, 1)` (`TauCeti.Examples.HardSphere.ey`) and `ν = e₀`, and of the total momentum `P` and
kinetic energy `H` of velocity configurations.

* **The witness.** For `v = (0, 0.9)` and `w = (0.9, 0)`, `⟨v − w, ν⟩ = −0.9` (an incoming pair)
  and `σ_ν(v, w) = ((0.9, 0.9), 0)`, with `|v'|² + |w'|² = 1.62 + 0 = 0.81 + 0.81`. The momentum
  `(0.9, 0.9)` and the energy `H = 0.81` of the pair are unchanged.
* **Head-on.** `σ_ν((1, 0), (−1, 0)) = ((−1, 0), (1, 0))`: equal masses exchange normal velocities.
* **Fixed pairs.** `v = w` is fixed, and so is the grazing pair `v = (0, 1)`, `w = 0`.
* **Non-example: separate reflection.** Reflecting each velocity separately,
  `v ↦ v − 2⟨v, ν⟩ν`, sends `((1, 0), 0)` to `((−1, 0), 0)`: it preserves `H` but changes `P`
  from `(1, 0)` to `(−1, 0)`.
* **Free flow.** The free flow moves the positions of the witness pair but changes neither `P`
  nor `H`.
-/

public section

noncomputable section

namespace TauCeti.Examples.HardSphere

open TauCeti.HardSphere
open scoped InnerProductSpace

/-- The incoming velocity `v = (0, 0.9)` of the witness. -/
abbrev witnessV : EuclideanSpace ℝ (Fin 2) := (9 / 10 : ℝ) • ey

/-- The incoming velocity `w = (0.9, 0)` of the witness. -/
abbrev witnessW : EuclideanSpace ℝ (Fin 2) := (9 / 10 : ℝ) • e₀

/-- **Check: the witness is incoming.** `⟨v − w, e₀⟩ = −0.9`. -/
theorem inner_witness : ⟪witnessV - witnessW, e₀⟫_ℝ = -(9 / 10) := by
  simp [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

/-- **Check: scattering the witness.** `σ_{e₀}((0, 0.9), (0.9, 0)) = ((0.9, 0.9), 0)`. -/
theorem scatter_witness :
    scatter e₀ (witnessV, witnessW) = ((9 / 10 : ℝ) • (e₀ + ey), 0) := by
  rw [scatter_apply]
  simp only [inner_witness, Prod.mk.injEq]
  constructor <;> module

/-- `|(0.9, 0.9)|² = 1.62`. -/
theorem norm_sq_witness_out : ‖(9 / 10 : ℝ) • (e₀ + ey)‖ ^ 2 = 81 / 50 := by
  rw [EuclideanSpace.norm_sq_eq]
  norm_num [Fin.sum_univ_two]

/-- **Check: energy at the witness.** `|v'|² + |w'|² = 1.62 + 0 = 0.81 + 0.81 = |v|² + |w|²`. -/
theorem norm_sq_add_scatter_witness :
    ‖(scatter e₀ (witnessV, witnessW)).1‖ ^ 2 + ‖(scatter e₀ (witnessV, witnessW)).2‖ ^ 2 =
      81 / 50 ∧ ‖witnessV‖ ^ 2 + ‖witnessW‖ ^ 2 = 81 / 50 := by
  refine ⟨?_, ?_⟩
  · rw [scatter_witness, norm_sq_witness_out]
    simp
  · norm_num [norm_smul]

/-- **Check: momentum at the witness.** The total momentum `(0.9, 0.9)` is unchanged. -/
theorem totalMomentum_scatter_witness :
    totalMomentum ![(scatter e₀ (witnessV, witnessW)).1, (scatter e₀ (witnessV, witnessW)).2] =
        (9 / 10 : ℝ) • (e₀ + ey) ∧
      totalMomentum ![witnessV, witnessW] = (9 / 10 : ℝ) • (e₀ + ey) := by
  refine ⟨?_, ?_⟩
  · simp [totalMomentum_def, scatter_witness]
  · simp only [totalMomentum_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module

/-- **Check: energy at the witness.** The kinetic energy `0.81` is unchanged. -/
theorem kineticEnergy_scatter_witness :
    kineticEnergy ![(scatter e₀ (witnessV, witnessW)).1, (scatter e₀ (witnessV, witnessW)).2] =
        81 / 100 ∧
      kineticEnergy ![witnessV, witnessW] = 81 / 100 := by
  refine ⟨?_, ?_⟩
  · simp only [kineticEnergy_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      scatter_witness, norm_sq_witness_out]
    norm_num
  · norm_num [kineticEnergy_def, Fin.sum_univ_two, norm_smul]

/-- **Check: head-on collision.** `σ_{e₀}((1, 0), (−1, 0)) = ((−1, 0), (1, 0))`. -/
theorem scatter_headOn : scatter e₀ (e₀, -e₀) = (-e₀, e₀) := by
  rw [scatter_apply]
  simp only [sub_neg_eq_add, inner_add_left, inner_e₀_self, Prod.mk.injEq]
  constructor <;> module

/-- **Check: a grazing pair is fixed.** `σ_{e₀}((0, 1), 0) = ((0, 1), 0)`. -/
theorem scatter_grazing : scatter e₀ (ey, 0) = (ey, 0) :=
  scatter_eq_self_of_inner_sub_eq_zero _ _ (by simp [EuclideanSpace.inner_single_left])

/-- **Check: equal velocities are fixed**, by the general `TauCeti.HardSphere.scatter_diag`. -/
example (v : EuclideanSpace ℝ (Fin 2)) : scatter e₀ (v, v) = (v, v) :=
  scatter_diag _ v

/-- The separate reflection of each velocity in the hyperplane `ν^⊥`, which for a unit `ν` is
`(v, w) ↦ (v − 2⟨v, ν⟩ν, w − 2⟨w, ν⟩ν)`. -/
def separateReflection (ν : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  Prod.map (ℝ ∙ ν)ᗮ.reflection (ℝ ∙ ν)ᗮ.reflection

/-- The separate reflection sends `((1, 0), 0)` to `((−1, 0), 0)`. -/
theorem separateReflection_e₀_zero : separateReflection e₀ (e₀, 0) = (-e₀, 0) :=
  Prod.ext (Submodule.reflection_orthogonalComplement_singleton_eq_neg e₀) (map_zero _)

/-- **Non-example: separate reflection.** It preserves the kinetic energy of `((1, 0), 0)` but
changes its total momentum from `(1, 0)` to `(−1, 0)`. -/
theorem kineticEnergy_separateReflection_and_totalMomentum_eq_neg :
    kineticEnergy ![(separateReflection e₀ (e₀, 0)).1, (separateReflection e₀ (e₀, 0)).2] =
        kineticEnergy ![e₀, 0] ∧
      totalMomentum ![e₀, 0] = e₀ ∧
      totalMomentum ![(separateReflection e₀ (e₀, 0)).1, (separateReflection e₀ (e₀, 0)).2] =
        -e₀ ∧ e₀ ≠ -e₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kineticEnergy_def, separateReflection_e₀_zero]
  · simp [totalMomentum_def]
  · simp [totalMomentum_def, separateReflection_e₀_zero]
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0

/-- The witness pair placed at the origin of the plane. -/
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
