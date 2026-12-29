/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Dynamics.NBody.Sundman
import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Sundman's inequality: checks

Checks of `TauCeti.NBody.sundman_inequality`, `|C|² + (Σ mⱼ ⟪xⱼ, vⱼ⟫)² ≤ 2 I T`.

* In `ℝ³` and `ℝ²` the definition of `|C|²` is the usual one, by the cross product and by the
  scalar angular momentum.
* For one body it is an equality (`TauCeti.NBody.angularMomentumSq_add_sq_fin_one`), so the
  constant `2` cannot be lowered. At `x = (1, 2, 3)`, `v = (-2, 0, 5)` and mass `1` both sides are
  `406 = 14 · 29`.
* Nonnegative masses are needed: for masses `1, -1` at the same point `(1, 0)`, with velocities
  `(0, 1)` and `0`, the inequality would read `1 ≤ 0`.
-/

public section

namespace TauCeti.Examples.NBodySundman

open TauCeti.NBody
open scoped RealInnerProductSpace

/-- In `ℝ³` the squared norm `|C|²` is that of the vector `Σ mⱼ xⱼ × vⱼ`. -/
theorem angularMomentumSq_eq_norm_cross_sq {n : ℕ} (m : Fin n → ℝ)
    (x v : Fin n → EuclideanSpace ℝ (Fin 3)) :
    angularMomentumSq m x v = ‖∑ j, m j • euclideanCrossProduct (x j) (v j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, angularMomentumSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  simp only [euclideanCrossProduct_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross]
  ring

/-- In `ℝ²` the squared norm `|C|²` is the square of the number `Σ mⱼ (xⱼ₁ vⱼ₂ - xⱼ₂ vⱼ₁)`. -/
theorem angularMomentumSq_eq_sq {n : ℕ} (m : Fin n → ℝ) (x v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    angularMomentumSq m x v = (∑ j, m j * (x j 0 * v j 1 - x j 1 * v j 0)) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, angularMomentumSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm_mul_areaForm]
  simp only [Orientation.areaForm_to_volumeForm,
    EuclideanSpace.volumeForm_basisFun_orientation_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- One body of mass `1` at `(1, 2, 3)` with velocity `(-2, 0, 5)`: both sides are `406`. -/
theorem sundman_one_body_values :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 2, 3]
    let v : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[-2, 0, 5]
    angularMomentumSq 1 x v = 237 ∧ ∑ j, (1 : Fin 1 → ℝ) j * ⟪x j, v j⟫ = 13 ∧
      2 * inertia 1 x * kineticEnergy 1 v = 406 := by
  norm_num [angularMomentumSq_def, inertia_def, kineticEnergy_def, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_three]

/-- **Nonnegative masses are needed**: masses `1, -1` at `(1, 0)` with velocities `(0, 1)` and `0`
give `|C|² = 1` and `I = 0`. -/
theorem not_sundman_of_neg_mass :
    let m : Fin 2 → ℝ := ![1, -1]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1], 0]
    2 * inertia m x * kineticEnergy m v <
      angularMomentumSq m x v + (∑ j, m j * ⟪x j, v j⟫) ^ 2 := by
  norm_num [angularMomentumSq_def, inertia_def, kineticEnergy_def, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_two]

end TauCeti.Examples.NBodySundman
