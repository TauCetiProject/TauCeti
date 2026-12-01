/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.FriedrichsScheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Checks for Friedrichs' scheme

* **Lax–Friedrichs.** For `n = 1`, `A¹ = c`, `B = 0` and `F = 0`, one step is
  `u^{m+1}_j = ½(1 − μc) u^m_{j+1} + ½(1 + μc) u^m_{j−1}` with `μ = k/h`
  (`friedrichsStep_laxFriedrichs`).
* At `μ c = 1` this is the exact transport `u^{m+1}_j = u^m_{j−1}`
  (`friedrichsStep_laxFriedrichs_of_mul_eq`).
* For `n = N = 1`, `A¹ = 0`, `B = 0`, `F = 0` and `v = δ₀`, one step averages `δ₀` to
  `½(δ₁ + δ₋₁)` (`friedrichsStep_delta`), of squared norm `h/2` (`gridNormSq_friedrichsStep_delta`);
  without the averaging term the step would return `δ₀`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

variable {N : ℕ}

/-- In one dimension the coordinate direction is the lattice vector `1`. -/
private theorem single_zero_one : (Pi.single (0 : Fin 1) 1 : Fin 1 → ℤ) = 1 := by
  funext i
  rw [Subsingleton.elim i 0, Pi.single_eq_same, Pi.one_apply]

/-- **Lax–Friedrichs.** For `n = 1`, constant coefficient `A¹ = c`, `B = 0` and `F = 0`, one step
of Friedrichs' scheme is `u_j ↦ ½(1 − μc) u_{j+1} + ½(1 + μc) u_{j−1}` with `μ = k/h`. -/
theorem friedrichsStep_laxFriedrichs (h k c : ℝ) (v : State 1 N) (j : Fin 1 → ℤ) :
    friedrichsStep h k (fun _ _ ↦ c • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 v j =
      ((1 - k / h * c) / 2) • v (j + 1) + ((1 + k / h * c) / 2) • v (j - 1) := by
  rw [friedrichsStep_apply, Fin.sum_univ_one, single_zero_one]
  simp only [smul_mulVec, one_mulVec, Finsupp.coe_zero, Pi.zero_apply, zero_mulVec, sub_zero,
    smul_zero, add_zero, Nat.cast_one, mul_one]
  have : k / (2 * h) * c = k / h * c / 2 := by ring
  rw [smul_smul, this]
  module

/-- At `μ c = 1` the Lax–Friedrichs step is the exact transport `u_j ↦ u_{j−1}`. -/
theorem friedrichsStep_laxFriedrichs_of_mul_eq {h k c : ℝ} (hkc : k / h * c = 1)
    (v : State 1 N) (j : Fin 1 → ℤ) :
    friedrichsStep h k (fun _ _ ↦ c • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 v j = v (j - 1) := by
  rw [friedrichsStep_laxFriedrichs, hkc]
  norm_num

/-- The unit state `δ₀` with one component. -/
noncomputable def delta : State 1 1 := Finsupp.single 0 fun _ ↦ 1

/-- **Averaging.** For `n = N = 1`, `A¹ = 0`, `B = 0` and `F = 0`, one step of the scheme sends
`δ₀` to `½(δ₁ + δ₋₁)`. -/
theorem friedrichsStep_delta (h k : ℝ) :
    friedrichsStep h k 0 0 0 delta =
      (1 / 2 : ℝ) • (Finsupp.single 1 (fun _ ↦ 1) + Finsupp.single (-1) fun _ ↦ 1) := by
  ext j c
  rw [friedrichsStep_apply, Fin.sum_univ_one, single_zero_one]
  simp only [delta, Pi.zero_apply, zero_mulVec, smul_zero, sub_zero, Finsupp.coe_zero,
    Matrix.zero_mulVec, Nat.cast_one, mul_one, Finsupp.smul_apply, Finsupp.add_apply,
    Pi.smul_apply, Pi.add_apply, Finsupp.single_apply]
  have h1 : (0 = j + 1) ↔ (-1 = j) := by rw [eq_comm, add_eq_zero_iff_eq_neg, eq_comm]
  have h2 : (0 = j - 1) ↔ (1 = j) := by rw [eq_comm, sub_eq_zero, eq_comm]
  simp only [h1, h2]
  split_ifs <;> norm_num

/-- The averaged state `½(δ₁ + δ₋₁)` has squared norm `h/2`. -/
theorem gridNormSq_friedrichsStep_delta (h k : ℝ) :
    gridNormSq h (friedrichsStep h k 0 0 0 delta) = h / 2 := by
  have hne : (1 : Fin 1 → ℤ) ≠ -1 := fun e ↦ by simpa using congrFun e 0
  rw [friedrichsStep_delta, gridNormSq_eq_sum_of_subset h _ (s := {1, -1}) ?_,
    Finset.sum_pair hne]
  · simp [hne, hne.symm, dotProduct]
    ring
  · intro j hj
    by_contra hjs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjs
    refine Finsupp.mem_support_iff.1 hj ?_
    simp [Ne.symm hjs.1, Ne.symm hjs.2]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
