/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Tactic.NormNum

/-!
# Examples: worked values of the Dobrushin coefficient

Worked values of `ProbabilityTheory.Kernel.dobrushinCoeff`, the largest half total variation
distance between two rows of a kernel.

* The two-state chain moving from `false` to `true` with probability `3/10` and back with
  probability `1/10` has coefficient `|1 - 3/10 - 1/10| = 3/5`.
* A constant kernel has coefficient `0`, and so does every Markov kernel on one state, while the
  identity kernel on two states has coefficient `1`. Without the factor `1/2` in the coefficient
  the identity would get `2`, the total variation distance between two distinct point masses.
* On `ZMod 3`, the fair nearest-neighbour walk `TauCeti.Probability.cycleStep 3 half`, whose row
  at `x` is uniform on the two states other than `x`, has coefficient `1/2`, computed by the
  row-overlap formula `ProbabilityTheory.Kernel.dobrushinCoeff_eq_one_sub_iInf_sum_min`: two
  distinct rows share exactly one state, with mass `1/2`. Every column has least entry `0`, so
  the column-minimum bound `ProbabilityTheory.Kernel.dobrushinCoeff_le_one_sub_sum_iInf` only
  gives `1`: that bound can be far from the coefficient.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Memorandum UCB/ERL M85/23, University of California, Berkeley, 1985,
  Definition 4.2, p. 17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open scoped ENNReal

namespace TauCeti.Examples.Dobrushin

/-! ### The two-state chain -/

/-- The switching probability `3/10`. -/
def threeTenths : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩

/-- The switching probability `1/10`. -/
def oneTenth : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩

/-- The switching probability `threeTenths` is the real number `3/10`. -/
@[simp] theorem coe_threeTenths : (threeTenths : ℝ) = 3 / 10 := (rfl)

/-- The switching probability `oneTenth` is the real number `1/10`. -/
@[simp] theorem coe_oneTenth : (oneTenth : ℝ) = 1 / 10 := (rfl)

-- The two-state chain with `a = 3/10` and `b = 1/10` has coefficient `3/5`.
example : (twoStateChain threeTenths oneTenth).dobrushinCoeff = 3 / 5 := by
  norm_num [threeTenths, oneTenth, abs_of_pos]

/-! ### Constant, identity and one-state kernels -/

-- A constant kernel has identical rows, hence coefficient `0`.
example {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsFiniteMeasure ρ] :
    (Kernel.const α ρ).dobrushinCoeff = 0 :=
  (Kernel.tvBetweenStarts_one_eq_zero_iff _).2 fun _ _ ↦ rfl

-- On one state every kernel has coefficient `0`.
example (κ : Kernel Unit Unit) : κ.dobrushinCoeff = 0 :=
  Kernel.tvBetweenStarts_of_subsingleton κ 1

-- The identity kernel on two states has coefficient `1`.
example : (1 : Kernel Bool Bool).dobrushinCoeff = 1 :=
  Kernel.dobrushinCoeff_one

-- Without the factor `1/2`, the distance between the two rows of the identity would be `2`.
example : tvDist ((1 : Kernel Bool Bool) false) ((1 : Kernel Bool Bool) true) = 2 := by
  simp

/-! ### The nearest-neighbour walk on three states -/

/-- The fair nearest-neighbour walk `cycleStep 3 half` on `ZMod 3` gives mass `0` to the current
state and `1/2` to each of the two others. -/
theorem cycleStep_three_half_real_singleton (x z : ZMod 3) :
    (cycleStep 3 half x).real {z} = if z = x then 0 else 1 / 2 := by
  have h₁ : x + 1 ≠ x - 1 := by revert x; decide
  have h₂ : x + 1 ≠ x := by revert x; decide
  have h₃ : x - 1 ≠ x := by revert x; decide
  obtain rfl | rfl | rfl : z = x + 1 ∨ z = x - 1 ∨ x = z := by revert x z; decide
  · simp [h₁, h₂, coe_half]
  · simp [h₁, coe_half]
    norm_num
  · simp [h₂, h₃]

/-- Two rows of `cycleStep 3 half` overlap with total mass `1` if they are equal and `1/2`
otherwise. -/
theorem sum_min_cycleStep_three_half (x y : ZMod 3) :
    ∑ z, min ((cycleStep 3 half x).real {z}) ((cycleStep 3 half y).real {z}) =
      if x = y then 1 else 1 / 2 := by
  simp only [cycleStep_three_half_real_singleton]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  all_goals obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
  all_goals norm_num +decide

/-- By the row-overlap formula, the coefficient of `cycleStep 3 half` is `1/2`. -/
theorem dobrushinCoeff_cycleStep_three_half : (cycleStep 3 half).dobrushinCoeff = 1 / 2 := by
  rw [Kernel.dobrushinCoeff_eq_one_sub_iInf_sum_min]
  simp only [sum_min_cycleStep_three_half]
  have hinf : (⨅ p : ZMod 3 × ZMod 3, if p.1 = p.2 then (1 : ℝ) else 1 / 2) = 1 / 2 := by
    refine le_antisymm ?_ (le_ciInf fun p ↦ by split_ifs <;> norm_num)
    exact ciInf_le_of_le (Set.finite_range _).bddBelow (0, 1) (by norm_num +decide)
  rw [hinf]
  norm_num

/-- Every column of `cycleStep 3 half` has least entry `0`, so the column-minimum bound on its
coefficient is `1`, twice the true value `dobrushinCoeff_cycleStep_three_half`. -/
theorem sum_iInf_cycleStep_three_half : ∑ z, ⨅ x, (cycleStep 3 half x).real {z} = 0 := by
  refine Finset.sum_eq_zero fun z _ ↦ le_antisymm ?_ (le_ciInf fun x ↦ measureReal_nonneg)
  exact ciInf_le_of_le (Set.finite_range _).bddBelow z
    (by rw [cycleStep_three_half_real_singleton]; simp)

end TauCeti.Examples.Dobrushin
