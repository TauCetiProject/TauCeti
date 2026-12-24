/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Tactic.FinCases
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
* On `Fin 3`, the kernel whose row at `x` is uniform on the two states other than `x` has
  coefficient `1/2`, computed by the row-overlap formula
  `ProbabilityTheory.Kernel.dobrushinCoeff_eq_one_sub_iInf_sum_min`: two distinct rows share
  exactly one state, with mass `1/2`. Every column has least entry `0`, so the column-minimum
  bound `ProbabilityTheory.Kernel.dobrushinCoeff_le_one_sub_sum_iInf` only gives `1`: that bound
  can be far from the coefficient.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Memorandum UCB/ERL M85/23, University of California, Berkeley, 1985,
  Definition 4.2, p. 17.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.Dobrushin

/-! ### The two-state chain -/

/-- The switching probability `3/10`. -/
def threeTenths : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩

/-- The switching probability `1/10`. -/
def oneTenth : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩

-- The two-state chain with `a = 3/10` and `b = 1/10` has coefficient `3/5`.
example : (twoStateChain threeTenths oneTenth).dobrushinCoeff = 3 / 5 := by
  rw [dobrushinCoeff_twoStateChain]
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

/-! ### Moving to one of the two other states of `Fin 3` -/

/-- The kernel on `Fin 3` whose row at `x` is uniform on the two states other than `x`. -/
def otherTwo : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x ↦ (2⁻¹ : ℝ≥0∞) • (Measure.dirac (x + 1) + Measure.dirac (x + 2))

/-- The row of `otherTwo` at `x` is the average of the point masses at `x + 1` and `x + 2`. -/
theorem otherTwo_apply (x : Fin 3) :
    otherTwo x = (2⁻¹ : ℝ≥0∞) • (Measure.dirac (x + 1) + Measure.dirac (x + 2)) :=
  (rfl)

/-- The row of `otherTwo` at `x` gives mass `0` to `x` and `1/2` to each other state. -/
theorem otherTwo_real_singleton (x z : Fin 3) :
    (otherTwo x).real {z} = if z = x then 0 else 1 / 2 := by
  fin_cases x <;> fin_cases z <;> simp [otherTwo_apply, measureReal_def]

instance : IsMarkovKernel otherTwo :=
  ⟨fun x ↦ ⟨by
    rw [otherTwo_apply, smul_apply, add_apply, measure_univ, measure_univ,
      smul_eq_mul, one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

/-- Two rows of `otherTwo` overlap with total mass `1` if they are equal and `1/2` otherwise. -/
theorem sum_min_otherTwo (x y : Fin 3) :
    ∑ z, min ((otherTwo x).real {z}) ((otherTwo y).real {z}) = if x = y then 1 else 1 / 2 := by
  simp only [otherTwo_real_singleton, Fin.sum_univ_three]
  fin_cases x <;> fin_cases y <;> norm_num

/-- By the row-overlap formula, the coefficient of `otherTwo` is `1/2`. -/
theorem dobrushinCoeff_otherTwo : otherTwo.dobrushinCoeff = 1 / 2 := by
  rw [Kernel.dobrushinCoeff_eq_one_sub_iInf_sum_min]
  simp only [sum_min_otherTwo]
  have hinf : (⨅ p : Fin 3 × Fin 3, if p.1 = p.2 then (1 : ℝ) else 1 / 2) = 1 / 2 := by
    refine le_antisymm ?_ (le_ciInf fun p ↦ by split_ifs <;> norm_num)
    exact ciInf_le_of_le (Set.finite_range _).bddBelow (0, 1) (by norm_num)
  rw [hinf]
  norm_num

/-- Every column of `otherTwo` has least entry `0`, so the column-minimum bound on its
coefficient is `1`, twice the true value `dobrushinCoeff_otherTwo`. -/
theorem sum_iInf_otherTwo : ∑ z, ⨅ x, (otherTwo x).real {z} = 0 := by
  refine Finset.sum_eq_zero fun z _ ↦ le_antisymm ?_ (le_ciInf fun x ↦ measureReal_nonneg)
  exact ciInf_le_of_le (Set.finite_range _).bddBelow z (by simp [otherTwo_real_singleton])

end TauCeti.Examples.Dobrushin
