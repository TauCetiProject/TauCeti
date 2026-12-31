/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Tactic.NormNum

/-!
# Examples: the Dobrushin coefficient on small state spaces

Worked examples for `ProbabilityTheory.Kernel.dobrushinCoeff`, the largest half total variation
distance `tvDist (κ x) (κ y) / 2` between two rows of a kernel, and for the two inequalities it
enters: the contraction `Kernel.tvDist_pow_comp_le_mul_tvBetweenStarts` of the distance between two
probability measures, and the submultiplicativity `Kernel.dobrushinCoeff_comp_le` under
composition.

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
* *The lazy kernel.* On two states, the kernel whose row at `x` is `δ_x / 2 + ρ / 2` for the
  uniform law `ρ` has coefficient `1/2`, and its bound `1 - Σ_z min_x κ(x, {z})` by column minima,
  `Kernel.dobrushinCoeff_le_one_sub_sum_iInf`, is attained.
* *Contraction.* The contraction `tvDist (μ.bind κ) (ν.bind κ) / 2 ≤ δ(κ) * (tvDist μ ν / 2)`
  needs `μ` and `ν` of equal total mass: for a constant kernel, `μ = 2 ν` breaks it. For the
  identity on two states it is an equality, with `δ = 1`.
* *Submultiplicativity.* The lazy kernel above composed with itself has coefficient
  `1/4 = (1/2) * (1/2)`, so `Kernel.dobrushinCoeff_comp_le` is sharp. On three states, two
  deterministic kernels of coefficient `1` compose to a kernel of coefficient `0`.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Memorandum UCB/ERL M85/23, University of California, Berkeley, 1985,
  Definition 4.2, p. 17; Advances in Applied Probability 18 (1986), 747–771, Definition 4.2 and
  Theorem 6.1.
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

/-! ### The lazy kernel -/

/-- The uniform law on two states. -/
abbrev uniformBool : Measure Bool := uniformOn Set.univ

/-- The lazy kernel on two states: its row at `x` is `δ_x / 2 + ρ / 2` for the uniform law `ρ`. -/
abbrev lazyBool : Kernel Bool Bool := Kernel.lazyKernel (Kernel.const Bool uniformBool)

/-- The row of `lazyBool` at `x` is `δ_x / 2 + ρ / 2` for the uniform law `ρ`. -/
theorem lazyBool_apply (x : Bool) :
    lazyBool x = (2⁻¹ : ℝ≥0∞) • Measure.dirac x + (2⁻¹ : ℝ≥0∞) • uniformBool := by
  simp [smul_add]

/-- The lazy kernel on two states has Dobrushin coefficient `1/2`. -/
theorem dobrushinCoeff_lazyBool : lazyBool.dobrushinCoeff = 1 / 2 := by
  rw [Kernel.dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul (by simp) lazyBool_apply]
  simp

/-- The column-minimum bound `1 - 1/2` of the lazy kernel on two states is attained: each
column has least entry `1/4`. -/
theorem one_sub_sum_iInf_lazyBool_real_singleton :
    1 - ∑ z, ⨅ x, (lazyBool x).real {z} = lazyBool.dobrushinCoeff :=
  (Kernel.dobrushinCoeff_eq_one_sub_sum_iInf_of_apply_eq_smul_dirac_add_smul
    ENNReal.inv_two_add_inv_two lazyBool_apply).symm

/-! ### Contraction -/

/-- The contraction needs initial laws of equal total mass: for the constant kernel at the
uniform law on two states, `μ = ν + ν` and `ν` uniform, the distance after one step is `1/2` while
the bound `δ(κ) * (tvDist μ ν / 2)` is `0`. -/
theorem not_tvDist_bind_div_two_le_dobrushinCoeff_mul :
    ¬ tvDist ((uniformBool + uniformBool).bind (Kernel.const Bool uniformBool))
        (uniformBool.bind (Kernel.const Bool uniformBool)) / 2 ≤
      (Kernel.const Bool uniformBool).dobrushinCoeff *
        (tvDist (uniformBool + uniformBool) uniformBool / 2) := by
  have h₀ : (Kernel.const Bool uniformBool).dobrushinCoeff = 0 :=
    (Kernel.tvBetweenStarts_one_eq_zero_iff _).2 fun _ _ ↦ by
      rw [Kernel.const_apply, Kernel.const_apply]
  have h₁ : (uniformBool + uniformBool).bind (Kernel.const Bool uniformBool) =
      uniformBool + uniformBool := by
    rw [Measure.const_comp, add_apply, measure_univ, one_add_one_eq_two, two_smul]
  have h₂ : uniformBool.bind (Kernel.const Bool uniformBool) = uniformBool := by
    rw [Measure.const_comp, measure_univ, one_smul]
  rw [h₀, h₁, h₂, zero_mul, tvDist_of_ge (Measure.le_add_left le_rfl), measureReal_add_apply,
    probReal_univ]
  norm_num

/-- On two states the identity kernel has Dobrushin coefficient `1`. -/
theorem dobrushinCoeff_id_bool : (Kernel.id : Kernel Bool Bool).dobrushinCoeff = 1 := by
  -- `Kernel.id` is defined as the deterministic kernel of `id`.
  rw [Kernel.id]
  exact Kernel.dobrushinCoeff_deterministic_eq_one_of_ne _ (x := false) (y := true)
    Bool.false_ne_true

/-- For the identity kernel on two states the contraction is an equality, with coefficient `1`:
no factor below `1` bounds it. -/
theorem tvDist_bind_id_div_two_eq_dobrushinCoeff_mul (μ ν : Measure Bool) :
    tvDist (μ.bind (Kernel.id : Kernel Bool Bool)) (ν.bind Kernel.id) / 2 =
      (Kernel.id : Kernel Bool Bool).dobrushinCoeff * (tvDist μ ν / 2) := by
  rw [dobrushinCoeff_id_bool, one_mul, Measure.id_comp, Measure.id_comp]

/-! ### Submultiplicativity -/

/-- The lazy kernel on two states composed with itself has coefficient `1/4`, the product of the
coefficients: the bound `Kernel.dobrushinCoeff_comp_le` is attained. -/
theorem dobrushinCoeff_lazyBool_comp_lazyBool :
    (lazyBool ∘ₖ lazyBool).dobrushinCoeff = lazyBool.dobrushinCoeff * lazyBool.dobrushinCoeff := by
  have h := Kernel.comp_apply_eq_smul_dirac_add_smul lazyBool_apply lazyBool_apply
  rw [Kernel.dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul (by finiteness) h,
    dobrushinCoeff_lazyBool]
  simp

/-- The deterministic kernel on three states fixing `0` and `1` and sending `2` to `1`. -/
abbrev mergeTwo : Kernel (Fin 3) (Fin 3) := Kernel.deterministic ![0, 1, 1] (.of_discrete)

/-- The deterministic kernel on three states sending `0` and `1` to `2` and `2` to `0`. -/
abbrev sendToTwo : Kernel (Fin 3) (Fin 3) := Kernel.deterministic ![2, 2, 0] (.of_discrete)

/-- The deterministic kernel `mergeTwo` has Dobrushin coefficient `1`: it keeps `0` and `1`
apart. -/
theorem dobrushinCoeff_mergeTwo : mergeTwo.dobrushinCoeff = 1 :=
  Kernel.dobrushinCoeff_deterministic_eq_one_of_ne _ (x := 0) (y := 1) (by decide)

/-- The deterministic kernel `sendToTwo` has Dobrushin coefficient `1`: it keeps `0` and `2`
apart. -/
theorem dobrushinCoeff_sendToTwo : sendToTwo.dobrushinCoeff = 1 :=
  Kernel.dobrushinCoeff_deterministic_eq_one_of_ne _ (x := 0) (y := 2) (by decide)

/-- The kernel `sendToTwo ∘ₖ mergeTwo` sends every state to `2`, so it has Dobrushin
coefficient `0`. -/
theorem dobrushinCoeff_sendToTwo_comp_mergeTwo : (sendToTwo ∘ₖ mergeTwo).dobrushinCoeff = 0 := by
  rw [Kernel.deterministic_comp_deterministic, Kernel.tvBetweenStarts_one_eq_zero_iff]
  intro x y
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
  fin_cases x <;> fin_cases y <;> rfl

/-- Submultiplicativity can be strict: the coefficient `0` of `sendToTwo ∘ₖ mergeTwo` is below
the product `1 * 1` of the coefficients of `mergeTwo` and `sendToTwo`. -/
theorem dobrushinCoeff_sendToTwo_comp_mergeTwo_lt :
    (sendToTwo ∘ₖ mergeTwo).dobrushinCoeff <
      mergeTwo.dobrushinCoeff * sendToTwo.dobrushinCoeff := by
  rw [dobrushinCoeff_sendToTwo_comp_mergeTwo, dobrushinCoeff_mergeTwo, dobrushinCoeff_sendToTwo]
  norm_num

end TauCeti.Examples.Dobrushin
