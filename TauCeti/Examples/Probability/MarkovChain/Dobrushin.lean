/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.Dobrushin

/-!
# Dobrushin's contraction and submultiplicativity on small state spaces

Worked examples for the Dobrushin coefficient `Kernel.dobrushinCoeff`, the largest normalized total
variation distance `tvDist (κ x) (κ y) / 2` between two rows of a Markov kernel, and for the two
inequalities it enters: the contraction `Kernel.tvDist_pow_comp_le_mul_tvBetweenStarts` of the
distance between two probability measures, and the submultiplicativity
`Kernel.dobrushinCoeff_comp_le` under composition.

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
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Definition 4.2 and
  Theorem 6.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples.Dobrushin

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
  rw [Kernel.dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul (by simp) (by simp)
    lazyBool_apply]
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
  rw [Kernel.dobrushinCoeff_eq_of_apply_eq_smul_dirac_add_smul (by finiteness) (by finiteness) h,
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
