/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Partition
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Algebra

/-!
# The conditional expectation on `L∞` for partitions of four points

On `{0, 1, 2, 3}` with counting measure, the indicator `φ` of `{0}` has conditional expectation
`(1/2, 1/2, 0, 0)` for the σ-algebra `𝒜` of the partition `{0, 1}, {2, 3}`, whose mean `1/4` is
the mean of `φ`, as the tower law for the trivial σ-algebra requires. The inclusion of
σ-algebras in the tower law is needed: for the σ-algebra `𝒜'` of the partition `{0, 2}, {1, 3}`,
the expectation of `(1/2, 1/2, 0, 0)` is the constant `1/4`, while that of `φ` is
`(1/2, 0, 1/2, 0)`. All values come from the fibre-average formula
`TauCeti.condExpLinftyCLM_comap_count_toLp`, applied to the classes
`MeasureTheory.Lp.countStarAlgEquiv (Fin 4) ℝ ℝ f` of functions `f` on `Fin 4`.

## Main declarations

* `TauCeti.Examples.LinftyPartition.condExpLinftyCLM_halves`: `E[φ | 𝒜] = (1/2, 1/2, 0, 0)`.
* `TauCeti.Examples.LinftyPartition.condExpLinftyCLM_toUnit`: both have mean `1/4`.
* `TauCeti.Examples.LinftyPartition.condExpLinftyCLM_parity`: the conditional expectations
  for `𝒜'`.
* `TauCeti.Examples.LinftyPartition.condExpLinftyCLM_parity_halves_ne`:
  `E[E[φ | 𝒜] | 𝒜'] ≠ E[φ | 𝒜']`.
-/

public section

noncomputable section

open MeasureTheory Lp Function
open scoped ENNReal

namespace TauCeti.Examples.LinftyPartition

/-- The partition `{0, 1}, {2, 3}` of `Fin 4`. -/
def halves (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

/-- The partition `{0, 2}, {1, 3}` of `Fin 4`. -/
def parity (i : Fin 4) : Fin 2 := if i.val % 2 = 0 then 0 else 1

/-- The constant map, whose fibre σ-algebra is trivial. -/
def toUnit (_ : Fin 4) : Unit := ()

/-- The fibre average on `Fin 4`, written out as an explicit quotient. -/
theorem fiberAverage_fin_four {β : Type*} [DecidableEq β] (q : Fin 4 → β) (g : Fin 4 → ℝ)
    (x : Fin 4) :
    fiberAverage q g x =
      ((if q 0 = q x then g 0 else 0) + (if q 1 = q x then g 1 else 0) +
          (if q 2 = q x then g 2 else 0) + (if q 3 = q x then g 3 else 0)) /
        ((if q 0 = q x then 1 else 0) + (if q 1 = q x then 1 else 0) +
          (if q 2 = q x then 1 else 0) + (if q 3 = q x then 1 else 0)) := by
  simp only [fiberAverage_def, Finset.sum_filter, Finset.card_filter, Fin.sum_univ_four,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, smul_eq_mul, inv_mul_eq_div]

/-- **Check.** For the partition `{0, 1}, {2, 3}`, the indicator of `{0}` has conditional
expectation `(1/2, 1/2, 0, 0)`. -/
theorem condExpLinftyCLM_halves :
    condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap halves ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1, 0, 0, 0]) =
      countStarAlgEquiv (Fin 4) ℝ ℝ ![1 / 2, 1 / 2, 0, 0] := by
  simp only [countStarAlgEquiv_apply, condExpLinftyCLM_comap_count_toLp]
  congr 1
  funext x
  fin_cases x <;> simp [fiberAverage_fin_four, halves] <;> norm_num

/-- **Check.** For the trivial σ-algebra, both `(1/2, 1/2, 0, 0)` and the indicator of `{0}`
have conditional expectation the constant `1/4`, their common mean: the tower law. -/
theorem condExpLinftyCLM_toUnit :
    condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap toUnit ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1 / 2, 1 / 2, 0, 0]) =
        countStarAlgEquiv (Fin 4) ℝ ℝ (fun _ ↦ 1 / 4) ∧
      condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap toUnit ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1, 0, 0, 0]) =
        countStarAlgEquiv (Fin 4) ℝ ℝ (fun _ ↦ 1 / 4) := by
  simp only [countStarAlgEquiv_apply, condExpLinftyCLM_comap_count_toLp]
  constructor <;> congr 1 <;> funext x <;> fin_cases x <;>
    simp [fiberAverage_fin_four, toUnit] <;> norm_num

/-- **Check.** For the partition `{0, 2}, {1, 3}`, the vector `(1/2, 1/2, 0, 0)` has conditional
expectation the constant `1/4`, while the indicator of `{0}` has `(1/2, 0, 1/2, 0)`. -/
theorem condExpLinftyCLM_parity :
    condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap parity ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1 / 2, 1 / 2, 0, 0]) =
        countStarAlgEquiv (Fin 4) ℝ ℝ (fun _ ↦ 1 / 4) ∧
      condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap parity ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1, 0, 0, 0]) =
        countStarAlgEquiv (Fin 4) ℝ ℝ ![1 / 2, 0, 1 / 2, 0] := by
  simp only [countStarAlgEquiv_apply, condExpLinftyCLM_comap_count_toLp]
  constructor <;> congr 1 <;> funext x <;> fin_cases x <;>
    simp [fiberAverage_fin_four, parity] <;> norm_num

/-- **Check: the tower law needs nested σ-algebras.** For the partitions `{0, 1}, {2, 3}` and
`{0, 2}, {1, 3}`, neither σ-algebra containing the other, conditioning the indicator of `{0}` on
the first and then on the second does not give its conditional expectation on the second. -/
theorem condExpLinftyCLM_parity_halves_ne :
    condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap parity ⊤))
        Measure.count
        (condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap halves ⊤))
          Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1, 0, 0, 0])) ≠
      condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap parity ⊤))
        Measure.count (countStarAlgEquiv (Fin 4) ℝ ℝ ![1, 0, 0, 0]) := by
  rw [condExpLinftyCLM_halves, condExpLinftyCLM_parity.1, condExpLinftyCLM_parity.2]
  intro h
  have := congrFun ((countStarAlgEquiv (Fin 4) ℝ ℝ).injective h) 1
  norm_num at this

end TauCeti.Examples.LinftyPartition
