/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The conditional expectation on `L∞` on a two-point space

On `{0, 1}` with masses `m₀`, `m₁` and the trivial σ-algebra, the conditional expectation
on `L∞` of `(a, b)` is the constant `(m₀ a + m₁ b)/(m₀ + m₁)`
(`TauCeti.Examples.condExpLinftyCLM_twoPoint_bot`).

These are the two-point Checks of SchattenClassesAndSchurMultipliers §2.5. With masses `1` and
`3` the expectation is `(a + 3b)/4` (`TauCeti.Examples.condExpLinftyCLM_one_three_bot`). The
density must be measurable for the σ-algebra: `ρ = (3, 1)` is not, and turns the masses into `3`
and `3` (`TauCeti.Examples.withDensity_twoPointMeasure_one_three`), for which the expectation of
`(1, 0)` is `1/2` (`TauCeti.Examples.condExpLinftyCLM_three_three_bot`) instead of `1/4`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- The measure on `Fin 2` with masses `m₀` at `0` and `m₁` at `1`. -/
def twoPointMeasure (m₀ m₁ : ℝ≥0) : Measure (Fin 2) :=
  m₀ • Measure.dirac 0 + m₁ • Measure.dirac 1

instance instIsFiniteMeasureTwoPointMeasure (m₀ m₁ : ℝ≥0) :
    IsFiniteMeasure (twoPointMeasure m₀ m₁) := by
  unfold twoPointMeasure
  infer_instance

/-- The function `(a, b)` on `Fin 2` is bounded. -/
theorem memLp_top_twoPoint (μ : Measure (Fin 2)) (a b : ℝ) : MemLp ![a, b] ∞ μ :=
  memLp_top_of_bound (Measurable.of_discrete.aestronglyMeasurable) (max |a| |b|)
    (Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp)

/-- On `{0, 1}` with masses `m₀`, `m₁` and the trivial σ-algebra, the conditional
expectation on `L∞` of `(a, b)` is the constant `(m₀ a + m₁ b)/(m₀ + m₁)`. -/
theorem condExpLinftyCLM_twoPoint_bot (m₀ m₁ : ℝ≥0) (a b : ℝ) :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure m₀ m₁)
        ((memLp_top_twoPoint _ a b).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure m₀ m₁] fun _ ↦ (m₀ * a + m₁ * b) / (m₀ + m₁) := by
  set μ := twoPointMeasure m₀ m₁
  have hg := memLp_top_twoPoint μ a b
  refine (condExpLinftyCLM_ae_eq_condExp ℝ _ ((Lp.memLp _).integrable le_top)).trans ?_
  refine (condExp_congr_ae hg.coeFn_toLp).trans ((condExp_bot_ae_eq _).trans ?_)
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  have hint (ν : Measure (Fin 2)) [IsFiniteMeasure ν] : Integrable ![a, b] ν :=
    (memLp_top_twoPoint ν a b).integrable le_top
  have hμ : μ.real Set.univ = m₀ + m₁ := by
    simp [μ, twoPointMeasure, Measure.real, ENNReal.toReal_add]
  have hI : ∫ x, ![a, b] x ∂μ = m₀ * a + m₁ * b := by
    simp only [μ, twoPointMeasure]
    rw [integral_add_measure (hint _) (hint _)]
    simp [integral_smul_nnreal_measure, NNReal.smul_def]
  rw [hμ, hI, smul_eq_mul, div_eq_inv_mul]

/-- **Check.** With masses `1` and `3` and the trivial σ-algebra, the conditional expectation on
`L∞` of `(a, b)` is the constant `(a + 3b)/4`. -/
theorem condExpLinftyCLM_one_three_bot (a b : ℝ) :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure 1 3)
        ((memLp_top_twoPoint _ a b).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure 1 3] fun _ ↦ (a + 3 * b) / 4 := by
  refine (condExpLinftyCLM_twoPoint_bot 1 3 a b).mono fun _ h ↦ ?_
  rw [h]
  norm_num

/-- The density `ρ = (3, 1)`, which is not measurable for the trivial σ-algebra, turns the masses
`1`, `3` into `3`, `3`. -/
theorem withDensity_twoPointMeasure_one_three :
    (twoPointMeasure 1 3).withDensity (fun i ↦ (![3, 1] i : ℝ≥0∞)) = twoPointMeasure 3 3 := by
  refine Measure.ext_iff_singleton.2 fun i ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton]
  fin_cases i <;> simp [twoPointMeasure]

/-- **Check.** For the masses `3`, `3` given by the non-measurable density `(3, 1)`, the
expectation of `(1, 0)` is `1/2`, while for the masses `1`, `3` it is `1/4`. -/
theorem condExpLinftyCLM_three_three_bot :
    (condExpLinftyCLM ℝ ℝ bot_le (twoPointMeasure 3 3)
        ((memLp_top_twoPoint _ 1 0).toLp _) : Fin 2 → ℝ)
      =ᵐ[twoPointMeasure 3 3] fun _ ↦ 1 / 2 := by
  refine (condExpLinftyCLM_twoPoint_bot 3 3 1 0).mono fun _ h ↦ ?_
  rw [h]
  norm_num

end TauCeti.Examples
