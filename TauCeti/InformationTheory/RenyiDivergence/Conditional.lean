/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing

/-!
# Conditional Rényi divergence

The conditional Rényi divergence of two kernels `κ`, `η` from `X` to `Y` given a measure `μ` on `X`
is the divergence of the joint laws, `condRenyiDiv α κ η μ = renyiDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η)`. This
definition makes sense on arbitrary measurable spaces.

It is not the average of the divergences `renyiDiv α (κ x) (η x)`. If `X` is countable or `Y` is
countably generated, the average is taken inside the logarithm: for a probability measure `μ`,
Markov kernels and `α ≥ 0`,
`(condRenyiDiv α κ η μ).toReal = log (∫⁻ H_α(κ x, η x) dμ(x)) / (α - 1)`,
where `H_α` is the Hellinger integral and the integral is read as a real number. Both sides are `0`
when the divergence is `∞`.

## Main definitions

* `TauCeti.condRenyiDiv α κ η μ`: the conditional Rényi divergence.

## Main statements

* `TauCeti.condRenyiDiv_const`: for a probability measure and constant kernels with σ-finite
  values, it is the Rényi divergence of these values.
* `TauCeti.renyiDiv_comp_le_condRenyiDiv`: `D_α(κ ∘ₘ μ ‖ η ∘ₘ μ) ≤ condRenyiDiv α κ η μ` for a
  probability measure and Markov kernels. `TauCeti.renyiDiv_comp_le_condRenyiDiv_of_nonneg` is the
  same bound for a finite measure, finite kernels and `α ≥ 0`.

The remaining statements assume that `X` is countable or `Y` is countably generated.

* `TauCeti.condRenyiDiv_eq_zero_iff`: for a probability measure, Markov kernels and `0 < α`,
  `α ≠ 1`, it vanishes exactly when `κ = η` almost everywhere.
* `TauCeti.condRenyiDiv_eq_top_iff_ae_mutuallySingular`: for a finite measure, finite kernels and
  `0 < α < 1`, it is infinite exactly when `κ x` and `η x` are mutually singular for almost
  every `x`.
* `TauCeti.condRenyiDiv_eq_top_iff`: for a σ-finite measure and finite kernels, it is infinite
  exactly when `∫⁻ H_α(κ x, η x) dμ` is `0` or `∞`.
* `TauCeti.toReal_condRenyiDiv`: the logarithmic formula above.

## Provenance

The definition and `renyiDiv_comp_le_condRenyiDiv` follow Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2024 Rémy Degenne: file `Statlib/Divergence/Renyi/CondRenyi.lean` by Rémy
Degenne and Lorenzo Luccioli, declarations `condRenyiDiv`, `renyiDiv_comp_left_le`,
`condRenyiDiv_eq_top_iff_of_lt_one`; that file is adapted from testing-lower-bounds
(https://github.com/RemyDegenne/testing-lower-bounds).

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, Cambridge
  University Press (2025), Definition 7.24.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {κ κ' η η' : Kernel X Y} {α : ℝ}

/-- The conditional Rényi divergence of order `α` of the kernels `κ` and `η` given `μ`: the Rényi
divergence `D_α(μ ⊗ₘ κ ‖ μ ⊗ₘ η)` of the joint laws. It is meant for a probability measure `μ` and
Markov kernels. It is not the average over `μ` of `D_α(κ x ‖ η x)`; see `toReal_condRenyiDiv`. -/
noncomputable def condRenyiDiv (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) : ℝ≥0∞ :=
  renyiDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η)

/-- The defining formula of the conditional Rényi divergence. -/
theorem condRenyiDiv_def (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) :
    condRenyiDiv α κ η μ = renyiDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
  (rfl)

/-- The conditional Rényi divergence of s-finite kernels depends on the kernels only up to almost
everywhere equality. -/
theorem condRenyiDiv_congr [IsSFiniteKernel κ] [IsSFiniteKernel κ'] [IsSFiniteKernel η]
    [IsSFiniteKernel η'] (α : ℝ) (hκ : κ =ᵐ[μ] κ') (hη : η =ᵐ[μ] η') :
    condRenyiDiv α κ η μ = condRenyiDiv α κ' η' μ := by
  rw [condRenyiDiv_def, condRenyiDiv_def, Measure.compProd_congr hκ, Measure.compProd_congr hη]

/-- The conditional Rényi divergence of a Markov kernel from itself given a probability measure is
`0`, for every order. -/
@[simp]
theorem condRenyiDiv_self (α : ℝ) (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsProbabilityMeasure μ] : condRenyiDiv α κ κ μ = 0 := by
  rw [condRenyiDiv_def, renyiDiv_self]

/-- The conditional Rényi divergence of constant kernels given a probability measure is the Rényi
divergence of their values, for σ-finite values and every order. -/
@[simp]
theorem condRenyiDiv_const (α : ℝ) (P Q : Measure Y) [SigmaFinite P] [SigmaFinite Q]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    condRenyiDiv α (Kernel.const X P) (Kernel.const X Q) μ = renyiDiv α P Q := by
  rw [condRenyiDiv_def, Measure.compProd_const, Measure.compProd_const]
  refine renyiDiv_eq_of_hellingerIntegral_eq ?_
  rw [hellingerIntegral_prod, hellingerIntegral_self, measure_univ, one_mul]

/-- For `α ≥ 0`, the Rényi divergence of the output measures of two finite kernels with the same
finite input measure is at most their conditional Rényi divergence. -/
theorem renyiDiv_comp_le_condRenyiDiv_of_nonneg (hα : 0 ≤ α) (κ η : Kernel X Y) [IsFiniteKernel κ]
    [IsFiniteKernel η] (μ : Measure X) [IsFiniteMeasure μ] :
    renyiDiv α (κ ∘ₘ μ) (η ∘ₘ μ) ≤ condRenyiDiv α κ η μ := by
  rw [condRenyiDiv_def, ← Measure.snd_compProd, ← Measure.snd_compProd]
  exact renyiDiv_map_le_of_nonneg hα _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

/-- The Rényi divergence of the output laws of two Markov kernels with the same input law is at most
their conditional Rényi divergence, for every order. For finite kernels and `α ≥ 0`, see
`renyiDiv_comp_le_condRenyiDiv_of_nonneg`. -/
theorem renyiDiv_comp_le_condRenyiDiv (α : ℝ) (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] (μ : Measure X) [IsProbabilityMeasure μ] :
    renyiDiv α (κ ∘ₘ μ) (η ∘ₘ μ) ≤ condRenyiDiv α κ η μ := by
  rw [condRenyiDiv_def, ← Measure.snd_compProd, ← Measure.snd_compProd]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- Positivity of the conditional Rényi divergence: for a probability measure `μ`, Markov kernels
and an order `α` with `0 < α`, `α ≠ 1`, it is `0` exactly when `κ x = η x` for `μ`-almost
every `x`. -/
theorem condRenyiDiv_eq_zero_iff [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsMarkovKernel η]
    (hα0 : 0 < α) (hα1 : α ≠ 1) : condRenyiDiv α κ η μ = 0 ↔ κ =ᵐ[μ] η := by
  rw [condRenyiDiv_def, renyiDiv_eq_zero_iff hα0 hα1, Kernel.compProd_eq_iff]

/-- For a finite measure `μ`, finite kernels and `0 < α < 1`, the conditional Rényi divergence is
infinite exactly when `κ x` and `η x` are mutually singular for `μ`-almost every `x`. -/
theorem condRenyiDiv_eq_top_iff_ae_mutuallySingular [IsFiniteMeasure μ] [IsFiniteKernel κ]
    [IsFiniteKernel η] (hα0 : 0 < α) (hα1 : α < 1) :
    condRenyiDiv α κ η μ = ∞ ↔ ∀ᵐ x ∂μ, κ x ⟂ₘ η x := by
  rw [condRenyiDiv_def, renyiDiv_eq_top_iff_mutuallySingular hα0 hα1,
    Measure.mutuallySingular_compProd_right_iff]

/-- For a σ-finite measure `μ` and finite kernels, the conditional Rényi divergence is infinite
exactly when the integral over `μ` of the Hellinger integrals of `κ x` and `η x` is `0` or `∞`. -/
theorem condRenyiDiv_eq_top_iff [SigmaFinite μ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    condRenyiDiv α κ η μ = ∞ ↔
      ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ = 0 ∨
        ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ = ∞ := by
  rw [condRenyiDiv_def, renyiDiv_eq_top_iff, hellingerIntegral_compProd_right]

/-- For a probability measure `μ`, Markov kernels and `α ≥ 0`, the conditional Rényi divergence,
read as a real number, is `log (∫⁻ H_α(κ x, η x) dμ(x)) / (α - 1)`: the Hellinger integrals are
averaged inside the logarithm. When the divergence is `∞` both sides are `0`. -/
theorem toReal_condRenyiDiv [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsMarkovKernel η]
    (hα : 0 ≤ α) :
    (condRenyiDiv α κ η μ).toReal =
      Real.log (∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ).toReal / (α - 1) := by
  rw [condRenyiDiv_def, toReal_renyiDiv hα, hellingerIntegral_compProd_right]

end CountableOrCountablyGenerated

end TauCeti
