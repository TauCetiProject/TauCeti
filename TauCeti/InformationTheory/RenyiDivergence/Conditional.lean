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
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Kernel.Composition.LebesgueDecomposition
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional Rényi divergence

The conditional Rényi divergence of two kernels `κ`, `η` from `X` to `Y` given a measure `μ` on `X`
is the divergence of the joint laws, `condRenyiDiv α κ η μ = renyiDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η)`. This
definition makes sense on arbitrary measurable spaces.

Away from order `1` it generally differs from the average of the divergences
`renyiDiv α (κ x) (η x)`. If `X` is countable or `Y` is countably generated, the average is taken
inside the logarithm: for a probability measure `μ`, Markov kernels and `α > 0`, `α ≠ 1`,
`(condRenyiDiv α κ η μ).toReal = log (∫⁻ H_α(κ x, η x) dμ(x)) / (α - 1)`,
where `H_α` is the Hellinger integral and the integral is read as a real number. Both sides are `0`
when the divergence is `∞`. At the order `1`, and under the same hypothesis on `X` and `Y`, the
conditional divergence is the average of the relative entropies of the kernels.

## Main definitions

* `TauCeti.condRenyiDiv α κ η μ`: the conditional Rényi divergence.

## Main statements

* `TauCeti.condRenyiDiv_smul`: multiplying the input measure by a constant in `(0, ∞)` does not
  change the conditional divergence.
* `TauCeti.condRenyiDiv_const`: for a nonzero finite input measure and constant kernels with an
  s-finite first value, it is the Rényi divergence of these values.
* `TauCeti.renyiDiv_comp_le_condRenyiDiv`: `D_α(κ ∘ₘ μ ‖ η ∘ₘ μ) ≤ condRenyiDiv α κ η μ` for an
  s-finite measure and s-finite kernels.

The remaining statements assume that `X` is countable or `Y` is countably generated.

* `TauCeti.condRenyiDiv_eq_zero_iff`: for a nonzero finite measure, Markov kernels and `0 < α`, it
  vanishes exactly when `κ = η` almost everywhere.
* `TauCeti.condRenyiDiv_zero`, `TauCeti.condRenyiDiv_one`: the formulas at the orders `0` and `1`,
  with averages over the normalized input measure, for a finite `κ` and a Markov `η` at the order
  `0` and for Markov kernels at the order `1`.
* `TauCeti.condRenyiDiv_eq_top_iff_ae_mutuallySingular`: for a finite measure, finite kernels and
  `0 ≤ α < 1`, it is infinite exactly when `κ x` and `η x` are mutually singular for almost
  every `x`.
* `TauCeti.condRenyiDiv_eq_top_iff`: for a finite measure, finite kernels and `α ≠ 0, 1`, it is
  infinite exactly when `∫⁻ H_α(κ x, η x) dμ` is `0` or `∞`.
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

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {κ κ' η η' : Kernel X Y} {α : ℝ}

/-- The conditional Rényi divergence of order `α` of the kernels `κ` and `η` given `μ`: the Rényi
divergence `D_α(μ ⊗ₘ κ ‖ μ ⊗ₘ η)` of the joint laws. It is meant for a probability measure `μ` and
Markov kernels. Away from order `1` it generally differs from the average over `μ` of
`D_α(κ x ‖ η x)`; see `toReal_condRenyiDiv`. At the order `1` it is that average, if `X` is
countable or `Y` is countably generated; see `condRenyiDiv_one`. -/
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

/-- The conditional Rényi divergence does not change when the input measure is multiplied by a
constant in `(0, ∞)`. -/
@[simp]
theorem condRenyiDiv_smul (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) {c : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc : c ≠ ∞) : condRenyiDiv α κ η (c • μ) = condRenyiDiv α κ η μ := by
  rw [condRenyiDiv_def, condRenyiDiv_def, Measure.compProd_smul_left', Measure.compProd_smul_left',
    renyiDiv_smul_smul α _ _ hc₀ hc hc₀ hc]

/-- The conditional Rényi divergence of a Markov kernel from itself given a nonzero finite measure
is `0`, for every order. -/
@[simp]
theorem condRenyiDiv_self (α : ℝ) (κ : Kernel X Y) [IsMarkovKernel κ] (μ : Measure X)
    [IsFiniteMeasure μ] [NeZero μ] : condRenyiDiv α κ κ μ = 0 := by
  have : NeZero (μ ⊗ₘ κ) := ⟨by
    rw [← Measure.measure_univ_ne_zero, Measure.compProd_apply_univ]
    exact NeZero.ne _⟩
  rw [condRenyiDiv_def, renyiDiv_self]

/-- The conditional Rényi divergence of constant kernels given a nonzero finite measure is the Rényi
divergence of their values, for an s-finite first value and every order. -/
@[simp]
theorem condRenyiDiv_const (α : ℝ) (P Q : Measure Y) [SFinite P] (μ : Measure X)
    [IsFiniteMeasure μ] [NeZero μ] :
    condRenyiDiv α (Kernel.const X P) (Kernel.const X Q) μ = renyiDiv α P Q := by
  -- For a measure `Q` that is not s-finite, the constant kernel is not s-finite either.
  wlog hQ : SFinite Q generalizing Q with H
  · have : Nonempty X := μ.nonempty_of_neZero
    have hκ : ¬IsSFiniteKernel (Kernel.const X Q) := fun _ ↦ hQ <| by
      simpa using inferInstanceAs (SFinite (Kernel.const X Q (Classical.arbitrary X)))
    have hQtop : Q univ = ∞ := not_isFiniteMeasure_iff.mp fun _ ↦ hQ inferInstance
    rw [renyiDiv_eq_renyiDiv_zero_right_of_measure_univ_eq_top α P hQtop, ← H 0 inferInstance,
      condRenyiDiv_def, condRenyiDiv_def, Measure.compProd_of_not_isSFiniteKernel _ _ hκ,
      Kernel.const_zero, Measure.compProd_zero_right]
  -- Reduce to a probability measure `ν`.
  obtain ⟨c, hc₀, hc, h⟩ := μ.exists_inv_measure_univ_smul_eq_smul
  have : IsProbabilityMeasure (c • μ) := h ▸ inferInstance
  rw [← condRenyiDiv_smul α _ _ μ hc₀ hc]
  generalize c • μ = ν at this ⊢
  have hswap (R : Measure Y) [SFinite R] :
      ν ⊗ₘ Kernel.const X R = (R.prod ν).map MeasurableEquiv.prodComm := by
    rw [Measure.compProd_const, MeasurableEquiv.coe_prodComm]
    exact Measure.prod_swap.symm
  rw [condRenyiDiv_def, hswap P, hswap Q,
    MeasurableEquiv.prodComm.measurableEmbedding.renyiDiv_map, ← Measure.compProd_const,
    ← Measure.compProd_const, renyiDiv_compProd_left]

/-- The Rényi divergence of the output measures of two s-finite kernels with the same s-finite input
measure is at most their conditional Rényi divergence, for every order. -/
theorem renyiDiv_comp_le_condRenyiDiv (α : ℝ) (κ η : Kernel X Y) [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (μ : Measure X) [SFinite μ] :
    renyiDiv α (κ ∘ₘ μ) (η ∘ₘ μ) ≤ condRenyiDiv α κ η μ := by
  rw [condRenyiDiv_def, ← Measure.snd_compProd, ← Measure.snd_compProd]
  exact renyiDiv_map_le α _ _ measurable_snd.aemeasurable measurable_snd.aemeasurable

section CountableOrCountablyGenerated

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- Positivity of the conditional Rényi divergence: if `X` is countable or `Y` is countably
generated, then for a nonzero finite measure `μ`, Markov kernels and an order `α > 0`, it is `0`
exactly when `κ x = η x` for `μ`-almost every `x`. -/
theorem condRenyiDiv_eq_zero_iff [IsFiniteMeasure μ] [NeZero μ] [IsMarkovKernel κ]
    [IsMarkovKernel η] (hα : 0 < α) : condRenyiDiv α κ η μ = 0 ↔ κ =ᵐ[μ] η := by
  rw [condRenyiDiv_def, ← renyiDiv_inv_measure_univ_smul, Measure.inv_measure_univ_smul_compProd,
    Measure.inv_measure_univ_smul_compProd, renyiDiv_eq_zero_iff hα, Kernel.compProd_eq_iff,
    Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ))]

/-- The conditional Rényi divergence of order `0`: if `X` is countable or `Y` is countably
generated, then for a finite kernel `κ` and a Markov kernel `η` it is minus the logarithm of the
average, over the normalization of `μ`, of the mass that `η x` gives to the set where
`d(κ x)/d(η x)` is positive. -/
theorem condRenyiDiv_zero [IsFiniteKernel κ] [IsMarkovKernel η] :
    condRenyiDiv 0 κ η μ =
      (-ENNReal.log (∫⁻ x, η x {y | 0 < (κ x).rnDeriv (η x) y} ∂((μ univ)⁻¹ • μ))).toENNReal := by
  rw [condRenyiDiv_def, Measure.renyiDiv_zero_def, Measure.inv_measure_univ_smul_compProd]
  by_cases hμ : IsFiniteMeasure μ
  swap
  · -- The normalization of an infinite measure is `0`.
    have htop : μ univ = ∞ := by_contra fun h ↦ hμ ⟨Ne.lt_top h⟩
    simp [htop]
  -- The set where `dμ/dμ` is positive carries all the mass of `μ`.
  have hfull : μ.restrict {x | 0 < μ.rnDeriv μ x} = μ :=
    Measure.restrict_eq_self_of_ae_mem (μ.rnDeriv_self.mono fun x hx ↦ by simp [hx])
  rw [Measure.compProd_smul_left, smul_apply, lintegral_smul_measure,
    Measure.compProd_setOf_rnDeriv_pos, hfull]

/-- The conditional Rényi divergence of order `1`: if `X` is countable or `Y` is countably
generated, then for Markov kernels it is the average, over the normalization of `μ`, of the relative
entropies of the kernels. -/
theorem condRenyiDiv_one [IsMarkovKernel κ] [IsMarkovKernel η] :
    condRenyiDiv 1 κ η μ = ∫⁻ x, klDiv (κ x) (η x) ∂((μ univ)⁻¹ • μ) := by
  rw [condRenyiDiv_def, Measure.renyiDiv_one_def, Measure.inv_measure_univ_smul_compProd,
    Measure.inv_measure_univ_smul_compProd, klDiv_compProd_eq_add_lintegral, klDiv_self, zero_add]

/-- If `X` is countable or `Y` is countably generated, then for a finite measure `μ`, finite kernels
and `0 ≤ α < 1`, the conditional Rényi divergence is infinite exactly when `κ x` and `η x` are
mutually singular for `μ`-almost every `x`. -/
theorem condRenyiDiv_eq_top_iff_ae_mutuallySingular [IsFiniteMeasure μ] [IsFiniteKernel κ]
    [IsFiniteKernel η] (hα0 : 0 ≤ α) (hα1 : α < 1) :
    condRenyiDiv α κ η μ = ∞ ↔ ∀ᵐ x ∂μ, κ x ⟂ₘ η x := by
  rw [condRenyiDiv_def, renyiDiv_eq_top_iff_mutuallySingular hα0 hα1,
    Measure.mutuallySingular_compProd_right_iff]

/-- If `X` is countable or `Y` is countably generated, then for a finite measure `μ`, finite kernels
and an order `α ≠ 0, 1`, the conditional Rényi divergence is infinite exactly when the integral
over `μ` of the Hellinger integrals of `κ x` and `η x` is `0` or `∞`. -/
theorem condRenyiDiv_eq_top_iff [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel η]
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    condRenyiDiv α κ η μ = ∞ ↔
      ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ = 0 ∨
        ∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ = ∞ := by
  rw [condRenyiDiv_def, renyiDiv_eq_top_iff hα₀ hα₁, hellingerIntegral_compProd_right]

/-- If `X` is countable or `Y` is countably generated, then for a probability measure `μ`, Markov
kernels and `α > 0`, `α ≠ 1`, the conditional Rényi divergence, read as a real number, is
`log (∫⁻ H_α(κ x, η x) dμ(x)) / (α - 1)`: the Hellinger integrals are averaged inside the logarithm.
When the divergence is `∞` both sides are `0`. -/
theorem toReal_condRenyiDiv [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsMarkovKernel η]
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    (condRenyiDiv α κ η μ).toReal =
      Real.log (∫⁻ x, hellingerIntegral α (κ x) (η x) ∂μ).toReal / (α - 1) := by
  rw [condRenyiDiv_def, toReal_renyiDiv hα₀ hα₁, hellingerIntegral_compProd_right]

end CountableOrCountablyGenerated

end TauCeti
