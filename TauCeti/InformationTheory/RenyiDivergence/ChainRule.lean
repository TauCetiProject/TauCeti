/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.InformationTheory.RenyiDivergence.Conditional
public import TauCeti.InformationTheory.RenyiDivergence.RenyiMeasure
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The chain rule for the Rényi divergence

For σ-finite measures `P`, `Q` on `X`, Markov kernels `κ`, `η` from `X` to `Y` and an order `α ≠ 0`,
`D_α(P ⊗ₘ κ ‖ Q ⊗ₘ η) = D_α(P ‖ Q) + D_α(ρ ⊗ₘ κ ‖ ρ ⊗ₘ η)`,
where `ρ` is the Rényi measure `TauCeti.renyiMeasure α P Q`. For this identity `X` and `Y` are
arbitrary measurable spaces; the form with the posterior kernels, which disintegrates over `Y`,
needs `X` to be a nonempty standard Borel space.

The conditional term does not change when `ρ` is multiplied by a constant in `(0, ∞)`. At a simple
order, for probability measures with `D_α(P ‖ Q)` finite, `ρ` may therefore be replaced by the
normalized geometric mean `(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)`, with `H_α` the Hellinger
integral, which is then a probability measure
(`TauCeti.isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity`). At the order `1` one has
`ρ = P`, and the identity is the chain rule for the relative entropy. There, for probability
measures with `D_1(P ‖ Q)` finite, `P ≪ Q` and the geometric mean is `P`. The order `0` is
excluded: `ρ` is then proportional to `Q`, and not to its restriction to the set where `dP/dQ > 0`.

The second term is the divergence of two joint laws with the common input `ρ`, which depends on the
order. Away from order `1` it generally differs from the average under `ρ` of the divergences
`D_α(κ x ‖ η x)`. Suppose that `X` is countable or `Y` is countably generated. For probability
measures with `D_α(P ‖ Q)` finite and `α > 0`, `α ≠ 1`, the Hellinger integrals `H_α(κ x, η x)` are
averaged under `ρ` inside the logarithm (`TauCeti.toReal_condRenyiDiv`). At the order `1` the second
term is the average of the relative entropies of the kernels under the normalization of `P`
(`TauCeti.condRenyiDiv_one`).

## Main statements

* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv`: the chain rule, on arbitrary measurable spaces.
* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv_posterior`: the chain rule with the second variable
  first, in terms of the posterior kernels, for `X` a nonempty standard Borel space and `Y`
  arbitrary. The measures and the kernels are finite.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/Renyi/ChainRule.lean` by Rémy Degenne, declarations
`renyiDiv_compProd_eq_add_condRenyiDiv`, `renyiDiv_compProd_eq_add_condRenyiDiv_posterior`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, Cambridge
  University Press (2025), Section 7.12, (7.77) and (7.78).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {α : ℝ}

/-- The chain rule for probability measures at an order `α ≠ 0, 1`, when the divergence of the first
marginals is finite. -/
private theorem renyiDiv_compProd_eq_add_condRenyiDiv_of_ne_top (hα₀ : α ≠ 0) (hα : α ≠ 1)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ η : Kernel X Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hD : renyiDiv α P Q ≠ ∞) :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      renyiDiv α P Q + condRenyiDiv α κ η (renyiMeasure α P Q) := by
  have := isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity hα hD
  obtain ⟨h0, htop⟩ := (renyiDiv_ne_top_iff hα₀ hα).mp hD
  have h := lt_one_or_absolutelyContinuous_of_hellingerIntegral_ne_top hα htop
  have hne : ∀ᵐ x ∂Q, P.rnDeriv Q x ^ α ≠ ∞ :=
    (ae_lt_top (by fun_prop) (hellingerIntegral_eq_lintegral_rnDeriv_rpow h ▸ htop)).mono
      fun _ hx ↦ hx.ne
  -- The Rényi measure and the normalized geometric mean are proportional.
  have hρ : condRenyiDiv α κ η (renyiMeasure α P Q) = condRenyiDiv α κ η
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
    set e := ENNReal.ofReal (Real.exp (renyiMeasureExponent α P Q))
    have he : renyiMeasure α P Q = e • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α := by
      rw [renyiMeasure_eq_withDensity_right h, ← withDensity_smul _ (by fun_prop)]
      congr 1 with x
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he, condRenyiDiv_smul α κ η _ (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _))
        ENNReal.ofReal_ne_top,
      condRenyiDiv_smul α κ η _ (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr h0)]
  rw [hρ, condRenyiDiv_def]
  refine renyiDiv_eq_add_of_hellingerIntegral_eq_mul hα₀ hα ?_
  rw [hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd h hne
    (ENNReal.inv_ne_top.mpr h0), ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- **Chain rule** for the Rényi divergence of order `α ≠ 0`: for σ-finite measures `P`, `Q` and
Markov kernels `κ`, `η`, on arbitrary measurable spaces, the divergence of the joint laws is the
divergence of the first marginals plus the conditional divergence of the kernels given the Rényi
measure of `P` and `Q`. If `D_α(P ‖ Q) = ∞` both sides are `∞`. For `α < 0` the statement concerns
the conventional values of `renyiDiv`. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv (hα₀ : α ≠ 0) (P Q : Measure X) [SigmaFinite P]
    [SigmaFinite Q] (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      renyiDiv α P Q + condRenyiDiv α κ η (renyiMeasure α P Q) := by
  rcases eq_or_ne α 1 with rfl | hα
  · rw [renyiMeasure_one, condRenyiDiv_def]
    simp only [Measure.renyiDiv_one_def, Measure.inv_measure_univ_smul_compProd]
    exact klDiv_compProd_eq_add _ _ _ _
  by_cases hD : renyiDiv α P Q = ∞
  · -- The first marginals already have infinite divergence.
    rw [hD, top_add, eq_top_iff, ← hD]
    conv_lhs => rw [← Measure.fst_compProd P κ, ← Measure.fst_compProd Q η]
    exact renyiDiv_map_le α _ _ measurable_fst.aemeasurable measurable_fst.aemeasurable
  -- A finite divergence forces both measures to be finite and nonzero. Normalize them.
  have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.mpr fun htop ↦ hD <| by
    rw [← renyiDiv_inv_measure_univ_smul_of_ne_zero hα₀, htop, ENNReal.inv_top, zero_smul,
      renyiDiv_zero_measure_left hα]⟩
  have : NeZero P := ⟨fun h ↦ hD (h ▸ renyiDiv_zero_measure_left hα Q)⟩
  have : IsFiniteMeasure Q := ⟨lt_top_iff_ne_top.mpr fun htop ↦
    hD (renyiDiv_eq_top_of_measure_univ_eq_top α P htop)⟩
  have : NeZero Q := ⟨fun h ↦ hD (h ▸ renyiDiv_zero_measure_right α P)⟩
  obtain ⟨a, ha₀, ha, hP⟩ := P.exists_inv_measure_univ_smul_eq_smul
  obtain ⟨b, hb₀, hb, hQ⟩ := Q.exists_inv_measure_univ_smul_eq_smul
  have : IsProbabilityMeasure (a • P) := hP ▸ inferInstance
  have : IsProbabilityMeasure (b • Q) := hQ ▸ inferInstance
  have key := renyiDiv_compProd_eq_add_condRenyiDiv_of_ne_top hα₀ hα (a • P) (b • Q) κ η
    (by rwa [renyiDiv_smul_smul α P Q ha₀ ha hb₀ hb])
  obtain ⟨hc₀, hc⟩ := ENNReal.rpow_mul_rpow_ne_zero_ne_top ha₀ ha hb₀ hb α (1 - α)
  rwa [Measure.compProd_smul_left, Measure.compProd_smul_left,
    renyiDiv_smul_smul α (P ⊗ₘ κ) (Q ⊗ₘ η) ha₀ ha hb₀ hb, renyiDiv_smul_smul α P Q ha₀ ha hb₀ hb,
    renyiMeasure_smul_smul α P Q ha₀ ha hb₀ hb, condRenyiDiv_smul α κ η _ hc₀ hc] at key

/-- **Chain rule** for the Rényi divergence of order `α ≠ 0`, with the second variable first: for
`X` a nonempty standard Borel space (needed for the posterior kernels), `Y` arbitrary, finite
measures `P`, `Q` and finite kernels `κ`, `η`, the divergence of the joint laws is the divergence of
the output laws `κ ∘ₘ P` and `η ∘ₘ Q` plus the conditional divergence of the posterior kernels,
given the Rényi measure of the output laws. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv_posterior [StandardBorelSpace X] [Nonempty X]
    (hα₀ : α ≠ 0) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) = renyiDiv α (κ ∘ₘ P) (η ∘ₘ Q) +
      condRenyiDiv α (κ†P) (η†Q) (renyiMeasure α (κ ∘ₘ P) (η ∘ₘ Q)) := by
  rw [← renyiDiv_compProd_eq_add_condRenyiDiv hα₀, compProd_posterior_eq_map_swap,
    compProd_posterior_eq_map_swap]
  exact (MeasurableEquiv.prodComm.measurableEmbedding.renyiDiv_map α _ _).symm

end TauCeti
