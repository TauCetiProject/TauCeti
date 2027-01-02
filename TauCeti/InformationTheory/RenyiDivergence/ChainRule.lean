/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.InformationTheory.RenyiDivergence.Conditional
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing

/-!
# The chain rule for the Rényi divergence

For probability measures `P`, `Q` on `X`, Markov kernels `κ`, `η` from `X` to `Y` and an order
`α ≠ 0`,
`D_α(P ⊗ₘ κ ‖ Q ⊗ₘ η) = D_α(P ‖ Q) + D_α(ρ ⊗ₘ κ ‖ ρ ⊗ₘ η)`,
where `ρ = (H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` is the normalized geometric mean of `P` and
`Q`, with `H_α` the Hellinger integral; it is a probability measure if `D_α(P ‖ Q)` is finite
(`TauCeti.isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity`). For this identity `X` and
`Y` are arbitrary measurable spaces; the form with the posterior kernels, which disintegrates over
`Y`, needs `X` to be a nonempty standard Borel space.

The second term is the divergence of two joint laws with the common input `ρ`, which depends on the
order. It is not an average under `ρ` of the divergences `D_α(κ x ‖ η x)`. If `X` is countable or
`Y` is countably generated, `α > 0`, `α ≠ 1` and `D_α(P ‖ Q)` is finite, the Hellinger integrals
`H_α(κ x, η x)` are averaged under `ρ` inside the logarithm (`TauCeti.toReal_condRenyiDiv`).

At the order `1`, where `ρ = P` if `D_1(P ‖ Q)` is finite, this is the chain rule for the relative
entropy. The order `0` is excluded: the formula for `ρ` then gives `Q`, and not its restriction to
the set where `dP/dQ > 0`.

## Main statements

* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv`: the chain rule, on arbitrary measurable spaces.
* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv_posterior`: the chain rule with the second variable
  first, in terms of the posterior kernels, for `X` a nonempty standard Borel space and `Y`
  arbitrary. The measures and the kernels are finite, and only the output laws `κ ∘ₘ P` and
  `η ∘ₘ Q` need to be probability measures.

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

/-- **Chain rule** for the Rényi divergence of order `α ≠ 0`: for probability measures `P`, `Q`
and Markov kernels `κ`, `η`, on arbitrary measurable spaces, the divergence of the joint laws is the
divergence of the first marginals plus the conditional divergence of the kernels given the
normalized geometric mean `(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` of `P` and `Q`. If
`D_α(P ‖ Q) = ∞` both sides are `∞`. For `α < 0` the statement concerns the conventional values of
`renyiDiv`. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv (hα₀ : α ≠ 0) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) = renyiDiv α P Q + condRenyiDiv α κ η
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
  by_cases hD : renyiDiv α P Q = ∞
  · -- The first marginals already have infinite divergence.
    rw [hD, top_add, eq_top_iff, ← hD]
    conv_lhs => rw [← Measure.fst_compProd P κ, ← Measure.fst_compProd Q η]
    exact renyiDiv_map_le α _ _ measurable_fst.aemeasurable measurable_fst.aemeasurable
  rcases eq_or_ne α 1 with rfl | hα
  · -- The normalized geometric mean is `P`.
    have hPQ : P ≪ Q := (klDiv_ne_top_iff.mp (renyiDiv_one P Q ▸ hD)).1
    rw [condRenyiDiv_def, hellingerIntegral_one, measure_univ, inv_one, one_smul]
    simp only [ENNReal.rpow_one]
    rw [Measure.withDensity_rnDeriv_eq P Q hPQ, renyiDiv_one, renyiDiv_one, renyiDiv_one,
      klDiv_compProd_eq_add]
  have := isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity hα hD
  obtain ⟨h0, htop⟩ := (renyiDiv_ne_top_iff hα₀ hα).mp hD
  have h := lt_one_or_absolutelyContinuous_of_hellingerIntegral_ne_top hα htop
  have hne : ∀ᵐ x ∂Q, P.rnDeriv Q x ^ α ≠ ∞ :=
    (ae_lt_top (by fun_prop) (hellingerIntegral_eq_lintegral_rnDeriv_rpow h ▸ htop)).mono
      fun _ hx ↦ hx.ne
  rw [condRenyiDiv_def]
  refine renyiDiv_eq_add_of_hellingerIntegral_eq_mul hα₀ hα ?_
  rw [hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd h hne
    (ENNReal.inv_ne_top.mpr h0), ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- **Chain rule** for the Rényi divergence of order `α ≠ 0`, with the second variable first: for
`X` a nonempty standard Borel space (needed for the posterior kernels), `Y` arbitrary, finite
measures `P`, `Q` and finite kernels `κ`, `η` whose output laws `κ ∘ₘ P` and `η ∘ₘ Q` are
probability measures, the divergence of the joint laws is the divergence of the output laws plus the
conditional divergence of the posterior kernels, given the normalized geometric mean of the output
laws. The hypothesis on the output laws holds for probability measures and Markov kernels. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv_posterior [StandardBorelSpace X] [Nonempty X]
    (hα₀ : α ≠ 0) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] [IsProbabilityMeasure (κ ∘ₘ P)]
    [IsProbabilityMeasure (η ∘ₘ Q)] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) = renyiDiv α (κ ∘ₘ P) (η ∘ₘ Q) + condRenyiDiv α (κ†P) (η†Q)
      ((hellingerIntegral α (κ ∘ₘ P) (η ∘ₘ Q))⁻¹ •
        (η ∘ₘ Q).withDensity fun y ↦ (κ ∘ₘ P).rnDeriv (η ∘ₘ Q) y ^ α) := by
  rw [← renyiDiv_compProd_eq_add_condRenyiDiv hα₀, compProd_posterior_eq_map_swap,
    compProd_posterior_eq_map_swap]
  exact (MeasurableEquiv.prodComm.measurableEmbedding.renyiDiv_map α _ _).symm

end TauCeti
