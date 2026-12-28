/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.InformationTheory.RenyiDivergence.Conditional
import TauCeti.InformationTheory.Hellinger.CompProd
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Prod

/-!
# The chain rule for the Rényi divergence

For probability measures `P`, `Q` on `X`, Markov kernels `κ`, `η` from `X` to `Y` and an order
`α ≠ 1`,
`D_α(P ⊗ₘ κ ‖ Q ⊗ₘ η) = D_α(P ‖ Q) + D_α(ρ ⊗ₘ κ ‖ ρ ⊗ₘ η)`,
where `ρ = (H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` is the normalized geometric mean of `P` and
`Q`, with `H_α` the Hellinger integral. The spaces are arbitrary. In the chain rule for the
Kullback–Leibler divergence the second term is averaged under `P`; here it is averaged under `ρ`,
which depends on the order. At the order `1`, where `renyiDiv` takes a conventional value instead of
the Kullback–Leibler divergence, the identity is false for mutually singular measures.

## Main statements

* `TauCeti.isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity`: `ρ` is a probability
  measure if `D_α(P ‖ Q)` is finite.
* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv`: the chain rule.
* `TauCeti.renyiDiv_compProd_eq_add_condRenyiDiv_posterior`: the chain rule with the second variable
  first, in terms of the posterior kernels.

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

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P Q : Measure X} {α : ℝ}

/-- If the Hellinger integral of order `α ≠ 1` is finite, then `α < 1` or `P ≪ Q`. -/
private lemma lt_one_or_absolutelyContinuous [SigmaFinite P] [SigmaFinite Q] (hα : α ≠ 1)
    (hH : hellingerIntegral α P Q ≠ ∞) : α < 1 ∨ P ≪ Q :=
  hα.lt_or_gt.imp_right fun hα ↦ by
    by_contra hPQ
    exact hH (hellingerIntegral_eq_top_of_not_absolutelyContinuous hα hPQ)

/-- If the Rényi divergence of order `α ≠ 1` of `P` from `Q` is finite, the geometric mean
`Q.withDensity ((dP/dQ)^α)` has mass `H_α(P, Q)`, and dividing by it gives a probability measure. -/
theorem isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity [SigmaFinite P] [SigmaFinite Q]
    (hα : α ≠ 1) (hD : renyiDiv α P Q ≠ ∞) :
    IsProbabilityMeasure
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  constructor
  rw [smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
    ← hellingerIntegral_eq_lintegral_rnDeriv_rpow (lt_one_or_absolutelyContinuous hα htop),
    ENNReal.inv_mul_cancel h0 htop]

/-- **Chain rule** for the Rényi divergence of order `α ≠ 1`: for probability measures `P`, `Q` and
Markov kernels `κ`, `η`, on arbitrary measurable spaces, the divergence of the joint laws is the
divergence of the first marginals plus the conditional divergence of the kernels given the
normalized geometric mean `(H_α(P, Q))⁻¹ • Q.withDensity ((dP/dQ)^α)` of `P` and `Q`. If
`D_α(P ‖ Q) = ∞` both sides are `∞`. For `α ≤ 0` the statement concerns the conventional values of
`renyiDiv`. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv (hα : α ≠ 1) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (κ η : Kernel X Y) [IsMarkovKernel κ]
    [IsMarkovKernel η] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) = renyiDiv α P Q + condRenyiDiv α κ η
      ((hellingerIntegral α P Q)⁻¹ • Q.withDensity fun x ↦ P.rnDeriv Q x ^ α) := by
  by_cases hD : renyiDiv α P Q = ∞
  · -- The first marginals already have infinite divergence.
    rw [hD, top_add, eq_top_iff, ← hD]
    conv_lhs => rw [← Measure.fst_compProd P κ, ← Measure.fst_compProd Q η]
    exact renyiDiv_map_le α _ _ measurable_fst.aemeasurable measurable_fst.aemeasurable
  have := isProbabilityMeasure_inv_hellingerIntegral_smul_withDensity hα hD
  obtain ⟨h0, htop⟩ := renyiDiv_ne_top_iff.mp hD
  rw [condRenyiDiv_def]
  refine renyiDiv_eq_add_of_hellingerIntegral_eq_mul ?_
  rw [hellingerIntegral_smul_withDensity_rnDeriv_rpow_compProd
    (lt_one_or_absolutelyContinuous hα htop) htop (ENNReal.inv_ne_top.mpr h0), ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- **Chain rule** for the Rényi divergence of order `α ≠ 1`, with the second variable first: the
divergence of the joint laws is the divergence of the output laws `κ ∘ₘ P` and `η ∘ₘ Q` plus the
conditional divergence of the posterior kernels, given the normalized geometric mean of the output
laws. -/
theorem renyiDiv_compProd_eq_add_condRenyiDiv_posterior [StandardBorelSpace X] [Nonempty X]
    (hα : α ≠ 1) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    renyiDiv α (P ⊗ₘ κ) (Q ⊗ₘ η) = renyiDiv α (κ ∘ₘ P) (η ∘ₘ Q) + condRenyiDiv α (κ†P) (η†Q)
      ((hellingerIntegral α (κ ∘ₘ P) (η ∘ₘ Q))⁻¹ •
        (η ∘ₘ Q).withDensity fun y ↦ (κ ∘ₘ P).rnDeriv (η ∘ₘ Q) y ^ α) := by
  rw [← renyiDiv_compProd_eq_add_condRenyiDiv hα, compProd_posterior_eq_map_swap,
    compProd_posterior_eq_map_swap]
  exact (MeasurableEquiv.prodComm.measurableEmbedding.renyiDiv_map α _ _).symm

end TauCeti
