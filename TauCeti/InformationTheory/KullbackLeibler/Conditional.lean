/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.CompProdEqIff
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The conditional Kullback–Leibler divergence

The conditional Kullback–Leibler divergence of two kernels `κ`, `η : Kernel α β` given a measure
`μ` on `α` is `condKL κ η μ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`: the divergence of the laws of a pair whose
first coordinate has law `μ` in both cases, and whose second coordinate is drawn from `κ` or from
`η`. This definition makes sense on arbitrary measurable spaces, and so do the chain rules. When
`α` is countable or `β` is countably generated, `a ↦ klDiv (κ a) (η a)` is measurable, and
`condKL κ η μ` is its integral.

The divergence of two joint laws can be split along either coordinate. Along the first one it is
the divergence of the first marginals plus the conditional divergence of the kernels. Along the
second one it is the divergence of the second marginals plus the conditional divergence of the
posteriors. When the first coordinate is a bit, the conditional divergence is a weighted sum of two
divergences.

## Main definitions

* `TauCeti.condKL κ η μ`: the conditional Kullback–Leibler divergence `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`.

## Main statements

* `TauCeti.condKL_eq_lintegral`: `condKL κ η μ = ∫⁻ a, klDiv (κ a) (η a) ∂μ`, if `α` is countable or
  `β` is countably generated, and `TauCeti.condKL_eq_tsum`, its form as a sum on a countable space.
* `TauCeti.condKL_ne_top_iff`: when the conditional divergence is finite.
* `TauCeti.klDiv_comp_le_condKL`: the divergence of the laws of the output is at most the
  conditional divergence.
* `TauCeti.klDiv_compProd_eq_add_condKL`: the chain rule
  `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + condKL κ η μ`.
* `TauCeti.condKL_compProd`: the chain rule for the conditional divergence,
  `condKL (κ₁ ⊗ₖ κ₂) (η₁ ⊗ₖ η₂) μ = condKL κ₁ η₁ μ + condKL κ₂ η₂ (μ ⊗ₘ κ₁)`.
* `TauCeti.klDiv_compProd_eq_add_condKL_posterior`: the chain rule with posteriors,
  `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv (κ ∘ₘ μ) (η ∘ₘ ν) + condKL (κ†μ) (η†ν) (κ ∘ₘ μ)`.
* `TauCeti.klDiv_compProd_boolKernel_prod` and `TauCeti.klDiv_prod_compProd_boolKernel`: the
  divergence between `ρ ⊗ₘ boolKernel μ ν` and `ρ.prod ξ`, in both directions, for a finite measure
  `ρ` on `Bool`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/KullbackLeibler/CondKL.lean` by Rémy Degenne and Lorenzo Luccioli; that file is
adapted from testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds).

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Section 2.5, for the conditional relative entropy and the chain rule.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ ν : Measure α} {κ κ' η η' : Kernel α β}

/-- The **conditional Kullback–Leibler divergence** of the kernels `κ` and `η` given the measure
`μ`: the divergence `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)` of the two joint laws. If `α` is countable or `β` is
countably generated, it is `∫⁻ a, klDiv (κ a) (η a) ∂μ` for finite `μ`, `κ` and `η`
(`TauCeti.condKL_eq_lintegral`). -/
noncomputable def condKL (κ η : Kernel α β) (μ : Measure α) : ℝ≥0∞ :=
  klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)

theorem condKL_def (κ η : Kernel α β) (μ : Measure α) :
    condKL κ η μ = klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) :=
  (rfl)

/-! ### First properties -/

@[simp]
theorem condKL_self (κ : Kernel α β) [IsFiniteKernel κ] (μ : Measure α) [IsFiniteMeasure μ] :
    condKL κ κ μ = 0 := by
  rw [condKL_def, klDiv_self]

@[simp]
theorem condKL_zero_measure (κ η : Kernel α β) : condKL κ η 0 = 0 := by
  simp [condKL_def]

/-- The conditional divergence only depends on the kernels up to `μ`-almost everywhere equality. -/
theorem condKL_congr [IsSFiniteKernel κ] [IsSFiniteKernel κ'] [IsSFiniteKernel η]
    [IsSFiniteKernel η'] (hκ : κ =ᵐ[μ] κ') (hη : η =ᵐ[μ] η') : condKL κ η μ = condKL κ' η' μ := by
  rw [condKL_def, condKL_def, Measure.compProd_congr hκ, Measure.compProd_congr hη]

/-- The conditional divergence of two constant kernels is the divergence of their values, scaled by
the mass of the conditioning measure. -/
@[simp]
theorem condKL_const (ξ : Measure α) [IsFiniteMeasure ξ] (P Q : Measure β) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    condKL (Kernel.const α P) (Kernel.const α Q) ξ = ξ univ * klDiv P Q := by
  rw [condKL_def, Measure.compProd_const, Measure.compProd_const, Measure.klDiv_prod_right]

/-- The divergence of the laws `κ ∘ₘ μ` and `η ∘ₘ μ` of the output is at most the conditional
divergence of the kernels. -/
theorem klDiv_comp_le_condKL (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η]
    (μ : Measure α) [IsFiniteMeasure μ] : klDiv (κ ∘ₘ μ) (η ∘ₘ μ) ≤ condKL κ η μ := by
  rw [condKL_def, ← Measure.snd_compProd, ← Measure.snd_compProd]
  exact klDiv_map_le _ _ measurable_snd

/-! ### The conditional divergence as an integral -/

section Integral

variable [MeasurableSpace.CountableOrCountablyGenerated α β] [IsFiniteMeasure μ]
  [IsFiniteKernel κ] [IsFiniteKernel η]

/-- The conditional divergence is the average of the divergences of the kernels, if `α` is countable
or `β` is countably generated. -/
theorem condKL_eq_lintegral : condKL κ η μ = ∫⁻ a, klDiv (κ a) (η a) ∂μ :=
  klDiv_compProd_right

/-- The conditional divergence of two finite kernels is zero exactly when they agree almost
everywhere. -/
@[simp]
theorem condKL_eq_zero_iff : condKL κ η μ = 0 ↔ κ =ᵐ[μ] η := by
  rw [condKL_def, klDiv_eq_zero_iff, Kernel.compProd_eq_iff]

/-- The conditional divergence is finite exactly when almost all the pairs `κ a`, `η a` have finite
divergence, that is `κ a ≪ η a` with an integrable log-likelihood ratio, and this divergence is an
integrable function of `a`. -/
theorem condKL_ne_top_iff :
    condKL κ η μ ≠ ∞ ↔ (∀ᵐ a ∂μ, κ a ≪ η a) ∧ (∀ᵐ a ∂μ, Integrable (llr (κ a) (η a)) (κ a)) ∧
      Integrable (fun a ↦ (klDiv (κ a) (η a)).toReal) μ := by
  have hm := (Kernel.measurable_klDiv κ η).aemeasurable (μ := μ)
  rw [← and_assoc, ← Filter.eventually_and, condKL_eq_lintegral]
  simp_rw [← klDiv_ne_top_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h_ae, h_int⟩ ↦ (integrable_toReal_iff hm h_ae).1 h_int⟩
  have h_ae : ∀ᵐ a ∂μ, klDiv (κ a) (η a) ≠ ∞ := (ae_lt_top' hm h).mono fun _ ha ↦ ha.ne
  exact ⟨h_ae, (integrable_toReal_iff hm h_ae).2 h⟩

/-- When it is finite, the conditional divergence is the Bochner integral of the real divergences of
the kernels. -/
theorem toReal_condKL (h : condKL κ η μ ≠ ∞) :
    (condKL κ η μ).toReal = ∫ a, (klDiv (κ a) (η a)).toReal ∂μ := by
  have hm := (Kernel.measurable_klDiv κ η).aemeasurable (μ := μ)
  rw [condKL_eq_lintegral] at h ⊢
  rw [integral_toReal hm (ae_lt_top' hm h)]

end Integral

/-- On a countable space with measurable singletons, the conditional divergence is the sum of the
divergences of the kernels weighted by the masses of the points. -/
theorem condKL_eq_tsum [Countable α] [MeasurableSingletonClass α] [IsFiniteMeasure μ]
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    condKL κ η μ = ∑' a, μ {a} * klDiv (κ a) (η a) := by
  simp_rw [condKL_eq_lintegral, lintegral_countable', mul_comm]

/-! ### Chain rules -/

/-- **Chain rule** for the Kullback–Leibler divergence, on arbitrary measurable spaces: the
divergence of two joint laws is that of the first marginals plus the conditional divergence of the
kernels. This is Mathlib's `InformationTheory.klDiv_compProd_eq_add`, written with
`TauCeti.condKL`. -/
theorem klDiv_compProd_eq_add_condKL (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + condKL κ η μ :=
  klDiv_compProd_eq_add μ ν κ η

/-- **Chain rule** for the conditional Kullback–Leibler divergence, on arbitrary measurable spaces:
the conditional divergence of two composition-products is that of the first kernels plus that of the
second kernels given the joint law `μ ⊗ₘ κ₁`. -/
theorem condKL_compProd (μ : Measure α) [IsFiniteMeasure μ] (κ₁ η₁ : Kernel α β) [IsFiniteKernel κ₁]
    [IsFiniteKernel η₁] (κ₂ η₂ : Kernel (α × β) γ) [IsMarkovKernel κ₂] [IsMarkovKernel η₂] :
    condKL (κ₁ ⊗ₖ κ₂) (η₁ ⊗ₖ η₂) μ = condKL κ₁ η₁ μ + condKL κ₂ η₂ (μ ⊗ₘ κ₁) := by
  rw [condKL_def, ← Measure.compProd_assoc', ← Measure.compProd_assoc',
    Measure.klDiv_map_measurableEquiv, klDiv_compProd_eq_add_condKL, ← condKL_def]

/-- **Chain rule with posteriors**: the divergence of two joint laws is that of the laws of the
second coordinate plus the conditional divergence of the posteriors of the first coordinate given
the second one. -/
theorem klDiv_compProd_eq_add_condKL_posterior [StandardBorelSpace α] [Nonempty α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (κ η : Kernel α β) [IsFiniteKernel κ]
    [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv (κ ∘ₘ μ) (η ∘ₘ ν) + condKL (κ†μ) (η†ν) (κ ∘ₘ μ) := by
  rw [← klDiv_compProd_eq_add_condKL, compProd_posterior_eq_map_swap,
    compProd_posterior_eq_map_swap]
  exact (Measure.klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodComm).symm

/-! ### Mixtures over two points -/

section Bool

variable (ρ : Measure Bool) [IsFiniteMeasure ρ] (μ ν ξ : Measure α) [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] [IsFiniteMeasure ξ]

/-- The divergence from the joint law of a bit and an observation, with law `μ` or `ν` according to
the bit, to a product law with the same first factor is the sum of the divergences from `μ` and
from `ν` to the second factor, weighted by the masses of the two values of the bit. -/
theorem klDiv_compProd_boolKernel_prod :
    klDiv (ρ ⊗ₘ Kernel.boolKernel μ ν) (ρ.prod ξ) =
      ρ {false} * klDiv μ ξ + ρ {true} * klDiv ν ξ := by
  rw [← Measure.compProd_const, ← condKL_def, condKL_eq_tsum, tsum_bool]
  simp

/-- The divergence from a product law on `Bool × α` to the joint law of a bit and an observation,
with law `μ` or `ν` according to the bit, with the same first factor. It is the sum of the
divergences from the second factor to `μ` and to `ν`, weighted by the masses of the two values of
the bit. -/
theorem klDiv_prod_compProd_boolKernel :
    klDiv (ρ.prod ξ) (ρ ⊗ₘ Kernel.boolKernel μ ν) =
      ρ {false} * klDiv ξ μ + ρ {true} * klDiv ξ ν := by
  rw [← Measure.compProd_const, ← condKL_def, condKL_eq_tsum, tsum_bool]
  simp

end Bool

end TauCeti
