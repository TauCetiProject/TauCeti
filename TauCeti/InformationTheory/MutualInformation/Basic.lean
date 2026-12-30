/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.Probability.Kernel.Composition.ParallelComp

/-!
# Mutual information

The mutual information of a measure `ρ` on a product `α × β` is the Kullback–Leibler divergence
from `ρ` to the product of its marginals,

`mutualInfo ρ = klDiv ρ (ρ.fst.prod ρ.snd)`,

with values in `ℝ≥0∞`. If `ρ` is the joint law of two random variables, it measures how far they
are from being independent. If `ρ = μ ⊗ₘ κ`, it is the information that the output of the channel
`κ` carries about an input of law `μ`; Fano's inequality turns an upper bound on it into a lower
bound for the error probability or the risk of every procedure that recovers the input from the
output. The definition makes sense on all measurable spaces.

## Main definitions

* `MeasureTheory.Measure.mutualInfo ρ`: the mutual information of the two coordinates under `ρ`.

## Main results

* `MeasureTheory.Measure.mutualInfo_eq_zero_iff`,
  `MeasureTheory.Measure.mutualInfo_map_prodMk_eq_zero_iff_indepFun`: for finite measures, it is
  zero exactly for a product of the marginals, that is, for independent random variables.
* `MeasureTheory.Measure.mutualInfo_compProd`: for an s-finite input measure `μ` and a Markov kernel
  `κ`, it is the divergence from `μ ⊗ₘ κ` to `μ.prod (κ ∘ₘ μ)`.
* `MeasureTheory.Measure.mutualInfo_compProd_eq_lintegral`: if `μ` is finite, and the input space is
  countable or the output space is countably generated, it is also the integral under `μ` of the
  divergences from `κ a` to `κ ∘ₘ μ`, which is their average if `μ` is a probability measure.
* `MeasureTheory.Measure.mutualInfo_map_swap`: symmetry, if the marginals are σ-finite.
* `MeasureTheory.Measure.mutualInfo_parallelComp_comp_le`: **data processing**. Markov kernels
  applied to each coordinate do not increase the mutual information of a finite measure. For a
  Markov chain `X → Y → Z` this gives `I(X; Z) ≤ I(X; Y)`
  (`MeasureTheory.Measure.mutualInfo_compProd_comp_le`).
* `MeasureTheory.Measure.klDiv_prod_eq_add_mutualInfo`: **compensation identity**. The divergence
  from a probability measure `ρ` to a product `μ.prod ν`, where `μ` is a finite measure and `ν` a
  probability measure, is the sum of the divergences from the marginals of `ρ` to `μ` and `ν`, and
  of the mutual information.
* `MeasureTheory.Measure.mutualInfo_eq_iInf_klDiv`: the mutual information of a probability measure
  `ρ` is the least divergence from `ρ` to `ρ.fst.prod ξ`, over the probability measures `ξ`.
* `MeasureTheory.Measure.mutualInfo_map_diag_eq_top`: in a space with measurable equality, a random
  variable whose law gives mass zero to every point has infinite mutual information with itself.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/Divergence/MutualInformation/Basic.lean` by Rémy Degenne, declarations `mutualInfo`,
`mutualInfo_compProd`, `mutualInfo_map_swap`, `mutualInfo_parallelComp_comp_le`,
`mutualInfo_compProd_comp_le`, `klDiv_compProd_prod_eq_mutualInfo_add`.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Cambridge University Press, 2025, Chapters 3 and 4.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β γ δ Ω : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ} {mΩ : MeasurableSpace Ω}

/-- The mutual information of the two coordinates under a measure `ρ` on a product: the
Kullback–Leibler divergence from `ρ` to the product of its marginals. -/
noncomputable def mutualInfo (ρ : Measure (α × β)) : ℝ≥0∞ :=
  klDiv ρ (ρ.fst.prod ρ.snd)

/-- The defining formula of the mutual information. -/
theorem mutualInfo_def (ρ : Measure (α × β)) : mutualInfo ρ = klDiv ρ (ρ.fst.prod ρ.snd) :=
  (rfl)

/-- The mutual information under the joint law of two random variables is the divergence from the
joint law to the product of the two laws. -/
theorem mutualInfo_map_prodMk {P : Measure Ω} {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) :
    mutualInfo (P.map fun ω ↦ (X ω, Y ω)) =
      klDiv (P.map fun ω ↦ (X ω, Y ω)) ((P.map X).prod (P.map Y)) := by
  rw [mutualInfo_def, Measure.fst_map_prodMk₀ hX hY, Measure.snd_map_prodMk₀ hX hY]

/-! ### Independence -/

@[simp]
theorem mutualInfo_zero : mutualInfo (0 : Measure (α × β)) = 0 := by
  simp [mutualInfo_def]

/-- The mutual information of a finite measure is zero exactly when the measure is the product of
its marginals. -/
theorem mutualInfo_eq_zero_iff {ρ : Measure (α × β)} [IsFiniteMeasure ρ] :
    mutualInfo ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [mutualInfo_def, klDiv_eq_zero_iff]

/-- A product of probability measures has mutual information zero. For other masses this
fails in general, since the product of the marginals of `μ.prod ν` has another mass. -/
@[simp]
theorem mutualInfo_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : mutualInfo (μ.prod ν) = 0 := by
  simp [mutualInfo_def]

/-- Two random variables have mutual information zero exactly when they are independent. -/
theorem mutualInfo_map_prodMk_eq_zero_iff_indepFun {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α}
    {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfo (P.map fun ω ↦ (X ω, Y ω)) = 0 ↔ IndepFun X Y P := by
  rw [mutualInfo_map_prodMk hX hY, klDiv_eq_zero_iff, indepFun_iff_map_prod_eq_prod_map_map hX hY]

/-! ### Input and channel -/

/-- The mutual information between the input and the output of a Markov kernel `κ`, for an input of
law `μ`: the divergence from the joint law to the product of the input law and the output law. -/
theorem mutualInfo_compProd (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]

/-- The mutual information between the input and the output of a Markov kernel, for a finite input
measure `μ`, is the integral under `μ` of the divergence from the conditional law of the output to
its marginal law, if the input space is countable or the output space is countably generated. If `μ`
is a probability measure, this is an average over the input. -/
theorem mutualInfo_compProd_eq_lintegral [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    mutualInfo (μ ⊗ₘ κ) = ∫⁻ a, klDiv (κ a) (κ ∘ₘ μ) ∂μ := by
  rw [mutualInfo_compProd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  simp

/-! ### Symmetry and data processing -/

/-- The mutual information of a measure with σ-finite marginals is symmetric. -/
@[simp]
theorem mutualInfo_map_swap (ρ : Measure (α × β)) [SigmaFinite ρ.fst] [SigmaFinite ρ.snd] :
    mutualInfo (ρ.map Prod.swap) = mutualInfo ρ := by
  have : SigmaFinite ρ := .of_map ρ measurable_fst.aemeasurable ‹SigmaFinite ρ.fst›
  rw [mutualInfo_def, mutualInfo_def, Measure.fst_map_swap, Measure.snd_map_swap,
    ← Measure.prod_swap, ← MeasurableEquiv.coe_prodComm, Measure.klDiv_map_measurableEquiv]

/-- **Data processing** for the mutual information: applying a Markov kernel to each of the two
coordinates does not increase it. -/
theorem mutualInfo_parallelComp_comp_le (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (κ : Kernel α γ) [IsMarkovKernel κ] (η : Kernel β δ) [IsMarkovKernel η] :
    mutualInfo ((κ ∥ₖ η) ∘ₘ ρ) ≤ mutualInfo ρ := by
  rw [mutualInfo_def, mutualInfo_def, Measure.fst_parallelComp_comp, Measure.snd_parallelComp_comp,
    ← Measure.parallelComp_comp_prod]
  exact klDiv_comp_right_le _ _ _

/-- **Data processing** for the mutual information and measurable functions of the two
coordinates. -/
theorem mutualInfo_map_prodMap_le (ρ : Measure (α × β)) [IsFiniteMeasure ρ] {f : α → γ}
    {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    mutualInfo (ρ.map (Prod.map f g)) ≤ mutualInfo ρ := by
  have h := mutualInfo_parallelComp_comp_le ρ (.deterministic f hf) (.deterministic g hg)
  rwa [Kernel.deterministic_parallelComp_deterministic, Measure.deterministic_comp_eq_map] at h

/-- For a Markov chain `X → Y → Z`, where `X` has law `μ`, `Y` is drawn from `κ X` and `Z` from
`η Y`, the mutual information of `X` and `Z` is at most that of `X` and `Y`. -/
theorem mutualInfo_compProd_comp_le (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β)
    [IsFiniteKernel κ] (η : Kernel β γ) [IsMarkovKernel η] :
    mutualInfo (μ ⊗ₘ (η ∘ₖ κ)) ≤ mutualInfo (μ ⊗ₘ κ) := by
  rw [← Measure.parallelComp_comp_compProd]
  exact mutualInfo_parallelComp_comp_le _ _ _

/-! ### The compensation identity -/

/-- **Compensation identity**, for the second marginal: the divergence from a probability measure
`ρ` to `ρ.fst.prod ξ`, where `ξ` is a finite measure, exceeds the mutual information by the
divergence from the second marginal of `ρ` to `ξ`. -/
theorem klDiv_fst_prod_eq_mutualInfo_add (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (ξ : Measure β) [IsFiniteMeasure ξ] :
    klDiv ρ (ρ.fst.prod ξ) = mutualInfo ρ + klDiv ρ.snd ξ := by
  have hswap (ν : Measure β) [IsFiniteMeasure ν] :
      klDiv (ρ.map Prod.swap) (ν.prod ρ.fst) = klDiv ρ (ρ.fst.prod ν) := by
    rw [← Measure.prod_swap, ← MeasurableEquiv.coe_prodComm, Measure.klDiv_map_measurableEquiv]
  -- The chain rule splits off a first marginal, so exchange the two coordinates.
  have h := TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod (ρ := ρ.map Prod.swap) (μ := ξ) (μ' := ρ.fst)
  rwa [Measure.fst_map_swap, hswap, hswap, ← mutualInfo_def, add_comm] at h

/-- **Compensation identity**: the divergence from a probability measure `ρ` on a product to a
product `μ.prod ν`, where `μ` is a finite measure and `ν` a probability measure, is the sum of the
divergences from the marginals of `ρ` to `μ` and `ν` and of the mutual information of `ρ`. -/
theorem klDiv_prod_eq_add_mutualInfo (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    klDiv ρ (μ.prod ν) = klDiv ρ.fst μ + klDiv ρ.snd ν + mutualInfo ρ := by
  rw [TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod, klDiv_fst_prod_eq_mutualInfo_add,
    add_comm (mutualInfo ρ), add_assoc]

/-- **Compensation identity**, for an input of law `μ` and a Markov kernel `κ`: replacing the output
law `κ ∘ₘ μ` by another finite measure `ξ` in the formula for the mutual information adds the
divergence from the output law to `ξ`. -/
theorem klDiv_compProd_prod_eq_mutualInfo_add (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (ξ : Measure β) [IsFiniteMeasure ξ] :
    klDiv (μ ⊗ₘ κ) (μ.prod ξ) = mutualInfo (μ ⊗ₘ κ) + klDiv (κ ∘ₘ μ) ξ := by
  simpa using klDiv_fst_prod_eq_mutualInfo_add (μ ⊗ₘ κ) ξ

/-- The mutual information of a probability measure `ρ` is the least divergence from `ρ` to the
product of its first marginal and a probability measure. The minimum is attained at the second
marginal of `ρ`. -/
theorem mutualInfo_eq_iInf_klDiv (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ = ⨅ (ξ : Measure β) (_ : IsProbabilityMeasure ξ), klDiv ρ (ρ.fst.prod ξ) := by
  refine le_antisymm (le_iInf₂ fun ξ hξ ↦ ?_) ?_
  · rw [klDiv_fst_prod_eq_mutualInfo_add]
    exact le_self_add
  · rw [mutualInfo_def]
    exact iInf₂_le ρ.snd (inferInstance : IsProbabilityMeasure ρ.snd)

/-! ### Infinite mutual information -/

/-- In a space with measurable equality, that is, with a measurable diagonal, a random variable
whose law `μ` gives mass zero to every point has infinite mutual information with itself: the law of
the pair is carried by the diagonal, which is null for the product of the marginals. The measure `μ`
need not be finite, only nonzero. -/
theorem mutualInfo_map_diag_eq_top [MeasurableEq α] (μ : Measure α) [NeZero μ]
    [NullSingletonClass μ] : mutualInfo (μ.map fun a ↦ (a, a)) = ∞ := by
  rw [mutualInfo_map_prodMk aemeasurable_id' aemeasurable_id', Measure.map_id']
  refine klDiv_of_not_ac fun hac ↦ NeZero.ne μ ?_
  have h0 : (μ.prod μ) (Set.diagonal α) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (Measure.ae_fst_ne_snd_prod μ μ)
  have h := hac h0
  rw [Measure.map_apply (by fun_prop) measurableSet_diagonal] at h
  simpa [Set.preimage, Set.diagonal] using h

end MeasureTheory.Measure
