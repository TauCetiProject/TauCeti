/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Borel

/-!
# Conditional symmetry of exchangeable differences

If the pairs `(f, g)` and `(g, f)` have the same conditional law given a past σ-algebra,
they still have the same conditional law after revealing `f + g`. In particular `f - g`
is conditionally symmetric given the past and the sum. Its integral on every event of
this enlarged σ-algebra vanishes, and its conditional expectation is zero.

These identities justify the difference increment in the interleaving argument for
exchangeable martingale pairs: first reveal half the sum of the two increments, then
reveal half their difference. The second increment remains centered after the first
has been revealed. The conditioning level may be σ-finite and the ambient measure infinite.
Arithmetic is assumed measurable for the product σ-algebra; in particular this applies to
real and complex separable Banach spaces with their Borel σ-algebras. For a.e. strongly
measurable variables, the final results remove this arithmetic measurability assumption
by restricting to essentially separable ranges, so nonseparable Banach spaces are covered.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.CondIdentDistrib

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace E] {f g : Ω → E}

/-- Revealing the sum of a conditionally exchangeable pair preserves its conditional
exchangeability. No topology or regular conditional distribution is required. -/
theorem swap_sup_comap_add [AddCommMonoid E] [MeasurableAdd₂ E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    CondIdentDistrib (m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance)
      (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ := by
  have hjoint := h.comp (measurable_id.prodMk (measurable_fst.add measurable_snd))
  have hcommon : CondIdentDistrib m
      (fun ω ↦ ((f ω, g ω), f ω + g ω))
      (fun ω ↦ ((g ω, f ω), f ω + g ω)) μ :=
    hjoint.congr Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ by
      simp [add_comm])
  exact hcommon.sup_comap hm

/-- The difference of a conditionally exchangeable pair is conditionally symmetric after
revealing the sum, together with all past information. -/
theorem sub_neg_sup_comap_add [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    CondIdentDistrib (m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance)
      (fun ω ↦ f ω - g ω) (-(fun ω ↦ f ω - g ω)) μ := by
  have hdiff := (h.swap_sup_comap_add hm).comp (measurable_fst.sub measurable_snd)
  exact hdiff.congr Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun ω ↦ neg_sub (f ω) (g ω) |>.symm)

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
  [MeasurableAdd₂ E] [MeasurableSub₂ E]

/-- The difference of a conditionally exchangeable Banach-valued pair has conditional
expectation zero given the past and the sum. -/
theorem condExp_sub_eq_zero_of_swap [CompleteSpace E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    μ[fun ω ↦ f ω - g ω |
      m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance] =ᵐ[μ] 0 :=
  (h.sub_neg_sup_comap_add hm).condExp_eq_zero_of_neg

end NormedSpace

end TauCeti.CondIdentDistrib

namespace TauCeti.CondIdentDistrib

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace E] {f g : Ω → E}

section TopologicalGroup

variable [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]

/-- Revealing the sum preserves conditional exchangeability for a.e. strongly measurable
variables in an arbitrary pseudometrizable topological commutative monoid. No separability
or measurability of arithmetic for the product σ-algebra is required.
Strong measurability of the second variable follows
from exchangeability. -/
theorem swap_sup_comap_add_of_aestronglyMeasurable [AddCommMonoid E] [ContinuousAdd E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable f μ) :
    CondIdentDistrib (m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance)
      (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ := by
  have hg := (h.identDistrib.comp measurable_fst).aestronglyMeasurable_snd hf
  have hfst : @Measurable (E × E) E (borel (E × E)) _ Prod.fst :=
    continuous_fst.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  have hsnd : @Measurable (E × E) E (borel (E × E)) _ Prod.snd :=
    continuous_snd.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  have hadd : @Measurable (E × E) E (borel (E × E)) _ (fun z ↦ z.1 + z.2) :=
    continuous_add.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  have hjoint := h.comp_of_measurable_borel_prod hf hg ((hfst.prodMk hsnd).prodMk hadd)
  have hcommon : CondIdentDistrib m
      (fun ω ↦ ((f ω, g ω), f ω + g ω))
      (fun ω ↦ ((g ω, f ω), f ω + g ω)) μ :=
    hjoint.congr Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun ω ↦ by
      simp [add_comm])
  exact hcommon.sup_comap hm

/-- The difference of an a.e. strongly measurable conditionally exchangeable pair is
conditionally symmetric given the past and the sum, also in nonseparable
pseudometrizable topological commutative groups. -/
theorem sub_neg_sup_comap_add_of_aestronglyMeasurable
    [AddCommGroup E] [IsTopologicalAddGroup E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable f μ) :
    CondIdentDistrib (m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance)
      (fun ω ↦ f ω - g ω) (-(fun ω ↦ f ω - g ω)) μ := by
  have hg := (h.identDistrib.comp measurable_fst).aestronglyMeasurable_snd hf
  have hsub : @Measurable (E × E) E (borel (E × E)) _ (fun z ↦ z.1 - z.2) :=
    continuous_sub.borel_measurable.mono le_rfl (le_of_eq BorelSpace.measurable_eq)
  have hswap := h.swap_sup_comap_add_of_aestronglyMeasurable hm hf
  have hdiff := hswap.comp_of_measurable_borel_prod hf hg hsub
  exact hdiff.congr Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun ω ↦ (neg_sub (f ω) (g ω)).symm)

end TopologicalGroup

/-- An a.e. strongly measurable conditionally exchangeable Banach-valued pair has a centered
difference after revealing the sum, without a separability assumption on its Banach space. -/
theorem condExp_sub_eq_zero_of_swap_of_aestronglyMeasurable
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [BorelSpace E]
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hf : AEStronglyMeasurable f μ) :
    μ[fun ω ↦ f ω - g ω |
      m ⊔ MeasurableSpace.comap (fun ω ↦ f ω + g ω) inferInstance] =ᵐ[μ] 0 :=
  (h.sub_neg_sup_comap_add_of_aestronglyMeasurable hm hf).condExp_eq_zero_of_neg

end TauCeti.CondIdentDistrib
