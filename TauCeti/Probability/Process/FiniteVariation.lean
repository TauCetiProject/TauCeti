/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import TauCeti.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.Variation
import TauCeti.Topology.Order.WithTop
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous
import TauCeti.Topology.Order.Cadlag

/-!
# Processes of finite variation

A process `X : ι → Ω → E`, indexed by a linear order and with values in an extended pseudometric
space (or, more generally, a `WeakPseudoEMetricSpace` such as `ℝ≥0∞`), has *finite variation*
(`TauCeti.HasFiniteVariation X`) if every path `t ↦ X t ω` is right-continuous and has bounded
variation on every closed interval `[a, b]`. The condition is imposed on every path, not almost
every one, so that it is preserved by operations on paths without any measurability. Together
with adaptedness, it defines the class `𝒱` of adapted processes of finite variation: the
finite-variation parts of semimartingales, and the integrators of the pathwise Stieltjes integral.
The processes of integrable and of locally integrable variation are defined in
`TauCeti.Probability.Process.IntegrableVariation`.

This file gives the basic API of the class. Unless stated otherwise, the results hold for values in
a `WeakPseudoEMetricSpace` and any topology on the index order.

* *Examples.* Constant processes and processes constant in time have finite variation
  (`TauCeti.hasFiniteVariation_const`, `TauCeti.hasFiniteVariation_const_fun`), and so do real
  processes with nondecreasing right-continuous paths (`TauCeti.hasFiniteVariation_of_monotone`).
  On a locally finite order with its order topology, such as `ℕ`, every process with values in a
  pseudometric space has finite variation (`TauCeti.hasFiniteVariation_of_locallyFiniteOrder`).
* *Paths.* For the order topology on the index and values in a complete extended pseudometric
  space, the paths of a process of finite variation are càdlàg
  (`TauCeti.HasFiniteVariation.isCadlag`). When the index has a least element, they have bounded
  variation on every initial segment `(-∞, t]`
  (`TauCeti.HasFiniteVariation.boundedVariationOn_Iic`).
* *Operations.* For values in extended pseudometric spaces, the class is preserved by composition
  with Lipschitz maps (`LipschitzWith.comp_hasFiniteVariation`), in particular by continuous linear
  maps between seminormed spaces (`TauCeti.HasFiniteVariation.continuousLinearMap_comp`) and by
  bounded scalar multiplication in pseudometric spaces
  (`TauCeti.HasFiniteVariation.const_smul`). When translations are isometries and addition is
  continuous, it is closed under sums, finite sums, negation and differences
  (`TauCeti.HasFiniteVariation.add`, `TauCeti.HasFiniteVariation.finset_sum`,
  `TauCeti.HasFiniteVariation.neg`, `TauCeti.HasFiniteVariation.sub`,
  `TauCeti.HasFiniteVariation.sub_const`); this covers every seminormed commutative group
  (`SeminormedAddCommGroup`).
* *Stopping.* For an order-closed topology on an index with a least element, stopping at any random
  time and killing the paths where the time is `⊥` preserves finite variation
  (`TauCeti.HasFiniteVariation.stopIndicator`), so the class is stable in the sense of
  `ProbabilityTheory.IsStable` (`MeasureTheory.Filtration.isStable_hasFiniteVariation`). For a
  second-countable order topology and pseudometrizable values, so is the class `𝒱`
  (`MeasureTheory.Filtration.isStable_stronglyAdapted_hasFiniteVariation`).
* *Locally integrable variation.* On an index with a least element, a countably generated `atTop`
  and the order topology, a process whose variation on each `(-∞, t]` has finite expectation has,
  along a localizing sequence, a total variation of finite expectation
  (`TauCeti.locally_lintegral_eVariationOn_lt_top_of_forall_Iic`).
* *Variation processes.* For the order topology on the index, the variation process of a process
  of finite variation with values in an extended pseudometric space, from any starting time, has
  finite variation (`TauCeti.HasFiniteVariation.variationProcess`). If the index also has a least
  element, so do the positive and negative variation processes of a real process of finite
  variation (`TauCeti.HasFiniteVariation.posVariationProcess`,
  `TauCeti.HasFiniteVariation.negVariationProcess`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3a.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.

## Provenance

The definition of `HasFiniteVariation` and the statements of `HasFiniteVariation.isCadlag` and
`Filtration.isStable_hasFiniteVariation` follow brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/FiniteVariation/Process.lean` by Rémy Degenne. The proofs here are written on
top of Tau Ceti's path-level results on locally bounded variation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

section Definition

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E]

/-- A process has *finite variation* if each of its paths is right-continuous and has bounded
variation on every closed interval. Together with adaptedness, this defines the class `𝒱` of
adapted processes of finite variation. -/
structure HasFiniteVariation (X : ι → Ω → E) : Prop where
  /-- Every path of a process of finite variation is right-continuous. -/
  isRightContinuous : ∀ ω, IsRightContinuous (X · ω)
  /-- Every path of a process of finite variation has bounded variation on every closed
  interval. -/
  locallyBoundedVariationOn : ∀ ω, LocallyBoundedVariationOn (X · ω) univ

end Definition

section Examples

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E]

/-- A process constant in time has finite variation. -/
@[simp]
theorem hasFiniteVariation_const_fun (Y : Ω → E) : HasFiniteVariation (fun _ : ι ↦ Y) where
  isRightContinuous _ := IsRightContinuous.const
  locallyBoundedVariationOn _ _ _ _ _ := by simp [BoundedVariationOn]

/-- A constant process has finite variation. It is not a `simp` lemma, because `simp` proves it
with `hasFiniteVariation_const_fun`. -/
theorem hasFiniteVariation_const (c : E) : HasFiniteVariation (fun _ _ ↦ c : ι → Ω → E) :=
  hasFiniteVariation_const_fun _

/-- The zero process has finite variation. -/
@[simp]
theorem hasFiniteVariation_zero [Zero E] : HasFiniteVariation (0 : ι → Ω → E) :=
  hasFiniteVariation_const_fun 0

/-- A real process whose paths are nondecreasing and right-continuous has finite variation. -/
theorem hasFiniteVariation_of_monotone {X : ι → Ω → ℝ} (hX : ∀ ω, Monotone (X · ω))
    (hc : ∀ ω, IsRightContinuous (X · ω)) : HasFiniteVariation X where
  isRightContinuous := hc
  locallyBoundedVariationOn ω := ((hX ω).monotoneOn univ).locallyBoundedVariationOn

/-- On a locally finite order with its order topology, such as `ℕ`, every process with values in a
pseudometric space has finite variation: the topology is discrete, and a closed interval is finite.
Finite distances are needed: in an extended metric space, a path jumping between two points at
infinite distance has infinite variation. -/
theorem hasFiniteVariation_of_locallyFiniteOrder {F : Type*} [PseudoMetricSpace F]
    [OrderTopology ι] [LocallyFiniteOrder ι] (X : ι → Ω → F) : HasFiniteVariation X where
  isRightContinuous _ := (isCadlag_of_locallyFiniteOrder _).isRightContinuous
  locallyBoundedVariationOn ω a b _ _ := by
    simpa only [univ_inter] using BoundedVariationOn.of_finite (X · ω) (Icc a b)

end Examples

section Paths

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [PseudoEMetricSpace E] [CompleteSpace E] {X : ι → Ω → E}

/-- The paths of a process of finite variation with values in a complete space are càdlàg. -/
theorem HasFiniteVariation.isCadlag (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) :=
  (hX.locallyBoundedVariationOn ω).isCadlag (hX.isRightContinuous ω)

end Paths

section Iic

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] {X : ι → Ω → E}

/-- When the index has a least element, the paths of a process of finite variation have bounded
variation on every `(-∞, t]`. -/
theorem HasFiniteVariation.boundedVariationOn_Iic (hX : HasFiniteVariation X) (ω : Ω) (t : ι) :
    BoundedVariationOn (X · ω) (Iic t) := by
  simpa [Icc_bot] using hX.locallyBoundedVariationOn ω ⊥ t (mem_univ _) (mem_univ _)

end Iic

section Lipschitz

variable {ι Ω E F : Type*} [LinearOrder ι] [TopologicalSpace ι] [PseudoEMetricSpace E]
  [PseudoEMetricSpace F] {X : ι → Ω → E}

/-- The image of a process of finite variation by a Lipschitz map has finite variation. -/
theorem _root_.LipschitzWith.comp_hasFiniteVariation {f : E → F} {C : NNReal}
    (hf : LipschitzWith C f) (hX : HasFiniteVariation X) :
    HasFiniteVariation (fun t ω ↦ f (X t ω)) where
  isRightContinuous ω := (hX.isRightContinuous ω).continuous_comp hf.continuous
  locallyBoundedVariationOn ω := hf.comp_locallyBoundedVariationOn (hX.locallyBoundedVariationOn ω)

end Lipschitz

section Normed

variable {ι Ω E F : Type*} [LinearOrder ι] [TopologicalSpace ι] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] {X : ι → Ω → E}

/-- The image of a process of finite variation by a continuous linear map has finite variation. -/
theorem HasFiniteVariation.continuousLinearMap_comp {𝕜 𝕜₂ : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂}
    [RingHomIsometric σ] (hX : HasFiniteVariation X) (L : E →SL[σ] F) :
    HasFiniteVariation (fun t ω ↦ L (X t ω)) :=
  L.lipschitzWith.comp_hasFiniteVariation hX

end Normed

section Algebra

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [PseudoEMetricSpace E]
  {X Y : ι → Ω → E}

namespace HasFiniteVariation

/-- The sum of two processes of finite variation has finite variation. -/
protected theorem add [Add E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] [ContinuousAdd E]
    (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) : HasFiniteVariation (X + Y) where
  isRightContinuous ω := (hX.isRightContinuous ω).add (hY.isRightContinuous ω)
  locallyBoundedVariationOn ω :=
    (hX.locallyBoundedVariationOn ω).add (hY.locallyBoundedVariationOn ω)

/-- A finite sum of processes of finite variation has finite variation. -/
protected theorem finset_sum [AddCommMonoid E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]
    [ContinuousAdd E] {κ : Type*} {s : Finset κ} {X : κ → ι → Ω → E}
    (hX : ∀ i ∈ s, HasFiniteVariation (X i)) : HasFiniteVariation (∑ i ∈ s, X i) :=
  Finset.sum_induction X HasFiniteVariation (fun _ _ ↦ .add) hasFiniteVariation_zero hX

section AddGroup

variable [AddGroup E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

/-- The negation of a process of finite variation has finite variation. -/
protected theorem neg (hX : HasFiniteVariation X) : HasFiniteVariation (-X) :=
  isometry_neg.lipschitzWith.comp_hasFiniteVariation hX

variable [ContinuousAdd E]

/-- The difference of two processes of finite variation has finite variation. -/
protected theorem sub (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Subtracting a random variable `c`, constant in time, from a process of finite variation gives
a process of finite variation. With `c = X a` the result vanishes at the time `a`, and for
`a = ⊥` this removes the initial value. -/
theorem sub_const (hX : HasFiniteVariation X) (c : Ω → E) :
    HasFiniteVariation (fun t ω ↦ X t ω - c ω) :=
  hX.sub (hasFiniteVariation_const_fun c)

end AddGroup

end HasFiniteVariation

end Algebra

section SMul

variable {ι Ω 𝕜 E : Type*} [LinearOrder ι] [TopologicalSpace ι] [PseudoMetricSpace 𝕜]
  [PseudoMetricSpace E] [Zero 𝕜] [Zero E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] {X : ι → Ω → E}

/-- A scalar multiple of a process of finite variation has finite variation. -/
protected theorem HasFiniteVariation.const_smul (hX : HasFiniteVariation X) (c : 𝕜) :
    HasFiniteVariation (c • X) :=
  (LipschitzWith.of_dist_le_mul (K := nnDist c 0) fun _ _ ↦
    dist_smul_pair c _ _).comp_hasFiniteVariation hX

end SMul

section Stopping

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] [Zero E] {X : ι → Ω → E}

/-- Stopping a process of finite variation at a random time `τ` and killing its paths where
`τ = ⊥` gives a process of finite variation. The time `τ` need not be a stopping time. -/
theorem HasFiniteVariation.stopIndicator [OrderClosedTopology ι] (hX : HasFiniteVariation X)
    (τ : Ω → WithTop ι) : HasFiniteVariation (stopIndicator τ X) where
  isRightContinuous ω := (hX.isRightContinuous ω).stopIndicator
  locallyBoundedVariationOn ω := (hX.locallyBoundedVariationOn ω).stopIndicator

/-- A process whose variation on each initial segment `Iic t` has finite expectation has locally
integrable variation. The paths need not be right-continuous. -/
theorem locally_lintegral_eVariationOn_lt_top_of_forall_Iic [OrderTopology ι]
    [(atTop : Filter ι).IsCountablyGenerated] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ι mΩ} (hX : ∀ t, ∫⁻ ω, eVariationOn (X · ω) (Iic t) ∂P < ∞) :
    Locally (fun Y ↦ ∫⁻ ω, eVariationOn (Y · ω) univ ∂P < ∞) 𝓕 X P := by
  -- Localize along the deterministic times `T n`.
  obtain ⟨T, hT_mono, hT_top, hT⟩ := WithTop.exists_monotone_tendsto_top_min_eq (ι := ι)
  refine locally_iff_stopIndicator.2 ⟨fun n _ ↦ T n,
    { isStoppingTime n := by simp [IsStoppingTime]
      mono := ae_of_all _ fun _ ↦ hT_mono
      tendsto_top := ae_of_all _ fun _ ↦ hT_top }, fun n ↦ ?_⟩
  obtain ⟨w, hw⟩ := hT n
  refine (lintegral_mono fun ω ↦ ?_).trans_lt (hX w)
  by_cases h : ⊥ < T n
  · -- The path stopped at `T n` is the path composed with `min w`.
    have h_eq : (MeasureTheory.stopIndicator (fun _ ↦ T n) X · ω) = (X · ω) ∘ (min w ·) := by
      ext t
      rw [stopIndicator_apply, ite_eq_left h, hw t, WithTop.untopA_eq_untop WithTop.coe_ne_top,
        WithTop.untop_coe, Function.comp_apply]
    rw [h_eq]
    exact eVariationOn.comp_le_of_monotoneOn _ _ (fun _ _ _ _ hst ↦ min_le_min_left w hst)
      fun _ _ ↦ min_le_left _ _
  · simp [stopIndicator_apply, h, eVariationOn.constant_on]

end Stopping

end TauCeti

namespace MeasureTheory.Filtration

open TauCeti

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] [Zero E]

/-- The processes of finite variation form a stable class. -/
theorem isStable_hasFiniteVariation [OrderClosedTopology ι] {mΩ : MeasurableSpace Ω}
    (𝓕 : Filtration ι mΩ) : IsStable 𝓕 (HasFiniteVariation : (ι → Ω → E) → Prop) :=
  isStable_iff_stopIndicator.2 fun _ hX τ _ ↦ hX.stopIndicator τ

/-- The strongly adapted processes of finite variation, the class `𝒱`, form a stable class. -/
theorem isStable_stronglyAdapted_hasFiniteVariation [OrderTopology ι] [SecondCountableTopology ι]
    [TopologicalSpace.PseudoMetrizableSpace E] {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ι mΩ) :
    IsStable 𝓕 fun X : ι → Ω → E ↦ StronglyAdapted 𝓕 X ∧ HasFiniteVariation X :=
  isStable_iff_stopIndicator.2 fun _ hX τ hτ ↦
    ⟨hX.1.stopIndicator hX.2.isRightContinuous hτ, hX.2.stopIndicator τ⟩

end MeasureTheory.Filtration

namespace TauCeti

section VariationProcess

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]

/-- The variation process of a process of finite variation, from any starting time, has finite
variation. -/
theorem HasFiniteVariation.variationProcess [PseudoEMetricSpace E] {X : ι → Ω → E}
    (hX : HasFiniteVariation X) (a : ι) : HasFiniteVariation (variationProcess X a) :=
  hasFiniteVariation_of_monotone
    (fun ω ↦ (hX.locallyBoundedVariationOn ω).monotone_variationProcess a)
    fun ω ↦ (hX.locallyBoundedVariationOn ω).isRightContinuous_variationProcess
      (hX.isRightContinuous ω) a

variable [OrderBot ι] {A : ι → Ω → ℝ}

/-- The positive variation process of a real process of finite variation has finite variation. -/
theorem HasFiniteVariation.posVariationProcess (hA : HasFiniteVariation A) :
    HasFiniteVariation (posVariationProcess A) :=
  hasFiniteVariation_of_monotone
    (fun ω ↦ (hA.locallyBoundedVariationOn ω).monotone_posVariationProcess)
    fun ω ↦ (hA.locallyBoundedVariationOn ω).isRightContinuous_posVariationProcess
      (hA.isRightContinuous ω)

/-- The negative variation process of a real process of finite variation has finite variation. -/
theorem HasFiniteVariation.negVariationProcess (hA : HasFiniteVariation A) :
    HasFiniteVariation (negVariationProcess A) :=
  hasFiniteVariation_of_monotone
    (fun ω ↦ (hA.locallyBoundedVariationOn ω).monotone_negVariationProcess)
    fun ω ↦ (hA.locallyBoundedVariationOn ω).isRightContinuous_negVariationProcess
      (hA.isRightContinuous ω)

end VariationProcess

end TauCeti
