/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import TauCeti.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.Variation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.RightContinuous

/-!
# Processes of finite variation

A process `X : ι → Ω → E`, indexed by a linear order and with values in an extended pseudometric
space (or, more generally, a `WeakPseudoEMetricSpace` such as `ℝ≥0∞`), has *finite variation*
(`TauCeti.HasFiniteVariation X`) if every path `t ↦ X t ω` is right-continuous and has bounded
variation on every closed interval `[a, b]`. The condition is imposed on every path, not almost
every one, so that it is preserved by operations on paths without any measurability. Together
with adaptedness, it defines the class `𝒱` of adapted processes of finite variation: the
finite-variation parts of semimartingales, and the integrators of the pathwise Stieltjes integral.

This file gives the basic API of the class.

* *Examples.* Constant processes, processes constant in time, real processes with nondecreasing
  right-continuous paths, and, on a locally finite order such as `ℕ`, all processes with values
  in a pseudometric space have finite variation
  (`TauCeti.hasFiniteVariation_const`, `TauCeti.hasFiniteVariation_const_fun`,
  `TauCeti.hasFiniteVariation_of_monotone`, `TauCeti.hasFiniteVariation_of_locallyFiniteOrder`).
* *Paths.* For complete values, the paths of a process of finite variation are càdlàg
  (`TauCeti.HasFiniteVariation.isCadlag`).
* *Operations.* The class is preserved by composition with Lipschitz maps, in particular with
  continuous linear maps, and is a vector space when the values are in a normed space
  (`LipschitzWith.comp_hasFiniteVariation`, `TauCeti.HasFiniteVariation.continuousLinearMap_comp`,
  `TauCeti.HasFiniteVariation.add`, `TauCeti.HasFiniteVariation.finset_sum`,
  `TauCeti.HasFiniteVariation.const_smul`, ...).
* *Stopping.* Stopping at any random time and killing the paths where the time is `⊥` preserves
  finite variation (`TauCeti.HasFiniteVariation.stopIndicator`), so the class and the class `𝒱`
  are stable in the sense of `ProbabilityTheory.IsStable` (`TauCeti.isStable_hasFiniteVariation`,
  `TauCeti.isStable_stronglyAdapted_hasFiniteVariation`).
* *Variation processes.* The variation process of a process of finite variation, from any starting
  time, has finite variation, and so do the positive and negative variation processes of a real one
  (`TauCeti.HasFiniteVariation.variationProcess`, `TauCeti.HasFiniteVariation.posVariationProcess`,
  `TauCeti.HasFiniteVariation.negVariationProcess`).

## References

* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter III, §1.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §3a.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §23.

## Provenance

The definition of `HasFiniteVariation` and the statements of `HasFiniteVariation.isCadlag` and
`isStable_hasFiniteVariation` follow brownian-motion (https://github.com/RemyDegenne/brownian-motion),
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/FiniteVariation/Process.lean` by Rémy Degenne. The proofs here are written on
top of Tau Ceti's path-level results on locally bounded variation.
-/

public section

open MeasureTheory ProbabilityTheory Set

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
  locallyBoundedVariationOn _ _ _ _ _ := by
    simp [BoundedVariationOn, eVariationOn.constant_on]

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
    [OrderTopology ι] [LocallyFiniteOrder ι] (X : ι → Ω → F) : HasFiniteVariation X := by
  let := LinearLocallyFiniteOrder.succOrder ι
  let := LinearLocallyFiniteOrder.predOrder ι
  have : DiscreteTopology ι := DiscreteTopology.of_predOrder_succOrder
  exact ⟨fun ω ↦ continuous_of_discreteTopology.isRightContinuous, fun ω a b _ _ ↦ by
    simpa only [univ_inter] using BoundedVariationOn.of_finite (X · ω) (Icc a b)⟩

end Examples

section Paths

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [PseudoEMetricSpace E] [CompleteSpace E] {X : ι → Ω → E}

/-- The paths of a process of finite variation with values in a complete space are càdlàg. -/
theorem HasFiniteVariation.isCadlag (hX : HasFiniteVariation X) (ω : Ω) : IsCadlag (X · ω) :=
  (hX.locallyBoundedVariationOn ω).isCadlag (hX.isRightContinuous ω)

end Paths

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
  [SeminormedAddCommGroup F] {X Y : ι → Ω → E}

namespace HasFiniteVariation

/-- The image of a process of finite variation by a continuous linear map has finite variation. -/
theorem continuousLinearMap_comp {𝕜 𝕜₂ : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜₂] [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] {σ : 𝕜 →+* 𝕜₂}
    [RingHomIsometric σ] (hX : HasFiniteVariation X) (L : E →SL[σ] F) :
    HasFiniteVariation (fun t ω ↦ L (X t ω)) :=
  L.lipschitzWith.comp_hasFiniteVariation hX

/-- The sum of two processes of finite variation has finite variation. -/
protected theorem add (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X + Y) where
  isRightContinuous ω := (hX.isRightContinuous ω).add (hY.isRightContinuous ω)
  locallyBoundedVariationOn ω :=
    (hX.locallyBoundedVariationOn ω).add (hY.locallyBoundedVariationOn ω)

/-- The negation of a process of finite variation has finite variation. -/
protected theorem neg (hX : HasFiniteVariation X) : HasFiniteVariation (-X) :=
  LipschitzWith.id.neg.comp_hasFiniteVariation hX

/-- The difference of two processes of finite variation has finite variation. -/
protected theorem sub (hX : HasFiniteVariation X) (hY : HasFiniteVariation Y) :
    HasFiniteVariation (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- A finite sum of processes of finite variation has finite variation. -/
protected theorem finset_sum {κ : Type*} {s : Finset κ} {X : κ → ι → Ω → E}
    (hX : ∀ i ∈ s, HasFiniteVariation (X i)) : HasFiniteVariation (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hX i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

/-- A scalar multiple of a process of finite variation has finite variation. -/
protected theorem const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (hX : HasFiniteVariation X) (c : 𝕜) : HasFiniteVariation (c • X) :=
  (lipschitzWith_smul c).comp_hasFiniteVariation hX

/-- Subtracting a random variable `c`, constant in time, from a process of finite variation gives
a process of finite variation. With `c = X a` the result vanishes at the time `a`, and for
`a = ⊥` this removes the initial value. -/
theorem sub_const (hX : HasFiniteVariation X) (c : Ω → E) :
    HasFiniteVariation (fun t ω ↦ X t ω - c ω) :=
  hX.sub (hasFiniteVariation_const_fun c)

end HasFiniteVariation

end Normed

section Stopping

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E] [Zero E] {X : ι → Ω → E}

/-- Stopping a process of finite variation at a random time `τ` and killing its paths where
`τ = ⊥` gives a process of finite variation. The time `τ` need not be a stopping time. -/
theorem HasFiniteVariation.stopIndicator [OrderClosedTopology ι] (hX : HasFiniteVariation X)
    (τ : Ω → WithTop ι) : HasFiniteVariation (stopIndicator τ X) where
  isRightContinuous ω := (hX.isRightContinuous ω).stopIndicator
  locallyBoundedVariationOn ω := (hX.locallyBoundedVariationOn ω).stopIndicator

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

end Stopping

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
