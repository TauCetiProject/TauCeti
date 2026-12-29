/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.Entropy.Pressure.FullShift
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Bernoulli
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Equicontinuous
import TauCeti.InformationTheory.LabelEntropy.Gibbs
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Topology.Algebra.Equicontinuity

/-!
# Examples of equilibrium states

In the namespace `TauCeti.Examples.EquilibriumState`:

* `isEquilibriumState_infinitePi`: on the one-sided full shift over a finite alphabet, the
  Bernoulli measure whose letter `a` has mass proportional to `exp (f a)` is an equilibrium state of
  the potential `x ↦ f (x 0)`. In particular the uniform Bernoulli measure has maximal entropy
  (`isMeasureOfMaximalEntropy_infinitePi`).
* `isMeasureOfMaximalEntropy_add_left_iff`: for a left translation of a compact metrizable group
  every invariant probability has maximal entropy. A translation with several invariant
  probabilities, such as the identity of a nontrivial group, therefore has several measures of
  maximal entropy.
-/

public section

open Dynamics MeasureTheory Set
open scoped Topology Uniformity

namespace TauCeti.Examples.EquilibriumState

section FullShift

variable {α : Type*} [Fintype α] [Nonempty α] [UniformSpace α] [DiscreteUniformity α]
  [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Gibbs' formula for equilibrium states on the full shift.** The Bernoulli measure whose letter
`a` has mass `exp (f a) / ∑ b, exp (f b)` is an equilibrium state of the potential
`x ↦ f (x 0)`. -/
theorem isEquilibriumState_infinitePi (f : α → ℝ) (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) :
    IsEquilibriumState (SymbolicDynamics.FullShift.shift (1 : ℕ)) (fun x : ℕ → α ↦ f (x 0))
      (⟨Measure.infinitePi fun _ : ℕ ↦ p, inferInstance⟩ : ProbabilityMeasure (ℕ → α)) := by
  have hint : ∫ x : ℕ → α, f (x 0) ∂Measure.infinitePi (fun _ : ℕ ↦ p) = ∫ a, f a ∂p := by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ p) (φ := Function.eval 0)
      (measurable_pi_apply 0).aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h
    exact h.symm
  refine .of_mem_invariantProbabilities (mem_invariantProbabilities.2 ?_) ?_
  · rw [Probability.fullShift_shift_one_eq_shift]
    exact (Measure.ergodic_shift_infinitePi_const p).toMeasurePreserving
  · rw [ProbabilityMeasure.coe_mk, topologicalPressure_shift_nat_comp_eval_zero,
      Probability.fullShift_shift_one_eq_shift, measureEntropy_bernoulliShift,
      countablePartitionEntropy_eq_ofReal_labelEntropy, EReal.coe_ennreal_ofReal,
      max_eq_left (labelEntropy_nonneg _), hint, ← EReal.coe_add,
      labelEntropy_add_integral_of_measureReal_singleton_eq hp Function.injective_id]

/-- The uniform Bernoulli measure on the one-sided full shift has maximal entropy. -/
theorem isMeasureOfMaximalEntropy_infinitePi (p : Measure α) [IsProbabilityMeasure p]
    (hp : ∀ a, p.real {a} = (Fintype.card α : ℝ)⁻¹) :
    IsMeasureOfMaximalEntropy (SymbolicDynamics.FullShift.shift (1 : ℕ))
      (⟨Measure.infinitePi fun _ : ℕ ↦ p, inferInstance⟩ : ProbabilityMeasure (ℕ → α)) :=
  isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero.2
    (isEquilibriumState_infinitePi (fun _ ↦ 0) p fun a ↦ by simp [hp])

end FullShift

variable {G : Type*} [AddGroup G] [UniformSpace G] [IsLeftUniformAddGroup G]

/-- For a left translation of a compact metrizable group, every invariant probability is a
measure of maximal entropy. -/
theorem isMeasureOfMaximalEntropy_add_left_iff [CompactSpace G]
    [TopologicalSpace.PseudoMetrizableSpace G] [MeasurableSpace G] [BorelSpace G] (g : G)
    {ν : ProbabilityMeasure G} :
    IsMeasureOfMaximalEntropy (g + ·) ν ↔ ν ∈ invariantProbabilities (g + ·) := by
  refine ⟨fun h ↦ h.mem_invariantProbabilities, fun h ↦ .of_mem_invariantProbabilities h ?_⟩
  have he := uniformEquicontinuous_iterate_add_left g
  rw [measureEntropy_eq_zero_of_uniformEquicontinuous (mem_invariantProbabilities.1 h) he,
    coverEntropy_eq_zero_of_uniformEquicontinuous he isCompact_univ.totallyBounded univ_nonempty,
    EReal.coe_ennreal_zero]

end TauCeti.Examples.EquilibriumState
