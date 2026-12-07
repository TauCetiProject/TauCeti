/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The vague topology on locally finite measures

The vague topology is the coarsest topology making integration against every compactly
supported continuous real function continuous. Unlike the weak topology of finite measures,
it accommodates measures of infinite total mass and permits mass to escape to infinity.

We construct this topology on `TauCeti.LocallyFiniteMeasure S`, characterize convergence and
continuity by test integrals, and prove that superposition is continuous. On locally compact
Hausdorff spaces where these measures are regular, the topology is Hausdorff. In particular,
this applies to locally compact Polish spaces with their Borel sigma-algebras.

The measurable structure remains the one inherited from measure evaluation. Identifying it
with the Borel sigma-algebra of the vague topology requires a separate argument.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, §4.1.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*,
  Vol. II, 2nd ed., Springer, 2008, §9.1.

The separation argument uses Mathlib's
`MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace TauCeti.LocallyFiniteMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- The vague topology: the topology induced by all compactly supported continuous real test
integrals. -/
instance : TopologicalSpace (LocallyFiniteMeasure S) :=
  TopologicalSpace.induced (fun μ : LocallyFiniteMeasure S ↦
    fun f : C_c(S, ℝ) ↦ ∫ x, f x ∂(μ : Measure S)) inferInstance

/-- Test integrals induce the vague topology. -/
theorem isInducing_integral :
    IsInducing (fun μ : LocallyFiniteMeasure S ↦
      fun f : C_c(S, ℝ) ↦ ∫ x, f x ∂(μ : Measure S)) :=
  .induced _

/-- Vague convergence is exactly convergence of every compactly supported continuous test
integral, for an arbitrary filter. -/
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → LocallyFiniteMeasure S} {μ : LocallyFiniteMeasure S} :
    Tendsto μs l (𝓝 μ) ↔ ∀ f : C_c(S, ℝ),
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure S)) l
        (𝓝 (∫ x, f x ∂(μ : Measure S))) := by
  rw [isInducing_integral.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

/-- A family is vaguely continuous exactly when each test integral is continuous. -/
theorem continuous_iff_forall_continuous_integral {Y : Type*} [TopologicalSpace Y]
    {N : Y → LocallyFiniteMeasure S} :
    Continuous N ↔ ∀ f : C_c(S, ℝ),
      Continuous (fun y ↦ ∫ x, f x ∂(N y : Measure S)) := by
  rw [isInducing_integral.continuous_iff, continuous_pi_iff]
  rfl

/-- Integration against a compactly supported continuous real test is vaguely continuous. -/
@[fun_prop]
theorem continuous_integral (f : C_c(S, ℝ)) :
    Continuous (fun μ : LocallyFiniteMeasure S ↦ ∫ x, f x ∂(μ : Measure S)) :=
  continuous_iff_forall_continuous_integral.1 continuous_id f

section Superposition

variable [OpensMeasurableSpace S]

/-- Superposition is jointly continuous for the vague topology. -/
instance : ContinuousAdd (LocallyFiniteMeasure S) where
  continuous_add := continuous_iff_forall_continuous_integral.2 fun f ↦ by
    simp only [toMeasure_add, integral_add_measure f.integrable f.integrable]
    exact ((continuous_integral f).comp continuous_fst).add
      ((continuous_integral f).comp continuous_snd)

end Superposition

section Separation

variable [T2Space S] [LocallyCompactSpace S] [BorelSpace S]
  [∀ μ : LocallyFiniteMeasure S, (μ : Measure S).Regular]

/-- Regular locally finite measures embed into the product of their test integrals. -/
theorem isEmbedding_integral :
    IsEmbedding (fun μ : LocallyFiniteMeasure S ↦
      fun f : C_c(S, ℝ) ↦ ∫ x, f x ∂(μ : Measure S)) := by
  refine ⟨isInducing_integral, fun μ ν h ↦ ext ?_⟩
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ congrFun h f

/-- The vague topology is Hausdorff when compactly supported tests distinguish the underlying
regular measures. -/
instance : T2Space (LocallyFiniteMeasure S) := isEmbedding_integral.t2Space

end Separation

end TauCeti.LocallyFiniteMeasure
