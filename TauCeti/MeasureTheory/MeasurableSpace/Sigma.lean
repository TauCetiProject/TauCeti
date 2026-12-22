/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable dependent sums

The σ-algebra on a dependent sum is the final σ-algebra of the summand inclusions.
Sets and functions are measurable precisely when their restrictions to each summand are.
These characterizations allow measurable tuples of varying lengths to be treated together.
-/

public section

namespace TauCeti

variable {ι β : Type*} {X : ι → Type*}

/-- A set in a dependent sum is measurable exactly when its intersection with each summand is
measurable, expressed by preimages of the inclusions. -/
theorem measurableSet_sigma_iff [∀ i, MeasurableSpace (X i)] {s : Set (Σ i, X i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  simp only [MeasurableSpace.measurableSet_iInf,
    MeasurableSpace.map_def]

/-- A dependent sum of discrete measurable spaces is discrete. -/
instance _root_.Sigma.instDiscreteMeasurableSpace [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)] : DiscreteMeasurableSpace (Σ i, X i) :=
  ⟨fun _ ↦ measurableSet_sigma_iff.mpr fun _ ↦ .of_discrete⟩

/-- The inclusion of a summand into a dependent sum is measurable. -/
@[fun_prop]
theorem measurable_sigmaMk [∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (Sigma.mk i : X i → Σ i, X i) :=
  fun _ hs => measurableSet_sigma_iff.mp hs i

/-- A function out of a dependent sum is measurable exactly when its restrictions to the
summands are measurable. -/
theorem measurable_sigma_iff [∀ i, MeasurableSpace (X i)] [MeasurableSpace β]
    {f : (Σ i, X i) → β} : Measurable f ↔ ∀ i, Measurable (fun x => f ⟨i, x⟩) :=
  ⟨fun hf i => hf.comp (measurable_sigmaMk i),
    fun hf _ hs => measurableSet_sigma_iff.mpr fun i => hf i hs⟩

end TauCeti
