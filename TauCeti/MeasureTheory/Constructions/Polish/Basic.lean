/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Sigma
public import TauCeti.MeasureTheory.MeasurableSpace.Option
import TauCeti.MeasureTheory.Constructions.BorelSpace.Sum

/-!
# Standard Borel constructions

A countable disjoint union of standard Borel spaces is standard Borel, and so are the sum of two
standard Borel spaces and the type of optional values in a standard Borel space. Standard Borel
structure also transports along measurable equivalences. These constructions let measurable
descriptions of finite objects supply standard Borel structure on their original carriers.
-/

public section

variable {ι α β : Type*} {X : ι → Type*}

/-- A countable disjoint union of standard Borel spaces is standard Borel. -/
instance StandardBorelSpace.sigma [Countable ι] [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] : StandardBorelSpace (Σ i, X i) := by
  let := fun i => upgradeStandardBorel (X i)
  infer_instance

/-- Standard Borel structure transports along a measurable equivalence. -/
theorem MeasurableEquiv.standardBorelSpace [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let := upgradeStandardBorel β
  let : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have : PolishSpace α := e.toEquiv.polishSpace_induced
  have : BorelSpace α := e.measurableEmbedding.borelSpace ⟨rfl⟩
  infer_instance

/-- The sum of two standard Borel spaces is standard Borel. -/
instance StandardBorelSpace.sum [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [StandardBorelSpace β] : StandardBorelSpace (α ⊕ β) := by
  let := upgradeStandardBorel α
  let := upgradeStandardBorel β
  infer_instance

/-- The optional values in a standard Borel space form a standard Borel space. -/
instance StandardBorelSpace.option [MeasurableSpace α] [StandardBorelSpace α] :
    StandardBorelSpace (Option α) :=
  MeasurableEquiv.standardBorelSpace Option.measurableEquivSum
