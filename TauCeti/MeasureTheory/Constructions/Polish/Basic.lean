/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Constructions.BorelSpace.Sigma

/-!
# Standard Borel constructions

A countable disjoint union of standard Borel spaces is standard Borel. Standard Borel structure
also transports along measurable equivalences. These constructions let measurable descriptions
of finite objects supply standard Borel structure on their original carriers.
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
