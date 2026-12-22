/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurable sets of strictly increasing families

Strictly increasing families indexed by a countable preorder, such as finite tuples or
sequences, form a measurable set, as do those whose entries all lie in a given measurable
set. It suffices that the pairs `(a, b)` with `a < b` form a measurable set. This holds for a
preorder whose order is closed for a second-countable topology, as for the real numbers. These sets
describe ordered regions in products.
-/

public section

open Set

namespace TauCeti

variable {ι α : Type*} [Preorder ι] [Countable ι] [Preorder α] [MeasurableSpace α]

/-- Strictly increasing families indexed by a countable preorder form a measurable set, as soon as
the pairs `(a, b)` of values with `a < b` do. -/
theorem measurableSet_setOf_strictMono_of_measurableSet_lt
    (hlt : MeasurableSet {p : α × α | p.1 < p.2}) : MeasurableSet {x : ι → α | StrictMono x} := by
  have h (i j : ι) : MeasurableSet {x : ι → α | x i < x j} := by
    simpa only [preimage_ofPred_eq] using
      hlt.preimage ((measurable_pi_apply (X := fun _ ↦ α) i).prodMk (measurable_pi_apply j))
  simp only [StrictMono, ofPred_forall]
  exact .iInter fun i => .iInter fun j => .iInter fun _ => h i j

variable [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
  [OpensMeasurableSpace α]

/-- Strictly increasing families indexed by a countable preorder form a measurable set. -/
theorem measurableSet_setOf_strictMono :
    MeasurableSet {x : ι → α | StrictMono x} := by
  refine measurableSet_setOf_strictMono_of_measurableSet_lt ?_
  -- `a < b` holds on the closed set `a ≤ b` minus the closed set `b ≤ a`.
  simp only [lt_iff_le_not_ge, ofPred_and, ← compl_ofPred]
  exact (isClosed_le continuous_fst continuous_snd).measurableSet.inter
    (isClosed_le continuous_snd continuous_fst).measurableSet.compl

/-- Strictly increasing families with every entry in a measurable set `s` form a measurable
set. -/
theorem measurableSet_setOf_strictMono_and_forall_mem {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {y : ι → α | StrictMono y ∧ ∀ i, y i ∈ s} := by
  simp only [ofPred_and, ofPred_forall]
  exact measurableSet_setOf_strictMono.inter (.iInter fun i => measurable_pi_apply i hs)

end TauCeti
