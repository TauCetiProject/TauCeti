/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.CompleteLattice

/-!
# Suprema along `atTop` in complete lattices

In a nonempty directed order whose filter `atTop` is countably generated, the supremum of a family
with values in a complete lattice is the supremum of its running suprema `⨆ t ≤ T, f t` along one
increasing sequence of times `T` (`TauCeti.exists_seq_iSup_eq_iSup_biSup_le`). This reduces the
supremum over a possibly uncountable index, such as `ℝ≥0`, to a countable one.
-/

public section

open Filter

namespace TauCeti

/-- In a nonempty directed order whose filter `atTop` is countably generated, the supremum over all
indices of a family with values in a complete lattice is the supremum of its running suprema along
one increasing sequence tending to `atTop`. -/
theorem exists_seq_iSup_eq_iSup_biSup_le {ι β : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] [CompleteLattice β]
    (f : ι → β) :
    ∃ u : ℕ → ι, Monotone u ∧ Tendsto u atTop atTop ∧ ⨆ t, f t = ⨆ n, ⨆ t ≤ u n, f t := by
  obtain ⟨u, hu_mono, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine ⟨u, hu_mono, hu, ?_⟩
  have hmono : Monotone fun T ↦ ⨆ t ≤ T, f t := fun _ _ h ↦ biSup_mono fun _ ht ↦ ht.trans h
  rw [hmono.iSup_comp_tendsto_atTop hu, biSup_le_eq_iSup]

end TauCeti
