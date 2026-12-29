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

Consequently a map `Φ` between complete lattices that commutes with the suprema of the running
suprema along increasing sequences of times also commutes with the supremum of all running suprema:
`Φ (⨆ t, f t) = ⨆ T, Φ (⨆ t ≤ T, f t)` (`TauCeti.map_iSup_eq_iSup_map_biSup_le`). For a norm of
functions with values in `[0, ∞]`, the hypothesis is monotone convergence for sequences.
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

/-- Let `f` be a family with values in a complete lattice, indexed by a nonempty directed order
whose filter `atTop` is countably generated. If a map `Φ` into a complete lattice commutes with the
supremum of the running suprema `⨆ t ≤ u n, f t` along every increasing sequence `u`, then `Φ` of
the supremum over all indices is the supremum over `T` of `Φ (⨆ t ≤ T, f t)`. -/
theorem map_iSup_eq_iSup_map_biSup_le {ι β γ : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated] [CompleteLattice β]
    [CompleteLattice γ] {f : ι → β} {Φ : β → γ}
    (hΦ : ∀ u : ℕ → ι, Monotone u → Φ (⨆ n, ⨆ t ≤ u n, f t) = ⨆ n, Φ (⨆ t ≤ u n, f t)) :
    Φ (⨆ t, f t) = ⨆ T, Φ (⨆ t ≤ T, f t) := by
  -- For `S ≤ T`, the hypothesis along the sequence `S, T, T, …` compares the values at `S` and `T`.
  have hmono : Monotone fun T ↦ Φ (⨆ t ≤ T, f t) := fun S T hST ↦ by
    let u : ℕ → ι := fun n ↦ n.casesOn S fun _ ↦ T
    have hu : Monotone u := monotone_nat_of_le_succ <| by rintro (_ | _); exacts [hST, le_rfl]
    have hsup : ⨆ n, ⨆ t ≤ u n, f t = ⨆ t ≤ T, f t :=
      le_antisymm (iSup_le fun n ↦ biSup_mono fun _ ht ↦ ht.trans <| hu n.le_succ)
        (le_iSup (fun n ↦ ⨆ t ≤ u n, f t) 1)
    exact (le_iSup (fun n ↦ Φ (⨆ t ≤ u n, f t)) 0).trans_eq ((hΦ u hu).symm.trans (congrArg Φ hsup))
  obtain ⟨u, hu_mono, hu, h⟩ := exists_seq_iSup_eq_iSup_biSup_le f
  rw [h, hΦ u hu_mono]
  exact hmono.iSup_comp_tendsto_atTop hu

end TauCeti
