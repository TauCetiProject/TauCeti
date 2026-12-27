/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Supernatural
import Mathlib.Data.Fintype.Order

/-!
# Finite divisors of directed suprema of supernatural numbers

A finite divisor of a directed least common multiple already divides one term. This lets us
detect divisibility of local degrees in infinite extensions at a single finite level.
-/

public section

namespace TauCeti.Supernatural

/-- A natural supernatural number divides a nonempty directed supremum exactly when it
divides one of the terms. -/
theorem IsNatural.le_iSup_iff {n : Supernatural} (hn : n.IsNatural)
    {ι : Type*} [Nonempty ι] {f : ι → Supernatural} (hf : Directed (· ≤ ·) f) :
    n ≤ ⨆ i, f i ↔ ∃ i, n ≤ f i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ le_iSup_of_le i hi⟩
  obtain ⟨hs, hfin⟩ := isNatural_iff.mp hn
  have : Finite n.support := hs
  have hex (p : n.support) : ∃ i, n p ≤ f i p := by
    have hp := le_iff.mp h p
    rw [iSup_apply] at hp
    rcases hp.eq_or_lt with he | hl
    · obtain ⟨i, hi⟩ := ENat.exists_eq_iSup_of_lt_top
        (he ▸ lt_top_iff_ne_top.mpr (hfin p) : (⨆ i, f i p) < ⊤)
      exact ⟨i, (he.trans hi.symm).le⟩
    · exact (lt_iSup_iff.mp hl).imp fun _ hi ↦ hi.le
  choose i hi using hex
  obtain ⟨j, hj⟩ := hf.finite_le i
  refine ⟨j, le_iff.mpr fun p ↦ ?_⟩
  by_cases hp : p ∈ n.support
  · exact (hi ⟨p, hp⟩).trans (le_iff.mp (hj ⟨p, hp⟩) p)
  · simp only [mem_support, not_ne_iff] at hp
    simp [hp]

end TauCeti.Supernatural
