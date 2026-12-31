/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration

/-!
# The σ-algebras of finitely many coordinates generate the product σ-algebra

Mathlib's `MeasureTheory.Filtration.piFinset` sends a finite set `s` of indices to the σ-algebra on
`Π i, X i` of the events that depend only on the coordinates in `s`. If the finite sets `s n` cover
the index set, these σ-algebras generate the product σ-algebra. This is the hypothesis under which
martingale convergence along finitely many coordinates identifies the limit.

## Main results

* `MeasureTheory.Filtration.iSup_piFinset_eq_pi`: `⨆ n, piFinset (s n) = MeasurableSpace.pi`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `Statlib/ForMathlib/Probability/Process/Filtration.lean` by Rémy Degenne, declaration
`iSup_piFinset_eq_pi`.
-/

public section

namespace MeasureTheory.Filtration

/-- The σ-algebras of events depending only on the coordinates in `s n`, for a family of finite sets
`s n` covering the index set, generate the product σ-algebra. -/
theorem iSup_piFinset_eq_pi {ι κ : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {s : κ → Finset ι} (hs : ∀ i, ∃ n, i ∈ s n) :
    ⨆ n, piFinset (X := X) (s n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n ↦ piFinset.le (s n)) (iSup_le fun i ↦ ?_)
  obtain ⟨n, hn⟩ := hs i
  -- The evaluation at `i` is the evaluation at `⟨i, hn⟩` of the restriction to `s n`.
  exact le_iSup_of_le n
    ((measurable_pi_apply (⟨i, hn⟩ : s n)).comp (comap_measurable (s n).restrict)).comap_le

end MeasureTheory.Filtration
