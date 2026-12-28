/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.VectorMeasure.Basic

/-!
# Equality of vector measures

Two vector measures which agree on every σ-algebra of a directed family are equal if the family
generates the σ-algebra. This is the form of Mathlib's
`MeasureTheory.VectorMeasure.ext_of_generateFrom` used for filtrations.

## Main results

* `MeasureTheory.VectorMeasure.ext_of_iSup_eq`: vector measures which agree on every σ-algebra of a
  nonempty directed generating family are equal.
-/

public section

open Set

namespace MeasureTheory.VectorMeasure

/-- Let `m i` be a nonempty directed family of σ-algebras whose supremum is the σ-algebra of `Ω`.
Two vector measures on `Ω` which agree on the `m i`-measurable sets for every `i` are equal. -/
theorem ext_of_iSup_eq {ι Ω M : Type*} [Nonempty ι] [AddCommGroup M] [TopologicalSpace M]
    [T2Space M] {mΩ : MeasurableSpace Ω} {m : ι → MeasurableSpace Ω} (hm : Directed (· ≤ ·) m)
    (hgen : ⨆ i, m i = mΩ) {v w : VectorMeasure Ω M}
    (h : ∀ i s, MeasurableSet[m i] s → v s = w s) : v = w := by
  refine ext_of_generateFrom (⋃ i, {s | MeasurableSet[m i] s}) (fun s hs ↦ ?_)
    (hgen.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet m).symm)
    (isPiSystem_iUnion_of_directed_le _ (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m i))
      hm) (h (Classical.arbitrary ι) univ .univ)
  obtain ⟨i, hi⟩ := mem_iUnion.1 hs
  exact h i s hi

end MeasureTheory.VectorMeasure
