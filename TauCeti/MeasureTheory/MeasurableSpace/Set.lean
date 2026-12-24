/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# Events determined by the part of a set in a finite set

The σ-algebra on `Set ι` is the product σ-algebra of the membership indicators. An event about a
set `s` that only depends on `s ∩ F`, for a finite set `F`, is a function of finitely many of these
indicators, so it is measurable (`Set.Finite.measurableSet_setOf_of_forall_inter_iff`). This is the
`Set ι` form of `DependsOn.measurable`, and it needs no countability of `ι`.

## Main results

* `Set.Finite.measurableSet_setOf_of_forall_inter_iff`: for a finite set `F`, an event `P` with
  `P (s ∩ F) ↔ P s` for every `s` is measurable.
-/

public section

/-- An event that depends only on the part of a set in a finite set `F` is measurable. -/
theorem Set.Finite.measurableSet_setOf_of_forall_inter_iff {ι : Type*} {F : Set ι}
    (hF : F.Finite) {P : Set ι → Prop} (hP : ∀ s, P (s ∩ F) ↔ P s) :
    MeasurableSet {s : Set ι | P s} := by
  have hdep : DependsOn (fun x : ι → Prop ↦ P {i | x i}) F := by
    intro x y hxy
    have hxyF : {i | x i} ∩ F = {i | y i} ∩ F :=
      Set.ext fun i ↦ and_congr_left fun hi ↦ by simp only [Set.mem_ofPred_eq, hxy i hi]
    calc P {i | x i} = P ({i | x i} ∩ F) := propext (hP _).symm
      _ = P ({i | y i} ∩ F) := by rw [hxyF]
      _ = P {i | y i} := propext (hP _)
  exact measurableSet_setOfPred.2 <|
    (hdep.measurable hF).comp MeasurableEquiv.setOfPred.symm.measurable
