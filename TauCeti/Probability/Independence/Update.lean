/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Freezing one of a family of independent random variables

If the random variables `X i` are independent, then each `X i` is independent of the vector
obtained from `X` by replacing its coordinate `i` by a constant. This is the independence used when
a function of independent coordinates is expanded in one coordinate at a time. The family with one
variable replaced by a constant is itself independent. The index type need not be finite.

## Main results

* `ProbabilityTheory.iIndepFun.indepFun_update`: `X i` is independent of the vector with its
  coordinate `i` replaced by a constant.
* `ProbabilityTheory.iIndepFun.update_const`: replacing one variable of an independent family by a
  constant preserves independence of the family.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- One of a family of independent random variables is independent of the vector in which its
coordinate has been replaced by a constant. -/
theorem iIndepFun.indepFun_update {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i}
    (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P) (i : ι) (c : α i) :
    IndepFun (X i) (fun ω ↦ Function.update (fun j ↦ X j ω) i c) P := by
  refine ((hX.indepFun_compl_singleton hm i).symm.comp measurable_id
    (ψ := fun y j ↦ if hj : j = i then hj ▸ c else y ⟨j, hj⟩)
    (measurable_pi_iff.2 fun j ↦ ?_)).congr .rfl (.of_forall fun ω ↦ funext fun j ↦ ?_)
  · by_cases hj : j = i
    · simp only [hj, dite_true]
      exact measurable_const
    · simp only [hj, dite_false]
      exact measurable_pi_apply _
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- Replacing one variable of an independent family by a constant preserves independence of the
family. -/
theorem iIndepFun.update_const {Ω ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i}
    (hX : iIndepFun X P) (i : ι) (c : α i) :
    iIndepFun (Function.update X i fun _ ↦ c) P := by
  convert hX.comp (Function.update (fun _ x ↦ x) i fun _ ↦ c)
    ((Function.forall_update_iff _ fun _ g ↦ Measurable g).2
      ⟨measurable_const, fun _ _ ↦ measurable_id⟩) using 2 with j
  exact (Function.apply_update (fun j (g : α j → α j) ↦ g ∘ X j) (fun _ x ↦ x) i
    (fun _ ↦ c) j).symm

end ProbabilityTheory
