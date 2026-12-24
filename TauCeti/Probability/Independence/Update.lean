/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Freezing one of finitely many independent random variables

If finitely many random variables `X i` are independent, then each `X i` is independent of the
vector obtained from `X` by replacing its coordinate `i` by a constant. This is the independence
used when a function of independent coordinates is expanded in one coordinate at a time.

## Main result

* `ProbabilityTheory.iIndepFun.indepFun_update`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- One of finitely many independent random variables is independent of the vector in which its
coordinate has been replaced by a constant. -/
theorem iIndepFun.indepFun_update {Ω ι : Type*} [Finite ι] [DecidableEq ι] {α : ι → Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [∀ i, MeasurableSpace (α i)] {X : ∀ i, Ω → α i}
    (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P) (i : ι) (c : α i) :
    IndepFun (X i) (fun ω ↦ Function.update (fun j ↦ X j ω) i c) P := by
  cases nonempty_fintype ι
  have h := hX.indepFun_finset₀ {i} (Finset.univ.erase i) (by simp) hm
  refine (h.comp (φ := fun y ↦ y ⟨i, Finset.mem_singleton_self i⟩)
    (ψ := fun y j ↦ if hj : j = i then hj ▸ c else y ⟨j, by simp [hj]⟩) (measurable_pi_apply _)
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

end ProbabilityTheory
