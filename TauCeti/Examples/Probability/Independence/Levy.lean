/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Levy
public import Mathlib.Probability.UniformOn

/-!
# Sharpness of Lévy's maximal inequalities

For two independent fair signs, the first partial sum and each increment have norm one.
The terminal sum is nonzero only when the signs agree, with probability one half. Both
maximal inequalities at threshold zero therefore attain the factor two.
-/

public section

open MeasureTheory Measure ProbabilityTheory

namespace TauCeti.Examples

/-- Two fair signs exhibit the sharp factor two for both the increment and partial-sum bound. -/
theorem levy_two_fair_signs :
    let P := uniformOn (Set.univ : Set (Bool × Bool))
    let sign := fun b : Bool ↦ if b then (1 : ℝ) else -1
    P.real {ω | 0 < ‖sign ω.1‖ ∨ 0 < ‖sign ω.1 + sign ω.2‖} = 1 ∧
    P.real {ω | 0 < ‖sign ω.1‖ ∨ 0 < ‖sign ω.2‖} = 1 ∧
    P.real {ω | 0 < ‖sign ω.1 + sign ω.2‖} = 1 / 2 := by
  intro P sign
  have hn (b : Bool) : 0 < ‖sign b‖ := by cases b <;> norm_num [sign]
  have ha (g : Bool × Bool → Prop) : {ω : Bool × Bool | 0 < ‖sign ω.1‖ ∨ g ω} = Set.univ := by
    exact Set.eq_univ_of_forall (fun ω ↦ Or.inl (hn ω.1))
  rw [ha, ha, probReal_univ]
  simp only [true_and]
  let D : Finset (Bool × Bool) := {(true, true), (false, false)}
  have he : {ω : Bool × Bool | 0 < ‖sign ω.1 + sign ω.2‖} = (D : Set (Bool × Bool)) := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> norm_num [sign, D]
  rw [he, measureReal_def, uniformOn_univ, Measure.count_apply_finset]
  norm_num [D, Fintype.card_prod, ENNReal.toReal_div]

end TauCeti.Examples
