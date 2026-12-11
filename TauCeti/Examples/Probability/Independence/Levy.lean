/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Sharpness of Lévy's maximal inequalities

For two independent fair signs, the first partial sum and each increment have norm one.
The terminal sum is nonzero only when the signs agree, with probability one half. Both
maximal inequalities at threshold zero therefore attain the factor two. In the circle group,
two half-period increments show that both estimates can fail without the real vector-space
structure.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set

namespace TauCeti.Examples

/-- Two fair signs exhibit the sharp factor two for both the increment and partial-sum bound. -/
theorem measureReal_two_fair_signs_tails :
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
  rw [he, Finset.uniformOn_univ_real_finset D]
  norm_num [D, Fintype.card_prod]

/-- Two independent symmetric half-period increments violate both Lévy inequalities on the
circle group: the maximal events are certain and the terminal tail is empty. -/
theorem levy_halfPeriod_counterexample :
    let P := Measure.dirac ()
    let X : Fin 2 → Unit → AddCircle (1 : ℝ) := fun _ _ ↦ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (-X i) P P) ∧
      P.real {ω | 1 / 4 < ‖X 0 ω‖ ∨ 1 / 4 < ‖X 0 ω + X 1 ω‖} = 1 ∧
      P.real {ω | ∃ i, 1 / 4 < ‖X i ω‖} = 1 ∧
      P.real {ω | 1 / 4 < ‖X 0 ω + X 1 ω‖} = 0 := by
  intro P X
  let c : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hsum : c + c = 0 := by
    change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, AddCircle.coe_period]
  have hneg : -c = c := neg_eq_iff_add_eq_zero.mpr hsum
  have hn : (1 / 4 : ℝ) < ‖c‖ := by
    change (1 / 4 : ℝ) < ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖
    rw [AddCircle.norm_half_period_eq]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro I A _
    by_cases h : ∀ i ∈ I, c ∈ A i
    · have hpre (i) (hi : i ∈ I) : X i ⁻¹' A i = univ := eq_univ_of_forall fun _ ↦ h i hi
      have hAll : (⋂ i ∈ I, X i ⁻¹' A i) = univ := by
        exact eq_univ_of_forall fun u ↦ mem_iInter₂.mpr fun i hi ↦ h i hi
      rw [hAll, Finset.prod_congr rfl (fun i hi ↦ congrArg P (hpre i hi))]
      simp [P]
    · push Not at h
      obtain ⟨i, hi, hn⟩ := h
      have hempty : X i ⁻¹' A i = ∅ := by ext u; simpa [X, c] using hn
      have hAll : (⋂ j ∈ I, X j ⁻¹' A j) = ∅ := by
        apply eq_empty_of_subset_empty
        exact (iInter₂_subset i hi).trans hempty.le
      rw [hAll, measure_empty, Finset.prod_eq_zero hi (by rw [hempty, measure_empty])]
  · intro i
    have h : -X i = X i := funext fun _ ↦ hneg
    rw [h]
    exact IdentDistrib.refl measurable_const.aemeasurable
  · have h : {ω | 1 / 4 < ‖X 0 ω‖ ∨ 1 / 4 < ‖X 0 ω + X 1 ω‖} = univ :=
      eq_univ_of_forall fun _ ↦ Or.inl hn
    rw [h, probReal_univ]
  · have h : {ω | ∃ i, 1 / 4 < ‖X i ω‖} = univ := eq_univ_of_forall fun _ ↦ ⟨0, hn⟩
    rw [h, probReal_univ]
  · have h : {ω | 1 / 4 < ‖X 0 ω + X 1 ω‖} = ∅ := by
      change {_u : Unit | (1 / 4 : ℝ) < ‖c + c‖ } = ∅
      ext u
      norm_num [hsum]
    rw [h, measureReal_empty]

end TauCeti.Examples
