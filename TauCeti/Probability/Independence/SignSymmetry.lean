/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Map
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Probability.Concentration.SubsetSelection

/-!
# Sign averaging for independent symmetric variables

For a measurable event in the product space, the expected number of sign choices producing that
event is the size of the sign cube times the event probability. Thus a pointwise comparison of
two sign counts transfers to a comparison of event probabilities with the same factor.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

variable {ι Ω E : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω}
  [AddGroup E] [MeasurableSpace E] [MeasurableConstSMul ℤ E] {X : ι → Ω → E}

/-- Count all sign choices that place a given independent symmetric family in a measurable event.
The expectation equals the number of signs times the probability of the unsigned event. -/
theorem integral_sign_count (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    Integrable (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) P ∧
    (∫ ω, ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) ∂P) =
      Nat.card (ι → ℤˣ) * P.real {ω | (fun i ↦ X i ω) ∈ s} := by
  classical
  let := Fintype.ofFinite ι
  have := hind.isProbabilityMeasure
  let A (ε : ι → ℤˣ) := {ω | (fun i ↦ ε i • X i ω) ∈ s}
  let B (ε : ι → ℤˣ) := toMeasurable P (A ε)
  have hB (ε : ι → ℤˣ) : B ε =ᵐ[P] A ε :=
    ((hind.identDistrib_sign_smul hX hs ε).aemeasurable_fst.nullMeasurableSet_preimage hm)
      |>.toMeasurable_ae_eq
  let S (ω : Ω) := univ.filter fun ε ↦ ω ∈ B ε
  have hS (ε : ι → ℤˣ) : MeasurableSet {ω | ε ∈ S ω} := by
    simpa only [S, mem_filter, mem_univ, true_and, Set.ofPred_mem_eq, B] using
      measurableSet_toMeasurable P (A ε)
  have he : (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) =ᵐ[P]
      fun ω ↦ ((univ.filter fun ε ↦ ε ∈ S ω).card : ℝ) := by
    filter_upwards [ae_all_iff.2 hB] with ω hω
    have H : {ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s} = (S ω : Set _) := by
      ext ε
      simpa [S, A] using (hω ε).symm
    simp [H]
  constructor
  · apply Integrable.congr _ he.symm
    simp only [Finset.natCast_card_filter]
    apply integrable_finsetSum _ fun ε _ ↦ ?_
    convert (integrable_const (μ := P) (1 : ℝ)).indicator (hS ε) using 1
    funext ω
    simp [Set.indicator_apply]
  rw [integral_congr_ae he, TauCeti.integral_card_filter_mem S univ (fun ε _ ↦ hS ε)]
  have heq (ε : ι → ℤˣ) : P.real {ω | ε ∈ S ω} = P.real {ω | (fun i ↦ X i ω) ∈ s} := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact congrArg ENNReal.toReal ((measure_congr (hB ε)).trans
      ((hind.identDistrib_sign_smul hX hs ε).measure_mem_eq hm))
  simp [heq, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- A pointwise sign-count inequality for two measurable events gives the corresponding
probability inequality for every finite independent symmetric family. -/
theorem measureReal_le_of_sign_count (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    {A B : Set (ι → E)} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℕ}
    (h : ∀ x : ι → E, {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ A}.ncard ≤
      c * {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ B}.ncard) :
    P.real {ω | (fun i ↦ X i ω) ∈ A} ≤ c * P.real {ω | (fun i ↦ X i ω) ∈ B} := by
  obtain ⟨hiA, heA⟩ := integral_sign_count hX hind hs A hA
  obtain ⟨hiB, heB⟩ := integral_sign_count hX hind hs B hB
  have hh := integral_mono hiA (hiB.const_mul (c : ℝ)) (fun ω ↦ by
    exact_mod_cast h (fun i ↦ X i ω))
  rw [heA, integral_const_mul, heB, mul_left_comm (c : ℝ)] at hh
  have hc : (0 : ℝ) < Nat.card (ι → ℤˣ) := by exact_mod_cast Nat.card_pos
  exact (mul_le_mul_iff_right₀ hc).mp hh

end TauCeti.Probability
