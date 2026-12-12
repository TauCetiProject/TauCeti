/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import TauCeti.Probability.Concentration.SubsetSelection

/-!
# Sign averaging for independent symmetric variables

A countable independent family with symmetric marginal laws keeps its joint law under any
fixed coordinatewise sign change. For a finite family and a measurable event
 in the product space, the expected number of sign choices producing that
event is the size of the sign cube times the event probability. Thus a pointwise comparison of
two sign counts transfers to a comparison of event probabilities with the same factor.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A countable independent family with symmetric marginal laws has the same joint law after
any deterministic choice of coordinatewise signs. -/
theorem iIndepFun.identDistrib_sign_smul {ι E : Type*} [Countable ι] [AddGroup E]
    [MeasurableSpace E] [MeasurableConstSMul ℤ E] {X : ι → Ω → E} (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hs : ∀ i, μ.map (fun ω ↦ -X i ω) = μ.map (X i))
    (ε : ι → ℤˣ) : IdentDistrib (fun ω i ↦ ε i • X i ω) (fun ω i ↦ X i ω) μ μ := by
  let F (i : ι) (x : E) := ε i • x
  have hm (i : ι) : Measurable (F i) := measurable_const_smul (ε i : ℤ)
  refine IdentDistrib.pi (X := fun i ↦ F i ∘ X i) (Y := X) (fun i ↦ ?_) (hind.comp F hm) hind
  refine ⟨(hm i).comp_aemeasurable (hX i), hX i, ?_⟩
  rcases Int.units_eq_one_or (ε i) with hi | hi
  · simp [F, Function.comp_def, hi]
  · simpa [F, Function.comp_def, hi, Units.smul_def] using hs i

end ProbabilityTheory

namespace TauCeti.Probability

variable {ι Ω E : Type*} [Finite ι] [MeasurableSpace Ω] {P : Measure Ω}
  [AddGroup E] [MeasurableSpace E] [MeasurableConstSMul ℤ E] {X : ι → Ω → E}

private theorem ncard_smul_mem_aux (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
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

/-- The number of sign choices sending the family into a measurable event is integrable. -/
theorem integrable_ncard_smul_mem (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    Integrable (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) P :=
  (ncard_smul_mem_aux hX hind hs s hm).1

/-- The expected number of admissible signs is the sign cube size times the event probability. -/
theorem integral_ncard_smul_mem_eq (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    (∫ ω, ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) ∂P) =
      Nat.card (ι → ℤˣ) * P.real {ω | (fun i ↦ X i ω) ∈ s} :=
  (ncard_smul_mem_aux hX hind hs s hm).2

/-- A pointwise sign-count inequality for two measurable events gives the corresponding
probability inequality for every finite independent symmetric family. -/
theorem measureReal_le_of_ncard_smul_mem_le (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    {A B : Set (ι → E)} (hA : MeasurableSet A) (hB : MeasurableSet B) {c : ℕ}
    (h : ∀ x : ι → E, {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ A}.ncard ≤
      c * {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ B}.ncard) :
    P.real {ω | (fun i ↦ X i ω) ∈ A} ≤ c * P.real {ω | (fun i ↦ X i ω) ∈ B} := by
  have hh := integral_mono (integrable_ncard_smul_mem hX hind hs A hA)
    ((integrable_ncard_smul_mem hX hind hs B hB).const_mul (c : ℝ)) (fun ω ↦ by
    exact_mod_cast h (fun i ↦ X i ω))
  rw [integral_ncard_smul_mem_eq hX hind hs A hA, integral_const_mul,
    integral_ncard_smul_mem_eq hX hind hs B hB, mul_left_comm (c : ℝ)] at hh
  have hc : (0 : ℝ) < Nat.card (ι → ℤˣ) := by exact_mod_cast Nat.card_pos
  exact (mul_le_mul_iff_right₀ hc).mp hh

end TauCeti.Probability
