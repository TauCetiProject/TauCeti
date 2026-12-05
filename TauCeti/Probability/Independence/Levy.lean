/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Normed.Module.RademacherSum.Levy

/-!
# Lévy's maximal inequalities

For independent symmetric observations in a real normed space, the probability that a partial
sum or an individual increment exceeds a given norm threshold is at most twice the terminal
probability. Every fixed coordinatewise change of signs preserves the joint law. Averaging the
deterministic sign-cube reflection inequalities therefore gives the result for general laws.

See Ledoux and Talagrand, *Probability in Banach Spaces*, Proposition 2.3.
-/

public section

open MeasureTheory Measure ProbabilityTheory Finset

namespace TauCeti.Probability

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {X : ι → Ω → E}

omit [Fintype ι] [NormedSpace ℝ E] [SecondCountableTopology E] in
private theorem map_sign_smul_eq [Finite ι] (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i)) (ε : ι → ℤˣ) :
    P.map (fun ω i ↦ ε i • X i ω) = P.map (fun ω i ↦ X i ω) := by
  let := Fintype.ofFinite ι
  have hm (i : ι) : Measurable (fun x : E ↦ ε i • x) := by
    rcases Int.units_eq_one_or (ε i) with e | e
    · simpa only [e, one_smul] using (measurable_id' (α := E))
    · simpa [e, Units.smul_def] using (measurable_neg : Measurable fun x : E ↦ -x)
  have hi := hind.comp (fun i (x : E) ↦ ε i • x) hm
  have hmap := hi.map_fun_eq_pi_map (fun i ↦ ((hm i).comp (hX i)).aemeasurable)
  simp only [Function.comp_apply] at hmap
  rw [hmap,
    hind.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
  congr 1
  funext i
  rcases Int.units_eq_one_or (ε i) with e | e
  · simp [e, Function.comp_def]
  · simpa [e, Units.smul_def, Function.comp_def] using hs i

omit [Fintype ι] [NormedSpace ℝ E] [SecondCountableTopology E] in
private theorem integral_sign_count [Finite ι] [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    (s : Set (ι → E)) (hm : MeasurableSet s) :
    Integrable (fun ω ↦ ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ)) P ∧
    (∫ ω, ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) ∂P) =
      Nat.card (ι → ℤˣ) * P.real {ω | (fun i ↦ X i ω) ∈ s} := by
  classical
  let := Fintype.ofFinite ι
  let A (ε : ι → ℤˣ) := {ω | (fun i ↦ ε i • X i ω) ∈ s}
  have hsign (ε : ι → ℤˣ) : Measurable (fun ω i ↦ ε i • X i ω) := by
    apply measurable_pi_iff.mpr fun i ↦ ?_
    rcases Int.units_eq_one_or (ε i) with e | e
    · simpa [e, Units.smul_def] using hX i
    · simpa [e, Units.smul_def] using hX i
  have hA (ε : ι → ℤˣ) : MeasurableSet (A ε) := hm.preimage (hsign ε)
  have he (ω : Ω) : ({ε : ι → ℤˣ | (fun i ↦ ε i • X i ω) ∈ s}.ncard : ℝ) =
      ∑ ε : ι → ℤˣ, (A ε).indicator (1 : Ω → ℝ) ω := by
    simp [A, Set.indicator_apply, Finset.sum_boole, Set.ncard_eq_toFinset_card' ]
  simp_rw [he]
  constructor
  · exact integrable_finsetSum _ (fun ε _ ↦ (integrable_const 1).indicator (hA ε))
  rw [integral_finsetSum univ (f := fun ε ↦ (A ε).indicator (1 : Ω → ℝ))
    (fun ε _ ↦ (integrable_const 1).indicator (hA ε))]
  simp_rw [integral_indicator_one (hA _)]
  have heq (ε : ι → ℤˣ) : P.real (A ε) = P.real {ω | (fun i ↦ X i ω) ∈ s} := by
    have H := congrArg (fun m : Measure (ι → E) ↦ (m s).toReal) (map_sign_smul_eq hX hind hs ε)
    simpa only [Measure.map_apply (hsign ε) hm,
      Measure.map_apply (measurable_pi_iff.mpr hX) hm, measureReal_def, A, Set.preimage] using H
  simp [heq, nsmul_eq_mul, Nat.card_eq_fintype_card]

omit [Fintype ι] [NormedSpace ℝ E] [SecondCountableTopology E] in
private theorem measureReal_le_of_sign_count [Finite ι] [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i))
    {A B : Set (ι → E)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ x : ι → E, {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ A}.ncard ≤
      2 * {ε : ι → ℤˣ | (fun i ↦ ε i • x i) ∈ B}.ncard) :
    P.real {ω | (fun i ↦ X i ω) ∈ A} ≤ 2 * P.real {ω | (fun i ↦ X i ω) ∈ B} := by
  obtain ⟨hiA, heA⟩ := integral_sign_count hX hind hs A hA
  obtain ⟨hiB, heB⟩ := integral_sign_count hX hind hs B hB
  have hh := integral_mono hiA (hiB.const_mul 2) (fun ω ↦ by
    exact_mod_cast h (fun i ↦ X i ω))
  rw [heA, integral_const_mul, heB] at hh
  have hc : (0 : ℝ) < Nat.card (ι → ℤˣ) := by exact_mod_cast Nat.card_pos
  exact (mul_le_mul_iff_right₀ hc).mp (by linarith only [hh])

/-- Lévy's maximal inequality for partial sums of independent symmetric observations in a
real normed space. The threshold may be any real number. -/
private theorem measureReal_exists_lt_norm_partialSum_le {n : ℕ} {Y : Fin n → Ω → E}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hs : ∀ i, P.map (fun ω ↦ -Y i ω) = P.map (Y i)) (t : ℝ) :
    P.real {ω | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, Y j ω‖} ≤
      2 * P.real {ω | t < ‖∑ j, Y j ω‖} := by
  have := hind.isProbabilityMeasure
  apply measureReal_le_of_sign_count hY hind hs
    (A := {x | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, x j‖}) (B := {x | t < ‖∑ j, x j‖})
  · simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  · exact measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  · exact fun x ↦ TauCeti.ncard_exists_lt_norm_sum_Iic_le x t

/-- Lévy's maximal inequality for the individual increments of an independent symmetric
family in a real normed space, in terms of its terminal sum. -/
theorem measureReal_exists_lt_norm_le_terminalSum (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i)) (t : ℝ) :
    P.real {ω | ∃ i, t < ‖X i ω‖} ≤ 2 * P.real {ω | t < ‖∑ i, X i ω‖} := by
  have := hind.isProbabilityMeasure
  apply measureReal_le_of_sign_count hX hind hs (A := {x | ∃ i, t < ‖x i‖})
    (B := {x | t < ‖∑ i, x i‖})
  · simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    exact fun i ↦ measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  · exact measurableSet_lt measurable_const (Continuous.measurable (by fun_prop))
  · exact fun x ↦ TauCeti.ncard_exists_lt_norm_sign_smul_le x t

/-- Both Lévy inequalities: the maximum of the partial sums and the maximum of the individual
increments each have upper tail bounded by twice that of the terminal sum. -/
theorem levy {n : ℕ} {Y : Fin n → Ω → E} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y P) (hs : ∀ i, P.map (fun ω ↦ -Y i ω) = P.map (Y i)) (t : ℝ) :
    (P.real {ω | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, Y j ω‖} ≤
      2 * P.real {ω | t < ‖∑ j, Y j ω‖}) ∧
    (P.real {ω | ∃ i, t < ‖Y i ω‖} ≤ 2 * P.real {ω | t < ‖∑ i, Y i ω‖}) :=
  ⟨measureReal_exists_lt_norm_partialSum_le hY hind hs t,
    measureReal_exists_lt_norm_le_terminalSum hY hind hs t⟩

end TauCeti.Probability
