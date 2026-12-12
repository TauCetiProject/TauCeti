/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Levy
public import TauCeti.Probability.Independence.Sign

/-!
# Lévy's maximal inequalities

For a finite family of independent symmetric observations in a real seminormed Borel space
with measurable addition, each of two probabilities is at most twice the strict tail probability
of the full-sum norm: that some partial-sum norm exceeds the threshold, and that some increment
norm exceeds it.
The observations need only be almost everywhere measurable.

The partial-sum bound uses `TauCeti.ncard_exists_lt_norm_sum_Iic_le`. The increment bound uses
`TauCeti.ncard_exists_lt_norm_smul_le`, derived by reflecting a single summand.
Sign averaging transfers both counting bounds to the joint law.

See Ledoux and Talagrand, *Probability in Banach Spaces*, Proposition 2.3.
-/

public section

open MeasureTheory Measure ProbabilityTheory Finset

namespace TauCeti.Probability

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableAdd₂ E] {X : ι → Ω → E}

/-- Lévy's maximal inequality for partial sums of independent symmetric observations in a
real seminormed Borel space with measurable addition. The threshold may be any real number. -/
theorem measureReal_exists_lt_norm_sum_Iic_le {n : ℕ} {Y : Fin n → Ω → E}
    (hY : ∀ i, AEMeasurable (Y i) P) (hind : iIndepFun Y P)
    (hs : ∀ i, P.map (fun ω ↦ -Y i ω) = P.map (Y i)) (t : ℝ) :
    P.real {ω | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, Y j ω‖} ≤
      2 * P.real {ω | t < ‖∑ j, Y j ω‖} := by
  apply measureReal_le_of_ncard_smul_mem_le (c := 2) hY hind hs
    (A := {x | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, x j‖}) (B := {x | t < ‖∑ j, x j‖})
  · simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact fun x ↦ TauCeti.ncard_exists_lt_norm_sum_Iic_le x t

/-- Lévy's maximal inequality for the individual increments of an independent symmetric
family in a real seminormed Borel space with measurable addition. -/
theorem measureReal_exists_lt_norm_le_two_mul_measureReal_lt_norm_sum
    (hX : ∀ i, AEMeasurable (X i) P)
    (hind : iIndepFun X P) (hs : ∀ i, P.map (fun ω ↦ -X i ω) = P.map (X i)) (t : ℝ) :
    P.real {ω | ∃ i, t < ‖X i ω‖} ≤ 2 * P.real {ω | t < ‖∑ i, X i ω‖} := by
  apply measureReal_le_of_ncard_smul_mem_le (c := 2) hX hind hs (A := {x | ∃ i, t < ‖x i‖})
    (B := {x | t < ‖∑ i, x i‖})
  · simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    exact fun i ↦ measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact fun x ↦ TauCeti.ncard_exists_lt_norm_smul_le x t

/-- Both the probability that some partial-sum norm exceeds `t` and the probability that some
increment norm exceeds `t` are at most twice the probability that the full-sum norm exceeds `t`. -/
theorem levy {n : ℕ} {Y : Fin n → Ω → E} (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun Y P) (hs : ∀ i, P.map (fun ω ↦ -Y i ω) = P.map (Y i)) (t : ℝ) :
    (P.real {ω | ∃ k : Fin n, t < ‖∑ j ∈ Iic k, Y j ω‖} ≤
      2 * P.real {ω | t < ‖∑ j, Y j ω‖}) ∧
    (P.real {ω | ∃ i, t < ‖Y i ω‖} ≤ 2 * P.real {ω | t < ‖∑ i, Y i ω‖}) :=
  ⟨measureReal_exists_lt_norm_sum_Iic_le hY hind hs t,
    measureReal_exists_lt_norm_le_two_mul_measureReal_lt_norm_sum hY hind hs t⟩

end TauCeti.Probability
