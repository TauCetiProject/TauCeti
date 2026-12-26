/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy
import TauCeti.MeasureTheory.Measure.Real

/-!
# Mutual information of finite labels

For a measure `μ` on `Ω` and labels `X : Ω → A`, `Y : Ω → B` into finite types, the mutual
information is the real number

`finiteMutualInformation μ X Y = H(X) + H(Y) - H((X, Y))`,

where `H` is `TauCeti.labelEntropy` and `(X, Y)` is the joint label `ω ↦ (X ω, Y ω)`. Logarithms
are natural. It is the amount by which observing `Y` lowers the entropy of `X`, and it vanishes
exactly when the labels are independent. Evaluated on the joint law of the input and the output of
a channel, it is the quantity whose supremum over the input laws is the capacity of the channel.

The definition and the formulas that rewrite it make sense for a finite measure of any mass. The
inequality `0 ≤ I(X, Y)` needs a probability (or zero) measure: under a measure of mass `c > 1` two
constant labels have mutual information `negMulLog c < 0`.

## Main definitions

* `TauCeti.finiteMutualInformation μ X Y`: the mutual information of the labels `X` and `Y`.

## Main results

* `TauCeti.finiteMutualInformation_comm`: symmetry, for every measure.
* `TauCeti.finiteMutualInformation_eq_labelEntropy_sub_condLabelEntropy`:
  `I(X, Y) = H(X) - H(X | Y)`, under a finite measure.
* `TauCeti.finiteMutualInformation_eq_sum_mul_log`: `I(X, Y)` is the sum over the cells of
  `p_ab * log (p_ab / (P_a * Q_b))`, under a finite measure.
* `TauCeti.finiteMutualInformation_nonneg` and
  `TauCeti.finiteMutualInformation_eq_zero_iff_indepFun`: under a probability (or zero) measure the
  mutual information is nonnegative, and it is zero exactly for independent labels.
* `TauCeti.finiteMutualInformation_le_labelEntropy_left` and
  `TauCeti.finiteMutualInformation_le_labelEntropy_right`: `I(X, Y)` is at most `H(X)` and at most
  `H(Y)`.

## References

* T. Tao, The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations, Forum Math. Pi 4 (2016), arXiv:1509.05422, §3, (3.1)–(3.5) and Remark 3.1.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Cambridge University Press, 2025, Chapter 3.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {Ω A B C D : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype A] [Fintype B]

/-- The mutual information, in natural units, of two labels `X : Ω → A` and `Y : Ω → B` into
finite types under the measure `μ`: the gap `H(X) + H(Y) - H((X, Y))` between the sum of the
entropies of the labels and the entropy of the joint label. -/
noncomputable def finiteMutualInformation (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) : ℝ :=
  labelEntropy μ X + labelEntropy μ Y - labelEntropy μ (fun ω ↦ (X ω, Y ω))

theorem finiteMutualInformation_def (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) :
    finiteMutualInformation μ X Y =
      labelEntropy μ X + labelEntropy μ Y - labelEntropy μ (fun ω ↦ (X ω, Y ω)) :=
  (rfl)

/-- Mutual information is symmetric: `I(X, Y) = I(Y, X)`. -/
theorem finiteMutualInformation_comm (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) :
    finiteMutualInformation μ X Y = finiteMutualInformation μ Y X := by
  have h : labelEntropy μ (fun ω ↦ (Y ω, X ω)) = labelEntropy μ (fun ω ↦ (X ω, Y ω)) :=
    labelEntropy_comp_of_injective (fun ω ↦ (X ω, Y ω)) Prod.swap_injective
  rw [finiteMutualInformation_def, finiteMutualInformation_def, h, add_comm (labelEntropy μ X)]

/-- Relabeling both labels by injections does not change their mutual information. In particular,
enlarging the alphabets by values that the labels do not take leaves it unchanged. -/
theorem finiteMutualInformation_comp_of_injective [Fintype C] [Fintype D] (X : Ω → A) (Y : Ω → B)
    {e : A → C} {f : B → D} (he : Function.Injective e) (hf : Function.Injective f) :
    finiteMutualInformation μ (e ∘ X) (f ∘ Y) = finiteMutualInformation μ X Y := by
  have h : labelEntropy μ (fun ω ↦ ((e ∘ X) ω, (f ∘ Y) ω)) = labelEntropy μ (fun ω ↦ (X ω, Y ω)) :=
    labelEntropy_comp_of_injective (fun ω ↦ (X ω, Y ω)) (he.prodMap hf)
  rw [finiteMutualInformation_def, finiteMutualInformation_def, h,
    labelEntropy_comp_of_injective X he, labelEntropy_comp_of_injective Y hf]

/-- The mutual information of a label with itself is its entropy: `I(X, X) = H(X)`. -/
@[simp]
theorem finiteMutualInformation_self (μ : Measure Ω) (X : Ω → A) :
    finiteMutualInformation μ X X = labelEntropy μ X := by
  simp [finiteMutualInformation_def]

/-- Under the zero measure every mutual information is zero. -/
@[simp]
theorem finiteMutualInformation_zero_measure (X : Ω → A) (Y : Ω → B) :
    finiteMutualInformation (0 : Measure Ω) X Y = 0 := by
  simp [finiteMutualInformation_def]

/-- A constant label has mutual information zero with every label, under a probability measure
(or the zero measure). -/
@[simp]
theorem finiteMutualInformation_const_left [IsZeroOrProbabilityMeasure μ] (a₀ : A) (Y : Ω → B) :
    finiteMutualInformation μ (fun _ ↦ a₀) Y = 0 := by
  have h : labelEntropy μ (fun ω ↦ (a₀, Y ω)) = labelEntropy μ Y :=
    labelEntropy_comp_of_injective Y (Prod.mk_right_injective a₀)
  rw [finiteMutualInformation_def, h, labelEntropy_const, zero_add, sub_self]

/-- Every label has mutual information zero with a constant label, under a probability measure
(or the zero measure). -/
@[simp]
theorem finiteMutualInformation_const_right [IsZeroOrProbabilityMeasure μ] (X : Ω → A) (b₀ : B) :
    finiteMutualInformation μ X (fun _ ↦ b₀) = 0 := by
  rw [finiteMutualInformation_comm, finiteMutualInformation_const_left]

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- Under a finite measure, the mutual information is the decrease of the entropy of `X` when it is
conditioned on `Y`: `I(X, Y) = H(X) - H(X | Y)`, if `X` has measurable fibres. -/
theorem finiteMutualInformation_eq_labelEntropy_sub_condLabelEntropy {X : Ω → A}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (Y : Ω → B) :
    finiteMutualInformation μ X Y = labelEntropy μ X - condLabelEntropy μ X Y := by
  -- The discrete measurable space turns the fibre hypothesis into measurability for the chain rule.
  let : MeasurableSpace A := ⊤
  rw [finiteMutualInformation_def, labelEntropy_pair_eq_add (measurable_to_countable' hX) Y]
  ring

/-- Under a finite measure, the mutual information is at most the entropy of the first label, if
that label has measurable fibres. -/
theorem finiteMutualInformation_le_labelEntropy_left {X : Ω → A}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (Y : Ω → B) :
    finiteMutualInformation μ X Y ≤ labelEntropy μ X := by
  rw [finiteMutualInformation_eq_labelEntropy_sub_condLabelEntropy hX]
  exact sub_le_self _ (condLabelEntropy_nonneg μ X Y)

/-- Under a finite measure, the mutual information is at most the entropy of the second label, if
that label has measurable fibres. -/
theorem finiteMutualInformation_le_labelEntropy_right (X : Ω → A) {Y : Ω → B}
    (hY : ∀ b, MeasurableSet (Y ⁻¹' {b})) :
    finiteMutualInformation μ X Y ≤ labelEntropy μ Y := by
  rw [finiteMutualInformation_comm]
  exact finiteMutualInformation_le_labelEntropy_left hY X

/-- Under a finite measure, the mutual information of two labels with measurable fibres is the sum
over the cells of `p_ab * log (p_ab / (P_a * Q_b))`, where `p_ab`, `P_a`, `Q_b` are the masses of
`X ⁻¹' {a} ∩ Y ⁻¹' {b}`, `X ⁻¹' {a}` and `Y ⁻¹' {b}`. Cells of mass zero contribute zero. The total
mass of the measure plays no role. -/
theorem finiteMutualInformation_eq_sum_mul_log {X : Ω → A} {Y : Ω → B}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (hY : ∀ b, MeasurableSet (Y ⁻¹' {b})) :
    finiteMutualInformation μ X Y =
      ∑ a, ∑ b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) *
        log (μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) / (μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}))) := by
  have hrow (a : A) : ∑ b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = μ.real (X ⁻¹' {a}) := by
    simp only [Set.inter_comm (X ⁻¹' {a})]
    exact sum_measureReal_preimage_singleton_inter hY _
  -- Write `H(X)` as a sum over the cells, and compare with `H(X | Y)` cell by cell.
  have hHX : labelEntropy μ X =
      ∑ a, ∑ b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) * -log (μ.real (X ⁻¹' {a})) := by
    refine (labelEntropy_def μ X).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← Finset.sum_mul, hrow, negMulLog, neg_mul_comm]
  rw [finiteMutualInformation_eq_labelEntropy_sub_condLabelEntropy hX, hHX, condLabelEntropy_def]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases (measureReal_nonneg (μ := μ) (s := X ⁻¹' {a} ∩ Y ⁻¹' {b})).eq_or_lt with h | h
  · simp [← h]
  have hP := (h.trans_le (measureReal_mono Set.inter_subset_left)).ne'
  have hQ := (h.trans_le (measureReal_mono Set.inter_subset_right)).ne'
  rw [log_div hQ h.ne', log_div h.ne' (mul_ne_zero hP hQ), log_mul hP hQ]
  ring

end FiniteMeasure

section Probability

variable [IsZeroOrProbabilityMeasure μ]

/-- **Nonnegativity of mutual information.** Under a probability measure (or the zero measure),
labels with measurable fibres have `0 ≤ I(X, Y)`. -/
theorem finiteMutualInformation_nonneg {X : Ω → A} {Y : Ω → B}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (hY : ∀ b, MeasurableSet (Y ⁻¹' {b})) :
    0 ≤ finiteMutualInformation μ X Y := by
  rw [finiteMutualInformation_eq_labelEntropy_sub_condLabelEntropy hX, sub_nonneg]
  exact condLabelEntropy_le_labelEntropy X hY

/-- Under a probability measure (or the zero measure), measurable labels have mutual information
zero exactly when they are independent. -/
theorem finiteMutualInformation_eq_zero_iff_indepFun [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B] {X : Ω → A}
    {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y) :
    finiteMutualInformation μ X Y = 0 ↔ IndepFun X Y μ := by
  rw [← labelEntropy_pair_eq_add_iff_indepFun hX hY, finiteMutualInformation_def, sub_eq_zero,
    eq_comm]

end Probability

end TauCeti
