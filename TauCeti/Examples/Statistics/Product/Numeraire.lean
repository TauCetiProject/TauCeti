/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Bernoulli.LikelihoodRatio
public import TauCeti.Statistics.EValue.Product
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Examples.Statistics.EValue
import TauCeti.Statistics.EValue.Bernoulli

/-!
# Examples of numeraires for independent observations

For the null hypothesis `{Ber (1/4)}` and the alternative `Ber (1/2)` on `Bool`, the numeraire is
the likelihood ratio `TauCeti.bernoulliLikelihoodRatio`, with value `2` at `true` and `2 / 3` at
`false`. For two independent observations, the numeraire is the product of the likelihood ratios,
with value `4` at `(true, true)`, and for `n` observations it is `2 ^ n` when they are all `true`.

Without a restriction on the masses of the null hypotheses, the theorem on products of numeraires
can fail. In the last example, one of the null hypotheses has infinite mass, and the function `0`
satisfies the conditions for it.
-/

public section

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace TauCeti.ProductNumeraireExamples

open Examples.EValue

/-- The bound on ratios for the likelihood ratio, for the null `{Ber (1/4)}` and the alternative
`Ber (1/2)`. With `TauCeti.isEVar_bernoulliLikelihoodRatio`, which shows that it is an e-variable,
this says that the likelihood ratio is the numeraire. -/
theorem lintegral_div_bernoulliLikelihoodRatio_half_quarter_le {Z : Bool → ℝ≥0∞}
    (hZ : ∫⁻ b, Z b ∂Ber(true, false, quarter) ≤ 1) :
    ∫⁻ b, Z b / bernoulliLikelihoodRatio half quarter b ∂Ber(true, false, half) ≤
      Ber(true, false, half) {b | bernoulliLikelihoodRatio half quarter b ≠ 0 ∧
        bernoulliLikelihoodRatio half quarter b ≠ ∞} := by
  have h_univ : {b | bernoulliLikelihoodRatio half quarter b ≠ 0 ∧
      bernoulliLikelihoodRatio half quarter b ≠ ∞} = univ := by
    ext b
    cases b
    · simp [bernoulliLikelihoodRatio_half_quarter_false, -bernoulliLikelihoodRatio_false]
    · simp [bernoulliLikelihoodRatio_half_quarter_true, -bernoulliLikelihoodRatio_true]
  rw [h_univ, measure_univ]
  exact (lintegral_div_bernoulliLikelihoodRatio_le half quarter Z).trans hZ

/-- For two independent observations, the numeraire is the product of the likelihood ratios. Its
value at `(true, true)` is `4`. -/
example :
    let ratio : Bool → ℝ≥0∞ := bernoulliLikelihoodRatio half quarter
    ratio true * ratio true = 4 ∧
      ∫⁻ z, ratio z.1 * ratio z.2 ∂(Ber(true, false, quarter).prod Ber(true, false, quarter)) ≤ 1 ∧
      ∀ Z : Bool × Bool → ℝ≥0∞,
        ∫⁻ z, Z z ∂(Ber(true, false, quarter).prod Ber(true, false, quarter)) ≤ 1 →
          ∫⁻ z, Z z / (ratio z.1 * ratio z.2) ∂(Ber(true, false, half).prod Ber(true, false, half))
            ≤ Ber(true, false, half).prod Ber(true, false, half)
              {z | ratio z.1 * ratio z.2 ≠ 0 ∧ ratio z.1 * ratio z.2 ≠ ∞} := by
  intro ratio
  refine ⟨?_, ?_, fun Z hZ ↦ ?_⟩
  · simp only [ratio, bernoulliLikelihoodRatio_half_quarter_true]
    norm_num
  · exact lintegral_prod_mul_le_one (S := {Ber(true, false, quarter)})
      (T := {Ber(true, false, quarter)})
      (fun _ hμ ↦ (isEVar_bernoulliLikelihoodRatio half quarter).lintegral_le_one hμ)
      (fun _ hμ ↦ (isEVar_bernoulliLikelihoodRatio half quarter).lintegral_le_one hμ) _ rfl _ rfl
  · exact lintegral_div_mul_le_measure_prod (S := {Ber(true, false, quarter)})
      (T := {Ber(true, false, quarter)}) (by simp) (by simp)
      (measurable_of_finite _) (measurable_of_finite _)
      (fun W _ hW ↦ lintegral_div_bernoulliLikelihoodRatio_half_quarter_le (hW _ rfl))
      (fun W _ hW ↦ lintegral_div_bernoulliLikelihoodRatio_half_quarter_le (hW _ rfl))
      (measurable_of_finite _) (by simpa using hZ)

/-- For `n` independent observations, the product of the likelihood ratios has value `2 ^ n` if all
the observations are `true`, and it satisfies the bound on ratios of a numeraire. That it is an
e-variable is `TauCeti.lintegral_pi_prod_le_one`, applied to
`TauCeti.isEVar_bernoulliLikelihoodRatio`. -/
example (n : ℕ) :
    let ratio : Bool → ℝ≥0∞ := bernoulliLikelihoodRatio half quarter
    ∏ _i : Fin n, ratio true = 2 ^ n ∧
      ∀ Z : (Fin n → Bool) → ℝ≥0∞,
        ∫⁻ x, Z x ∂(Measure.pi fun _ ↦ Ber(true, false, quarter)) ≤ 1 →
          ∫⁻ x, Z x / ∏ i, ratio (x i) ∂(Measure.pi fun _ ↦ Ber(true, false, half)) ≤
            Measure.pi (fun _ ↦ Ber(true, false, half))
              {x : Fin n → Bool | ∏ i, ratio (x i) ≠ 0 ∧ ∏ i, ratio (x i) ≠ ∞} := by
  intro ratio
  refine ⟨by simp [ratio, bernoulliLikelihoodRatio_half_quarter_true,
    -bernoulliLikelihoodRatio_true], fun Z hZ ↦ ?_⟩
  refine lintegral_div_prod_le_measure_pi (X := fun _ ↦ ratio)
    (S := fun _ ↦ {Ber(true, false, quarter)}) (by simp) (fun _ ↦ measurable_of_finite ratio)
    (fun _ W _ hW ↦ lintegral_div_bernoulliLikelihoodRatio_half_quarter_le (hW _ rfl))
    (measurable_of_finite Z) fun μ hμ ↦ ?_
  obtain rfl : μ = fun _ ↦ Ber(true, false, quarter) := funext hμ
  exact hZ

/-- The hypothesis on the masses cannot be removed in `TauCeti.lintegral_div_mul_le_measure_prod`.
For the null `{∞ • δ}` on a point, the only e-variable is `0`, which satisfies the condition on
ratios. For the empty null, `∞` satisfies it. Their product is `0`, while every function is an
e-variable for the products of the two nulls, since there are none. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let S : Set (Measure Unit) := {(∞ : ℝ≥0∞) • Measure.dirac ()}
    let T : Set (Measure Unit) := ∅
    let X : Unit → ℝ≥0∞ := fun _ ↦ 0
    let Y : Unit → ℝ≥0∞ := fun _ ↦ ∞
    (∀ Z : Unit → ℝ≥0∞, (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) →
        ∫⁻ x, Z x / X x ∂P ≤ P {x | X x ≠ 0 ∧ X x ≠ ∞}) ∧
      (∀ Z : Unit → ℝ≥0∞, (∀ ν ∈ T, ∫⁻ y, Z y ∂ν ≤ 1) →
        ∫⁻ y, Z y / Y y ∂P ≤ P {y | Y y ≠ 0 ∧ Y y ≠ ∞}) ∧
      ∃ Z : Unit × Unit → ℝ≥0∞, (∀ μ ∈ S, ∀ ν ∈ T, ∫⁻ z, Z z ∂(μ.prod ν) ≤ 1) ∧
        ¬ ∫⁻ z, Z z / (X z.1 * Y z.2) ∂(P.prod P) ≤
          P.prod P {z | X z.1 * Y z.2 ≠ 0 ∧ X z.1 * Y z.2 ≠ ∞} := by
  intro P S T X Y
  refine ⟨fun Z hZ ↦ ?_, fun Z _ ↦ by simp [Y], fun _ ↦ 1, by simp [T], by simp [X, Y, P]⟩
  have h : Z () = 0 := by
    by_contra h0
    simpa [lintegral_smul_measure, ENNReal.top_mul h0] using hZ _ rfl
  simp [P, X, h]

end TauCeti.ProductNumeraireExamples
