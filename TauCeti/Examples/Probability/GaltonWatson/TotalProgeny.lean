/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.CatalanProgeny
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.GaltonWatson.Duality

/-!
# Examples: the total progeny and the dual of explicit offspring laws

Worked values of Dwass's formula `k P(T = k) = ν^{*k} {k - 1}` for the total progeny `T` of a
Galton–Watson process, and of the duality principle.

* The offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`: `P(T = k)` is `1/4`, `1/16`, `3/64` and `7/256` for
  `k = 1, 2, 3, 4`. The extinction probability is `1/2`, and conditioned to die out the process has
  offspring law `½ δ₀ + ¼ δ₁ + ¼ δ₂`.
* Binomial offspring: `k P(T = k)` is a binomial mass.
* The offspring law `δ₁`: the process never dies out and `T = ⊤`.
* Geometric offspring and binary splitting: the total progeny with geometric offspring in terms of
  binomial coefficients, and its agreement with the number of childless individuals of binary
  splitting.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorems 3.7 and 3.13.
-/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory TauCeti.Probability unitInterval
open scoped ENNReal

namespace TauCeti.Examples.TotalProgeny

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-! ### The offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂` -/

/-- The supercritical offspring law `¼ δ₀ + ¼ δ₁ + ½ δ₂`. -/
noncomputable def ternary : Measure ℕ :=
  (4⁻¹ : ℝ≥0∞) • dirac 0 + (4⁻¹ : ℝ≥0∞) • dirac 1 + (2⁻¹ : ℝ≥0∞) • dirac 2

/-- The law `½ δ₀ + ¼ δ₁ + ¼ δ₂`, the dual of `ternary`. -/
noncomputable def ternaryDual : Measure ℕ :=
  (2⁻¹ : ℝ≥0∞) • dirac 0 + (4⁻¹ : ℝ≥0∞) • dirac 1 + (4⁻¹ : ℝ≥0∞) • dirac 2

private theorem quarter_add_quarter : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ENNReal.mul_inv_cancel_left (by simp) (by simp)]

instance : IsProbabilityMeasure ternary :=
  ⟨by simp [ternary, quarter_add_quarter, ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure ternaryDual :=
  ⟨by simp [ternaryDual, add_assoc, quarter_add_quarter, ENNReal.inv_two_add_inv_two]⟩

/-- The masses of `ternary`, multiplied by `4`. -/
private def weight : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _ => 0

/-- The masses of the `n`-th convolution power of `ternary`, multiplied by `4 ^ n`: the
coefficients of `(1 + X + 2 X ^ 2) ^ n`. -/
private def powWeight : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | n + 1, m => ∑ j ∈ Finset.range (m + 1), powWeight n j * weight (m - j)

private theorem ternary_singleton (k : ℕ) : ternary {k} = weight k * 4⁻¹ := by
  have h : (2⁻¹ : ℝ≥0∞) = 2 * 4⁻¹ := by rw [two_mul, quarter_add_quarter]
  match k with
  | 0 | 1 | 2 => simp [ternary, weight, h]
  | k + 3 => simp [ternary, weight]

private theorem ternary_convolutionPower_singleton (n m : ℕ) :
    ternary.convolutionPower n {m} = powWeight n m * 4⁻¹ ^ n := by
  induction n generalizing m with
  | zero =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [powWeight]
    · simp [powWeight, hm, hm.symm]
  | succ n ih =>
    simp only [convolutionPower_succ, conv_apply_singleton_nat, ih, ternary_singleton, powWeight,
      Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, pow_succ]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem measure_totalProgeny_ternary (h : IsGaltonWatson ternary Z μ) {k c : ℕ}
    (hk : 1 ≤ k) (hc : powWeight k (k - 1) = k * c) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = k} = c * 4⁻¹ ^ k := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine (ENNReal.mul_right_inj hk0 (ENNReal.natCast_ne_top k)).1 ?_
  rw [h.natCast_mul_measure_totalProgeny_eq hk, ternary_convolutionPower_singleton, hc,
    Nat.cast_mul, mul_assoc]

/-- `P(T = 1) = 1/4`: the first individual has no children. -/
example (h : IsGaltonWatson ternary Z μ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = (1 : ℕ)} = 4⁻¹ := by
  simpa using measure_totalProgeny_ternary h (k := 1) (c := 1) le_rfl (by decide)

/-- `P(T = 2) = 1/16`. -/
example (h : IsGaltonWatson ternary Z μ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = (2 : ℕ)} = 4⁻¹ ^ 2 := by
  simpa using measure_totalProgeny_ternary h (k := 2) (c := 1) (by norm_num) (by decide)

/-- `P(T = 3) = 3/64`. -/
example (h : IsGaltonWatson ternary Z μ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = (3 : ℕ)} = 3 * 4⁻¹ ^ 3 :=
  measure_totalProgeny_ternary h (k := 3) (c := 3) (by norm_num) (by decide)

/-- `P(T = 4) = 7/256`. -/
example (h : IsGaltonWatson ternary Z μ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = (4 : ℕ)} = 7 * 4⁻¹ ^ 4 :=
  measure_totalProgeny_ternary h (k := 4) (c := 7) (by norm_num) (by decide)

/-- The extinction probability of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `1/2`. -/
theorem extinctionProb_ternary : ternary.extinctionProb = 1 / 2 := by
  have hint (s : ℝ) (c : ℝ≥0∞) (hc : c ≠ ∞) (k : ℕ) :
      Integrable (fun n : ℕ ↦ s ^ id n) (c • dirac k) :=
    (integrable_dirac (by simp)).smul_measure hc
  have hpgf (s : ℝ) : pgf id ternary s = 1 / 4 + 1 / 4 * s + 1 / 2 * s ^ 2 := by
    rw [pgf_def, ternary, integral_add_measure ((hint s _ (by simp) 0).add_measure
      (hint s _ (by simp) 1)) (hint s _ (by simp) 2),
      integral_add_measure (hint s _ (by simp) 0) (hint s _ (by simp) 1)]
    simp
  refine (eq_extinctionProb_of_pgf_eq_self ?_ (by norm_num) (by norm_num) ?_).symm
  · simp [ternary_singleton, weight]
  · rw [hpgf]
    norm_num

/-- **The dual of `¼ δ₀ + ¼ δ₁ + ½ δ₂` is `½ δ₀ + ¼ δ₁ + ¼ δ₂`.** The factor `q ^ (k - 1)` is
`2`, `1` and `1/2` at `k = 0, 1, 2`. -/
theorem cond_extinct_ternary (h : IsGaltonWatson ternary Z μ) :
    IsGaltonWatson ternaryDual Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  refine h.cond_extinct (by norm_num [extinctionProb_ternary]) fun k ↦ ?_
  rw [extinctionProb_ternary]
  match k with
  | 0 | 1 | 2 => norm_num [measureReal_def, ternary, ternaryDual]
  | k + 3 => simp [measureReal_def, ternary, ternaryDual]

/-! ### Other offspring laws -/

/-- With `Bin(m, p)` offspring, `k P(T = k)` is the mass of `k - 1` under `Bin(k m, p)`. -/
example {m : ℕ} {p : I} (h : IsGaltonWatson (binomial m p) Z μ) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ≥0∞) * μ {ω | totalProgeny (fun n ↦ Z n ω) = k} =
      ENNReal.ofReal ((k * m).choose (k - 1) * (p : ℝ) ^ (k - 1) *
        (1 - p) ^ (k * m - (k - 1))) := by
  rw [h.natCast_mul_measure_totalProgeny_eq hk, binomial_convolutionPower, binomial_singleton]

/-- If every individual has exactly one child, the total progeny is infinite. -/
example (h : IsGaltonWatson (dirac 1) Z μ) :
    μ.real {ω | totalProgeny (fun n ↦ Z n ω) = ⊤} = 1 := by
  rw [h.measureReal_totalProgeny_eq_top, extinctionProb_dirac_one, sub_zero]

/-- With geometric offspring `ν {k} = (1 - r) r ^ k`,
`P(T = k) = (1 / k) C(2 k - 2, k - 1) (1 - r) ^ k r ^ (k - 1)`. -/
example {r : I} (hr : r ≠ 1) (h : IsGaltonWatson (geometricMeasure (σ r)) Z μ) {k : ℕ}
    (hk : 1 ≤ k) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = k} =
      ENNReal.ofReal (1 / k * (2 * k - 2).choose (k - 1) * (1 - r) ^ k * (r : ℝ) ^ (k - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [h.measure_totalProgeny_eq_of_geometricMeasure (by simpa using hr),
    show 2 * (j + 1) - 2 = 2 * j by omega, Nat.add_sub_cancel, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom]
  congr 1
  push_cast [coe_symm_eq]
  field_simp
  ring

/-- The total progeny is `j + 1` with geometric offspring of success probability `1 - a` as often
as it is `2 j + 1`, with `j + 1` childless individuals, for binary splitting with probability
`a`. -/
example {Ω' : Type*} [MeasurableSpace Ω'] {Z' : ℕ → Ω' → ℕ} {μ' : Measure Ω'} {a : I}
    (ha : a ≠ 1) (h : IsGaltonWatson (geometricMeasure (σ a)) Z μ)
    (h' : IsGaltonWatson (bernoulliMeasure 2 0 a) Z' μ') (j : ℕ) :
    μ {ω | totalProgeny (fun n ↦ Z n ω) = (j + 1 : ℕ)} =
      μ' {ω | totalProgeny (fun n ↦ Z' n ω) = (2 * j + 1 : ℕ)} := by
  rw [h.measure_totalProgeny_eq_of_geometricMeasure (by simpa using ha),
    h'.measure_totalProgeny_eq_of_bernoulliMeasure_two_zero, coe_symm_eq, sub_sub_cancel,
    mul_right_comm]

end TauCeti.Examples.TotalProgeny
