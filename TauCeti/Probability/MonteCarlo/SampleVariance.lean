/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SampleMean
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.StrongLaw

/-!
# The sample variance: unbiasedness and strong consistency

The sample variance of a finite family `x : ι → K` in a field is
`s² = (r - 1)⁻¹ ∑ᵢ (x i - m)²`, where `r` is the number of samples and `m` is the sample mean
`TauCeti.finiteMean K x`. Through total inversion it is `0` for `r ≤ 1`. Over a field of
characteristic zero it equals `r / (r - 1)` times the mean of the squares less the square of the
mean.

For `r ≥ 2` real random variables that are square-integrable, pairwise independent, and have a
common mean and a common variance `v`, the sample variance has expectation `v`. For a pairwise
independent, identically distributed sequence, the sample mean of the first `R` terms converges
almost surely to the mean (Etemadi's strong law of large numbers, Mathlib's
`ProbabilityTheory.strong_law_ae`); if the sequence is square-integrable, the sample variance of
the first `R` terms converges almost surely to the variance. No assumption on the measure is
needed: pairwise independence of a variable that is not almost everywhere zero forces a
probability measure, and otherwise both sides vanish.

## Main definitions

* `TauCeti.sampleVariance`: the sample variance with divisor `r - 1`.

## Main statements

* `TauCeti.sampleVariance_eq_mul_finiteMean_sub`: `s² = r / (r - 1) (mean of x² - m²)`.
* `TauCeti.integral_sampleVariance`: unbiasedness of the sample variance.
* `TauCeti.tendsto_finiteMean_ae`: strong consistency of the sample mean.
* `TauCeti.tendsto_sampleVariance_ae`: strong consistency of the sample variance.

## References

* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  §III.1, (1.3), p. 69, and Exercise 1.1, p. 71.
* R. E. Caflisch, Monte Carlo and quasi-Monte Carlo methods, *Acta Numerica* 7 (1998), (2.5),
  p. 4.

The consistency proof is adapted from `NASC/MonteCarlo/Sampling.lean` (`sampleVariance`,
`ae_tendsto_sampleVariance`) of the project https://github.com/bjbraams/lean-NASC.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TauCeti

section Algebra

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The sample variance `(r - 1)⁻¹ ∑ᵢ (x i - m)²` of a finite family `x`, with `r` the number of
samples and `m = TauCeti.finiteMean K x` the sample mean. It is `0` for `r ≤ 1`. -/
noncomputable def sampleVariance (x : ι → K) : K :=
  ((Fintype.card ι : K) - 1)⁻¹ * ∑ i, (x i - finiteMean K x) ^ 2

/-- The defining formula of `TauCeti.sampleVariance`. -/
theorem sampleVariance_def (x : ι → K) :
    sampleVariance x = ((Fintype.card ι : K) - 1)⁻¹ * ∑ i, (x i - finiteMean K x) ^ 2 :=
  (rfl)

/-- The sample variance of at most one sample is `0`. -/
@[simp]
theorem sampleVariance_of_subsingleton [Subsingleton ι] (x : ι → K) : sampleVariance x = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Fintype.card_le_one_iff_subsingleton.2 ‹_›) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
    simp [sampleVariance_def]
  · simp [sampleVariance_def, h]

/-- A constant family has sample variance `0`. -/
@[simp]
theorem sampleVariance_const (c : K) : sampleVariance (fun _ : ι ↦ c) = 0 := by
  by_cases h : (Fintype.card ι : K) = 0
  · simp [sampleVariance_def, h]
  · simp [sampleVariance_def, finiteMean_eq_inv_smul_sum, h]

/-- The sample variance is nonnegative. -/
theorem sampleVariance_nonneg [LinearOrder K] [IsStrictOrderedRing K] (x : ι → K) :
    0 ≤ sampleVariance x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  refine mul_nonneg (inv_nonneg.2 (sub_nonneg.2 ?_)) (sum_nonneg fun i _ ↦ sq_nonneg _)
  exact_mod_cast Fintype.card_pos

variable [CharZero K]

/-- `r - 1` times the sample variance of `r` samples is the sum of the squared deviations from the
sample mean; for `r = 1` both sides are `0`. -/
theorem card_sub_one_mul_sampleVariance (x : ι → K) :
    ((Fintype.card ι : K) - 1) * sampleVariance x = ∑ i, (x i - finiteMean K x) ^ 2 := by
  by_cases h : Fintype.card ι = 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h.le
    obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    simp [Fintype.sum_subsingleton _ a, finiteMean_eq_inv_smul_sum, h]
  have h' : (Fintype.card ι : K) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  rw [sampleVariance_def, ← mul_assoc, mul_inv_cancel₀ h', one_mul]

/-- The sample variance of `r` samples is `r / (r - 1)` times the mean of the squares less the
square of the sample mean. -/
theorem sampleVariance_eq_mul_finiteMean_sub (x : ι → K) :
    sampleVariance x = (Fintype.card ι : K) / ((Fintype.card ι : K) - 1) *
      (finiteMean K (fun i ↦ x i ^ 2) - finiteMean K x ^ 2) := by
  have h := finiteMean_sub_mul_sub x x
  rw [sampleVariance_def, sum_eq_card_smul_finiteMean (R := K) fun i ↦ (x i - finiteMean K x) ^ 2,
    smul_eq_mul]
  simp only [sq, h]
  ring

end Algebra

section Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Unbiasedness of the sample variance.** For `r ≥ 2` real random variables that are
square-integrable, pairwise independent, and have a common mean `c` and a common variance `v`,
the sample variance has expectation `v`. -/
theorem integral_sampleVariance [Fintype ι] (hι : 2 ≤ Fintype.card ι) {Z : ι → Ω → ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 μ) (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) {c v : ℝ}
    (hmean : ∀ i, μ[Z i] = c) (hvar : ∀ i, Var[Z i; μ] = v) :
    ∫ ω, sampleVariance (Z · ω) ∂μ = v := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hι
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  by_cases h0 : ∀ i, ∀ᵐ ω ∂μ, Z i ω = 0
  · -- Every sample vanishes almost everywhere, and so do both sides.
    rw [← hvar a, variance_congr (h0 a)]
    refine (integral_eq_zero_of_ae ?_).trans (variance_zero μ).symm
    filter_upwards [ae_all_iff.2 h0] with ω hω
    simp [hω]
  -- Otherwise pairwise independence forces a probability measure.
  obtain ⟨i, hi⟩ := not_forall.1 h0
  obtain ⟨j, hji⟩ := exists_ne i
  have : IsProbabilityMeasure μ := (hZ i).isProbabilityMeasure_of_indepFun (Z i) (Z j)
    two_ne_zero ENNReal.ofNat_ne_top hi (hind hji.symm)
  have hsq (i : ι) : ∫ ω, (Z i ω - c) ^ 2 ∂μ = v := by
    rw [← hvar i, variance_eq_integral (hZ i).aemeasurable, hmean i]
  have hsum := integral_sum_sub_finiteMean_sq hZ hmean hind
  simp only [hsq, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hR : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hR' : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [sampleVariance_def]
  rw [integral_const_mul, hsum]
  field_simp

/-- **Strong consistency of the sample mean.** For a pairwise independent, identically
distributed sequence of integrable random vectors in a real Banach space, the sample mean of the
first `R` terms converges almost surely to the mean. This is Etemadi's strong law of large
numbers. -/
theorem tendsto_finiteMean_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (Z : ℕ → Ω → E)
    (hZ : Integrable (Z 0) μ) (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℕ ↦ finiteMean ℝ (fun r : Fin R ↦ Z r ω)) atTop (𝓝 μ[Z 0]) := by
  filter_upwards [strong_law_ae Z hZ hind hident] with ω hω
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range fun i ↦ Z i ω] using hω

/-- **Strong consistency of the sample variance.** For a pairwise independent, identically
distributed, square-integrable sequence of real random variables, the sample variance of the
first `R` terms converges almost surely to the variance. -/
theorem tendsto_sampleVariance_ae (Z : ℕ → Ω → ℝ) (hZ : MemLp (Z 0) 2 μ)
    (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℕ ↦ sampleVariance (fun r : Fin R ↦ Z r ω)) atTop
      (𝓝 Var[Z 0; μ]) := by
  by_cases h0 : ∀ᵐ ω ∂μ, Z 0 ω = 0
  · -- Every term vanishes almost everywhere, and so do both sides.
    have hall : ∀ᵐ ω ∂μ, ∀ i, Z i ω = 0 := ae_all_iff.2 fun i ↦
      (hident i).symm.ae_snd (p := fun x ↦ x = 0) (measurableSet_singleton 0) h0
    -- The zero function `0 : Ω → ℝ` of `variance_zero` is `fun _ ↦ 0` by definition.
    have hvar0 : Var[fun _ ↦ (0 : ℝ); μ] = 0 := variance_zero μ
    rw [variance_congr h0, hvar0]
    filter_upwards [hall] with ω hω
    simp [hω]
  -- Otherwise pairwise independence forces a probability measure.
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_of_indepFun (Z 0) (Z 1)
    two_ne_zero ENNReal.ofNat_ne_top h0 (hind zero_ne_one)
  have hmeas : Measurable fun x : ℝ ↦ x ^ 2 := measurable_id.pow_const 2
  have h1 := tendsto_finiteMean_ae Z (hZ.integrable one_le_two) hind hident
  have h2 := tendsto_finiteMean_ae (fun i ω ↦ Z i ω ^ 2) hZ.integrable_sq
    (fun i j hij ↦ (hind hij).comp hmeas hmeas) fun i ↦ (hident i).comp hmeas
  have hfactor : Tendsto (fun R : ℕ ↦ (R : ℝ) / ((R : ℝ) - 1)) atTop (𝓝 1) := by
    simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  filter_upwards [h1, h2] with ω hω1 hω2
  rw [variance_eq_sub hZ]
  simpa only [sampleVariance_eq_mul_finiteMean_sub, Fintype.card_fin, Pi.pow_apply, one_mul] using
    hfactor.mul (hω2.sub (hω1.pow 2))

end Probability

end TauCeti
