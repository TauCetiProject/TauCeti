/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.FiniteMean

/-!
# The sample variance of a finite family

The sample variance of a finite family `x : ι → K` in a field is
`s² = (r - 1)⁻¹ ∑ᵢ (x i - m)²`, where `r` is the number of samples and `m` is the sample mean
`TauCeti.finiteMean K x`. Through total inversion it is `0` for `r ≤ 1`. Over a field of
characteristic zero it equals `r / (r - 1)` times the mean of the squares less the square of the
mean.

## Main declarations

* `TauCeti.sampleVariance`: the sample variance with divisor `r - 1`.
* `TauCeti.sampleVariance_nonneg`: nonnegativity over an ordered field.
* `TauCeti.card_sub_one_mul_sampleVariance`: the sum of the squared deviations from the mean.
* `TauCeti.sampleVariance_eq_mul_finiteMean_sub`: `s² = r / (r - 1) (mean of x² - m²)`.

Unbiasedness and strong consistency are proved in `TauCeti.Probability.Moments.Sample.Variance`.

## References

* S. Asmussen and P. W. Glynn, *Stochastic Simulation: Algorithms and Analysis*, Springer, 2007,
  §III.1, (1.3), p. 69, and Exercise 1.1, p. 71.

The definition follows `NASC/MonteCarlo/Sampling.lean` (`sampleVariance`) of the project
https://github.com/bjbraams/lean-NASC.
-/

public section

open Finset

namespace TauCeti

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


end TauCeti
