/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixQuotient

/-!
# Reconstruction of integrated matrix character expansions

For a theta expansion several frames can have the same Gram matrix. Grouping terms by
frequency recovers the integrated function pointwise from its Fourier coefficients.
In particular, vanishing tests the sum of the integrals on each fibre.
-/

public section

open MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K m n : Type*} [Field K] [NumberField K] [Fintype m] [Fintype n]
  [MeasurableSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  [BorelSpace (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n)]
  (μ : Measure (Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n))
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
  {ι X : Type*} [Countable ι] [MeasurableSpace X] {ν : Measure X}

/-- The Fourier series of an integrated absolutely summable character expansion converges
to the expansion at every point of the adelic matrix quotient. -/
theorem hasSum_adeleMatrixQuotientChar_mul_fourierCoeff
    (T : ι → Matrix n m K) (k : ι → X → ℂ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν)
    (M : Matrix m n 𝔸[K] ⧸ principalMatrixSubgroup K m n) :
    HasSum (fun B : Matrix n m K ↦ (adeleMatrixQuotientChar B M : ℂ) *
      ∫ N, (adeleMatrixQuotientChar B N : ℂ)⁻¹ *
        (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) N : ℂ) * k i x ∂ν) ∂μ)
      (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) := by
  let f := fun i x ↦ (adeleMatrixQuotientChar (T i) M : ℂ) * k i x
  have hf : ∀ i, Integrable (f i) ν := fun i ↦ (hk i).const_mul _
  have hnorm : Summable fun i ↦ ∫ x, ‖f i x‖ ∂ν := by simpa [f] using hs
  have hsum : Summable fun i ↦ ∫ x, f i x ∂ν :=
    (hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_integral_le_integral_norm _)).of_norm
  rw [← integral_tsum_of_summable_integral_norm hf hnorm]
  convert hsum.hasSum.tsum_fiberwise T using 1
  funext B
  rw [integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul T B k hk hs, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  change _ = ∫ x, (adeleMatrixQuotientChar (T i.val) M : ℂ) * k i.val x ∂ν
  rw [show T i.val = B from i.property, integral_const_mul]

include μ in
/-- An integrated expansion vanishes identically exactly when the integrated terms cancel
on each frequency fibre, including the singular fibres of a Gram expansion. -/
theorem integral_tsum_adeleMatrixQuotientChar_mul_eq_zero_iff
    (T : ι → Matrix n m K) (k : ι → X → ℂ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    (∀ M, (∫ x, ∑' i, (adeleMatrixQuotientChar (T i) M : ℂ) * k i x ∂ν) = 0) ↔
      ∀ B, (∑' i : ↑({i | T i = B} : Set ι), ∫ x, k i x ∂ν) = 0 := by
  constructor
  · intro h B
    rw [← integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul (μ := μ) T B k hk hs]
    simp [h]
  · intro h M
    have H := hasSum_adeleMatrixQuotientChar_mul_fourierCoeff μ T k hk hs M
    simp_rw [integral_inv_mul_integral_tsum_adeleMatrixQuotientChar_mul T _ k hk hs, h,
      mul_zero] at H
    exact H.unique hasSum_zero

end TauCeti.GlobalNumberFields
