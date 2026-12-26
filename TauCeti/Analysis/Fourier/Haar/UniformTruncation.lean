/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Convolution.Young

/-!
# Uniform bounds for annular Hilbert integrals

The annular integrals of the Hilbert kernel are uniformly bounded on Bochner `Lᵖ` whenever
consecutive dyadic Petermichl convolutions are uniformly bounded. The bound is independent
of both spatial cutoffs. In particular it applies to real Banach spaces with finite upper
and lower real-sign randomized martingale constants, and to underlying real spaces of
complex targets.

The annular integral is represented explicitly as `8/π` times the difference between two
dilated cutoff-error convolutions and the logarithmic Petermichl average. This identity
allows convergence of the averages and errors to be passed to sharp spatial truncations.
Young's inequality bounds the two errors by `3` times the input norm in total; logarithmic
averaging bounds the remaining term by `log 2` times the dyadic bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1, proof of Theorem 5.1.13.
-/

public noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The annular Hilbert integral is represented by the two dilated error convolutions minus
the continuous Petermichl average, with the normalization factor `8/π`. -/
theorem integral_hilbertKernel_ae_eq_petermichl (hp : p ≠ ∞)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : Lp X p (volume : Measure ℝ)) :
    (fun x ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, (Real.pi * t)⁻¹ • f (x - t)) =ᵐ[volume]
      ⇑((8 / Real.pi : ℝ) •
        (Lp.addConvolutionL volume p
            ((integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul a).toL1 _)
            f -
          Lp.addConvolutionL volume p
            ((integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul b).toL1 _)
            f -
          ∫ r in a..b, r⁻¹ • Lp.addConvolutionL volume p
            ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul r).toL1 _)
            f)) := by
  let e (r : ℝ) := fun y ↦ r⁻¹ * petermichlTruncationError (r⁻¹ * y)
  let E (r : ℝ) := Lp.addConvolutionL volume p
    ((integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f
  let A := ∫ r in a..b, r⁻¹ • Lp.addConvolutionL volume p
    ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f
  have hi (r : ℝ) : Integrable (e r) := by
    simpa only [e, Module.finrank_self, pow_one, smul_eq_mul] using
      integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul r
  have hE (r : ℝ) : (E r : ℝ → X) =ᵐ[volume] e r ⋆[lsmul ℝ ℝ] (f : ℝ → X) := by
    simpa only [E, e, Module.finrank_self, pow_one, smul_eq_mul, Lp.toLp_coeFn] using
      Lp.coeFn_addConvolutionL_toL1_toLp
        (integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul r) (Lp.memLp f)
  have hA :=
    (integrable_petermichlCorrelation.ae_integrableOn_and_coeFn_integral_inv_smul_addConvolutionL
      hp ha hab (Lp.memLp f)).2
  simp only [Module.finrank_self, pow_one, smul_eq_mul, Lp.toLp_coeFn] at hA
  filter_upwards [hE a, hE b, hA, Lp.coeFn_sub (E a) (E b),
    Lp.coeFn_sub (E a - E b) A, Lp.coeFn_smul (8 / Real.pi : ℝ) (E a - E b - A),
    (hi a).ae_convolution_exists_of_memLp (L := lsmul ℝ ℝ) (Lp.memLp f) Fact.out,
    (hi b).ae_convolution_exists_of_memLp (L := lsmul ℝ ℝ) (Lp.memLp f) Fact.out]
    with x hEa hEb hAx hsub hsubA hsmul hia hib
  have hk : (fun y ↦ (∫ r in a..b, petermichlCorrelation (y / r) / r ^ 2) +
      if a ≤ |y| ∧ |y| < b then 1 / (8 * y) else 0) = e a - e b := by
    funext y
    rw [integral_dilate_petermichlCorrelation_eq_petermichlTruncationError_sub ha hab]
    simp only [sub_add_cancel, Pi.sub_apply, e, div_eq_inv_mul]
  have hx := integral_inv_smul_convolution_petermichlCorrelation_add_hilbert
    ha hab ((Lp.memLp f).locallyIntegrable Fact.out) x
  rw [hk] at hx
  simp only [ConvolutionExistsAt, lsmul_apply] at hia hib
  simp only [convolution_def, lsmul_apply, Pi.sub_apply, sub_smul] at hx hEa hEb hAx
  rw [integral_sub hia hib, ← hEa, ← hEb, ← hAx] at hx
  simp only [Pi.smul_apply, Pi.sub_apply] at hsmul hsubA hsub
  rw [hsmul, hsubA, hsub]
  rw [← inv_div]
  apply (eq_inv_smul_iff₀ (by positivity : Real.pi / 8 ≠ 0)).2
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  simpa only [A, Module.finrank_self, pow_one, smul_eq_mul] using hx

/-- A consecutive dyadic Petermichl convolution bound gives a common bound for all annular
Hilbert integrals, independently of both cutoffs. Only the given input's dyadic sums are tested. -/
theorem memLp_and_eLpNorm_integral_hilbertKernel_le_of_petermichl_dyadic_sum_le
    (hp : p ≠ ∞) (f : Lp X p (volume : Measure ℝ)) {C : ℝ≥0}
    (hC : ∀ (m n : ℤ) (r : ℝ), r ∈ Ico 1 2 →
      ‖∑ j ∈ Finset.Ico m n, Lp.addConvolutionL volume p
        ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul
          ((2 : ℝ) ^ j * r)).toL1 _) f‖ ≤ C * ‖f‖)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MemLp (fun x ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
      (Real.pi * t)⁻¹ • f (x - t)) p volume ∧
    eLpNorm (fun x ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
      (Real.pi * t)⁻¹ • f (x - t)) p volume ≤
      ENNReal.ofReal (8 / Real.pi * (Real.log 2 * C + 3)) * eLpNorm f p volume := by
  let E (r : ℝ) := Lp.addConvolutionL volume p
    ((integrable_petermichlTruncationError.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f
  let A := ∫ r in a..b, r⁻¹ • Lp.addConvolutionL volume p
    ((integrable_petermichlCorrelation.inv_pow_finrank_smul_comp_inv_smul r).toL1 _) f
  have hE (r : ℝ) : ‖E r‖ ≤ (3 / 2 : ℝ) * ‖f‖ :=
    (integrable_petermichlTruncationError.norm_addConvolutionL_comp_inv_smul_apply_le r f).trans
      (mul_le_mul_of_nonneg_right integral_norm_petermichlTruncationError_le (norm_nonneg f))
  have hA : ‖A‖ ≤ Real.log 2 * (C * ‖f‖) :=
    integrable_petermichlCorrelation.norm_integral_inv_smul_addConvolutionL_le_of_dyadic_sum_le
      hp ha hab f hC
  have hb : ‖(8 / Real.pi : ℝ) • (E a - E b - A)‖ ≤
      (8 / Real.pi * (Real.log 2 * C + 3)) * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 8 / Real.pi)]
    calc
      _ ≤ (8 / Real.pi) * ((‖E a‖ + ‖E b‖) + ‖A‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (8 / Real.pi) * (((3 / 2 : ℝ) * ‖f‖ + 3 / 2 * ‖f‖) +
          Real.log 2 * (C * ‖f‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hE a) (hE b)) hA) (by positivity)
      _ = _ := by ring
  have heq := integral_hilbertKernel_ae_eq_petermichl hp ha hab f
  refine ⟨(memLp_congr_ae heq).mpr (Lp.memLp _), ?_⟩
  rw [eLpNorm_congr_ae heq, ← Lp.eNorm_def, ← ofReal_norm]
  simpa only [ENNReal.ofReal_mul (by positivity :
      0 ≤ 8 / Real.pi * (Real.log 2 * C + 3)), ofReal_norm, Lp.eNorm_def] using
    ENNReal.ofReal_le_ofReal hb

/-- On a space with finite one-sided real-sign randomized martingale constants, the
annular Hilbert integrals have a common `Lᵖ` bound independent of their inner and outer radii. -/
theorem memLp_and_eLpNorm_integral_hilbertKernel_le_of_randomBound
    {A B : ℝ≥0} (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hp : p ≠ ∞) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (f : Lp X p (volume : Measure ℝ)) :
    MemLp (fun x ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
      (Real.pi * t)⁻¹ • f (x - t)) p volume ∧
    eLpNorm (fun x ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
      (Real.pi * t)⁻¹ • f (x - t)) p volume ≤
      ENNReal.ofReal (8 / Real.pi * (Real.log 2 * (A * B : ℝ≥0) + 3)) *
        eLpNorm f p volume := by
  exact memLp_and_eLpNorm_integral_hilbertKernel_le_of_petermichl_dyadic_sum_le hp f
    (fun m n _r hr ↦ norm_sum_addConvolutionL_petermichlCorrelation_le hA hB hp f m n
      (zero_lt_one.trans_le hr.1)) ha hab

end TauCeti
