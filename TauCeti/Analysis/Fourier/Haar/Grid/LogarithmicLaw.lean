/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Dilation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic probability for dilated dyadic grids

The dilation parameter of a dyadic grid has probability density `1 / (r * log 2)` on
`[1, 2)`. Its independent product with the binary grid law is a probability on positive
dilation-grid pairs. Integrating against this product is exactly the normalized logarithmic
average of the grid averages. This identifies the probability-space average with the
continuous scale integral used in Haar representations of singular integrals. In convergence
arguments, martingale convergence applies on each fixed grid; suitable maximal bounds then
allow passage to the limit under the logarithmic average by dominated convergence.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (logarithmic averaging of dyadic shifts).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- Normalized logarithmic probability on the positive dilation interval `[1, 2)`. -/
def logarithmicDilationLaw : Measure (Ioi (0 : ℝ)) :=
  Measure.comap Subtype.val
    (ENNReal.ofReal (Real.log 2)⁻¹ •
      (volume.restrict (Ico (1 : ℝ) 2)).withDensity (fun r ↦ ENNReal.ofReal r⁻¹))

/-- The real-valued dilation has density `(log 2)⁻¹ / r` on `[1, 2)`. -/
@[simp]
theorem map_subtypeVal_logarithmicDilationLaw :
    logarithmicDilationLaw.map Subtype.val = ENNReal.ofReal (Real.log 2)⁻¹ •
      (volume.restrict (Ico (1 : ℝ) 2)).withDensity (fun r ↦ ENNReal.ofReal r⁻¹) := by
  have hs : Ico (1 : ℝ) 2 ⊆ Ioi 0 := fun _ hr ↦ zero_lt_one.trans_le hr.1
  rw [logarithmicDilationLaw, map_comap_subtypeVal measurableSet_Ioi,
    Measure.restrict_smul, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_right.mpr hs]

/-- The logarithmic dilation law has total mass one. -/
instance : IsProbabilityMeasure logarithmicDilationLaw := by
  have hi : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro r hr
    rw [uIcc_of_le (by norm_num)] at hr
    exact ne_of_gt (zero_lt_one.trans_le hr.1)
  have hmass : (∫⁻ r in Ico (1 : ℝ) 2, ENNReal.ofReal r⁻¹) =
      ENNReal.ofReal (Real.log 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)).mp hi)]
    · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        integral_inv_of_pos zero_lt_one (by norm_num), div_one]
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
      exact inv_nonneg.mpr (zero_le_one.trans hr.1)
  constructor
  have h := congrArg (fun μ : Measure ℝ ↦ μ univ) map_subtypeVal_logarithmicDilationLaw
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, hmass] at h
  rw [h, ENNReal.ofReal_inv_of_pos (Real.log_pos (by norm_num)),
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- Integrability for the dilation law is exactly integrability with logarithmic weight
on one doubling interval. -/
theorem integrable_logarithmicDilationLaw_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable (fun r : Ioi (0 : ℝ) ↦ f r) logarithmicDilationLaw ↔
      IntervalIntegrable (fun r : ℝ ↦ r⁻¹ • f r) volume 1 2 := by
  have he : MeasurableEmbedding (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ioi
  have hmap := he.integrable_map_iff (μ := logarithmicDilationLaw) (g := f)
  simp only [Function.comp_def] at hmap
  rw [← hmap, map_subtypeVal_logarithmicDilationLaw,
    integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans hr.1))]

/-- Integrating in the dilation law is normalized logarithmic integration on `[1, 2]`.
The identity holds even when the Bochner integral takes its default value. -/
theorem integral_logarithmicDilationLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ r, f r ∂logarithmicDilationLaw) =
      (Real.log 2)⁻¹ • ∫ r in (1 : ℝ)..2, r⁻¹ • f r := by
  rw [← (MeasurableEmbedding.subtypeVal measurableSet_Ioi).integral_map,
    map_subtypeVal_logarithmicDilationLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.log_pos (by norm_num)).le),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans hr.1))]

/-- Independent logarithmic dilation and fair binary grid digits. -/
def logarithmicDyadicGridLaw : Measure (Ioi (0 : ℝ) × (ℤ → Fin 2)) :=
  logarithmicDilationLaw.prod randomDyadicGridLaw

/-- The dilation-grid law is the product of its two probability marginals. -/
theorem logarithmicDyadicGridLaw_def :
    logarithmicDyadicGridLaw = logarithmicDilationLaw.prod randomDyadicGridLaw := (rfl)

/-- Logarithmic random grids form a probability space. -/
instance : IsProbabilityMeasure logarithmicDyadicGridLaw := by
  rw [logarithmicDyadicGridLaw_def]
  infer_instance

/-- A Bochner-integrable function of dilation and grid has the normalized iterated
logarithmic average. The grid is averaged first. -/
theorem integral_logarithmicDyadicGridLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → (ℤ → Fin 2) → E)
    (hf : Integrable (fun z : Ioi (0 : ℝ) × (ℤ → Fin 2) ↦ f z.1 z.2)
      logarithmicDyadicGridLaw) :
    (∫ z, f z.1 z.2 ∂logarithmicDyadicGridLaw) =
      (Real.log 2)⁻¹ • ∫ r in (1 : ℝ)..2, r⁻¹ •
        ∫ ω, f r ω ∂randomDyadicGridLaw := by
  rw [logarithmicDyadicGridLaw_def, integral_prod _ hf]
  exact integral_logarithmicDilationLaw (fun r ↦ ∫ ω, f r ω ∂randomDyadicGridLaw)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : ℝ≥0}

/-- Logarithmic averaging of finite random-grid shifts is bounded by the mass `log 2`
of a doubling interval times the product of the one-sided real-sign martingale bounds.
The bound is uniform in both integer scale cutoffs. -/
theorem eLpNorm_integral_inv_smul_integral_sum_randomHaarShiftGeneration_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    eLpNorm (fun x ↦ ∫ r in (1 : ℝ)..2, r⁻¹ • ∫ ω,
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x
        ∂randomDyadicGridLaw) p volume ≤
      ENNReal.ofReal (Real.log 2) * (A * B : ℝ≥0) * eLpNorm f p volume := by
  have heq : (fun x ↦ ∫ r in (1 : ℝ)..2, r⁻¹ • ∫ ω,
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x
        ∂randomDyadicGridLaw) =ᵐ[volume]
      Real.log 2 • (fun x ↦ ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2),
        ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x
          ∂logarithmicDyadicGridLaw) := by
    filter_upwards [ae_integrable_sum_randomHaarShiftGeneration_dilation
      (ρ := logarithmicDyadicGridLaw) hk hc hA hB hp hf m n] with x hx
    rw [Pi.smul_apply, integral_logarithmicDyadicGridLaw
      (fun r ω ↦ ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f r j ω x) hx,
      smul_smul, mul_inv_cancel₀ (Real.log_pos (by norm_num)).ne', one_smul]
  rw [eLpNorm_congr_ae heq, eLpNorm_const_smul,
    Real.eNorm_of_nonneg (Real.log_pos (by norm_num)).le, mul_assoc]
  exact mul_le_mul' le_rfl
    (eLpNorm_integral_sum_randomHaarShiftGeneration_dilation_le
      (ρ := logarithmicDyadicGridLaw) hk hc hA hB hp hf m n)

end TauCeti
