/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.CoordinateIntegral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Multiplication
public import TauCeti.Examples.Analysis.InnerProductSpace.ProjValMeasure.SpectralFamily
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Checks for the coordinate integral of a projection-valued measure

* For the unit mass `P(B) = 1_B(2) I` on `ℂ`, the coordinate integral is `2I`, and its resolvent at
  `i` is `(i - 2)⁻¹ = (-2 - i) / 5`. This fixes the sign convention: the kernel `(s - z)⁻¹` would
  give `(2 + i) / 5`, which inverts `A - i` and not `i - A`.
* For the measure `P(B) = 1_B` of indicator multiplications on `L²(ℝ)`, the coordinate integral is
  the maximal multiplication by `s`. The function `f(s) = (1 + |s|)⁻¹` is in `L²(ℝ)`, with
  `‖f‖² = 2`, but not in this domain, whereas its image under the resolvent at `i` is.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Examples.CoordinateIntegral

/-! ### The unit mass at `2` -/

/-- The projection-valued measure on `ℂ` with `P(B) = 1_B(2) I` is the spectral measure of `2I`,
which has this property by `SpectralFamily.proj_scalar`. -/
private theorem eq_spectralPVM_scalar_two {P : ProjValMeasure ℝ ℂ}
    (hP : ∀ B hB, P.proj B hB = B.indicator (1 : ℝ → ℂ) 2 • (1 : ℂ →L[ℂ] ℂ)) :
    P = (SpectralFamily.scalar 2).spectralPVM (SpectralFamily.isSelfAdjoint_scalar 2) :=
  ProjValMeasure.ext fun B hB ↦ (hP B hB).trans (SpectralFamily.proj_scalar 2 hB).symm

/-- The coordinate integral of the unit mass at `2` on `ℂ` is `2I`, defined everywhere. -/
theorem spectralIntegral_ofReal_of_proj_eq_indicator {P : ProjValMeasure ℝ ℂ}
    (hP : ∀ B hB, P.proj B hB = B.indicator (1 : ℝ → ℂ) 2 • (1 : ℂ →L[ℂ] ℂ)) :
    P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable =
      SpectralFamily.scalar 2 := by
  rw [eq_spectralPVM_scalar_two hP, IsSelfAdjoint.spectralIntegral_ofReal_spectralPVM]

/-- The resolvent at `i` of the coordinate integral of the unit mass at `2` on `ℂ` is multiplication
by `(-2 - i) / 5`. -/
theorem resolvent_I_of_proj_eq_indicator {P : ProjValMeasure ℝ ℂ}
    (hP : ∀ B hB, P.proj B hB = B.indicator (1 : ℝ → ℂ) 2 • (1 : ℂ →L[ℂ] ℂ)) :
    (P.spectralIntegral (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).resolvent I =
      ((-2 - I) / 5) • (1 : ℂ →L[ℂ] ℂ) := by
  rw [spectralIntegral_ofReal_of_proj_eq_indicator hP]
  have h : (I - 2) * ((-2 - I) / 5) = 1 := by linear_combination (-1 / 5 : ℂ) * I_sq
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_,
    fun x ↦ ?_⟩
  · simp
    linear_combination y * h
  · simp
    linear_combination (x : ℂ) * h

/-! ### Indicator multiplications on the line -/

/-- The coordinate integral of the indicator multiplications on `L²(ℝ)` is the maximal
multiplication by `s`. -/
theorem spectralIntegral_ofReal_indicatorMultiplication :
    (ProjValMeasure.indicatorMultiplication (volume : Measure ℝ) ℂ).spectralIntegral
        (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable =
      Lp.maximalMultiplication 2 volume fun s : ℝ ↦ (s : ℂ) := by
  have hA : IsSelfAdjoint
      (Lp.maximalMultiplication (E := ℂ) 2 (volume : Measure ℝ) fun s : ℝ ↦ (s : ℂ)) :=
    Lp.isSelfAdjoint_maximalMultiplication continuous_ofReal.aestronglyMeasurable
      (.of_forall conj_ofReal)
  have h := Lp.spectralPVM_maximalMultiplication (E := ℂ) (ν := volume) measurable_id hA
  rw [ProjValMeasure.map_id] at h
  rw [← h]
  exact hA.spectralIntegral_ofReal_spectralPVM

/-- The function `s ↦ (1 + |s|)⁻¹` has integrable square. -/
private theorem integrable_sq_inv_one_add_abs :
    Integrable fun s : ℝ ↦ ((1 + |s|)⁻¹) ^ 2 := by
  refine (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := 2) (by simp)).congr
    (.of_forall fun s ↦ ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow, Real.norm_eq_abs]

/-- The function `s ↦ (1 + |s|)⁻¹` is square integrable. -/
theorem memLp_inv_one_add_abs : MemLp (fun s : ℝ ↦ (((1 + |s|)⁻¹ : ℝ) : ℂ)) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (Measurable.aestronglyMeasurable (by fun_prop))).2
    (integrable_sq_inv_one_add_abs.congr (.of_forall fun s ↦ ?_))
  simp only [norm_real, Real.norm_eq_abs, sq_abs]

/-- The squared norm of `s ↦ (1 + |s|)⁻¹` in `L²(ℝ)` is `2`. -/
theorem norm_sq_toLp_inv_one_add_abs : ‖memLp_inv_one_add_abs.toLp‖ ^ 2 = 2 := by
  have hderiv (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s : ℝ ↦ -(1 + s)⁻¹) (((1 + x)⁻¹) ^ 2) x := by
    have hx' : 1 + x ≠ 0 := by have := mem_Ici.1 hx; positivity
    refine (((hasDerivAt_id' x).const_add 1).fun_inv hx').fun_neg.congr_deriv ?_
    rw [neg_div, neg_neg, inv_pow, one_div]
  have hint : ∫ x in Ioi (0 : ℝ), ((1 + x)⁻¹) ^ 2 = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ sq_nonneg _) (l := 0)
      (by simpa using (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_left _ (1 : ℝ) Filter.tendsto_id)).neg)]
    simp
  rw [memLp_inv_one_add_abs.norm_toLp_sq]
  simp only [norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_comp_abs (f := fun s ↦ ((1 + s)⁻¹) ^ 2), hint, mul_one]

/-- The function `s ↦ (1 + |s|)⁻¹` is not in the domain of the coordinate integral: the square of
`|s| / (1 + |s|)` is at least `1 / 4` for `s ≥ 1`. -/
theorem toLp_inv_one_add_abs_notMem_domain :
    memLp_inv_one_add_abs.toLp ∉
      ((ProjValMeasure.indicatorMultiplication (volume : Measure ℝ) ℂ).spectralIntegral
        (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).domain := by
  rw [spectralIntegral_ofReal_indicatorMultiplication, Lp.mem_domain_maximalMultiplication]
  intro h
  have hs := (h.integrable_norm_pow (by norm_num)).integrableOn (s := Ici (1 : ℝ))
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Ici 1) := by
    refine hs.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae memLp_inv_one_add_abs.coeFn_toLp] with s h1 hf
    have h1 : (1 : ℝ) ≤ s := h1
    rw [hf, norm_smul, norm_real, norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ s),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |s|)⁻¹),
      abs_of_nonneg (by positivity : 0 ≤ s), Real.norm_of_nonneg (by norm_num)]
    have h2 : (1 / 2 : ℝ) ≤ s * (1 + s)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith
  simp [integrableOn_const_iff] at hc

/-- The image of `s ↦ (1 + |s|)⁻¹` under the resolvent at `i` is in the domain of the coordinate
integral. -/
theorem integral_resolventSymbol_I_toLp_mem_domain :
    (ProjValMeasure.indicatorMultiplication (volume : Measure ℝ) ℂ).integral
        (BoundedBorelFunction.resolventSymbol I (by simp)) memLp_inv_one_add_abs.toLp ∈
      ((ProjValMeasure.indicatorMultiplication (volume : Measure ℝ) ℂ).spectralIntegral
        (fun s : ℝ ↦ (s : ℂ)) continuous_ofReal.measurable).domain :=
  (ProjValMeasure.isResolventAt_integral_resolventSymbol _ (by simp)).mem_domain _

end TauCeti.Examples.CoordinateIntegral
