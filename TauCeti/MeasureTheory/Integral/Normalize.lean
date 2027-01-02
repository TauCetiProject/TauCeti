/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Integrals against the phase of a scalar function

The phase of a function `f` with values in `𝕜 = ℝ` or `ℂ` is its normalization `f / |f|`, with value
zero at the zeros of `f`. Integrating `conj f` against the phase of `f` gives the integral of `|f|`
(`MeasureTheory.integral_conj_mul_normalize`). For a finite sum `f = ∑ i ∈ t, conj (y i) f i` of
integrable functions, the integral of `|f|` is therefore the sum of the coefficients
`∫ conj (f i) (f / |f|)` of the phase, paired with `y`
(`MeasureTheory.sum_mul_integral_conj_mul_normalize`).
-/

public section

open scoped ComplexConjugate

namespace MeasureTheory

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {μ : Measure Ω}

/-- The integral of `conj f` against the phase `f / |f|` is the integral of `|f|`. No integrability
is needed. -/
theorem integral_conj_mul_normalize (f : Ω → 𝕜) :
    ∫ ω, conj (f ω) * NormedSpace.normalize (f ω) ∂μ = ((∫ ω, ‖f ω‖ ∂μ : ℝ) : 𝕜) := by
  rw [← integral_ofReal]
  congr 1 with ω
  rcases eq_or_ne (f ω) 0 with h | h
  · simp [h]
  · have : (‖f ω‖ : 𝕜) ≠ 0 := by simpa using h
    rw [NormedSpace.normalize, mul_smul_comm, RCLike.conj_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    field_simp

/-- Let `f = ∑ i ∈ t, conj (y i) f i` be a finite sum of integrable functions. The coefficients
`∫ conj (f i) (f / |f|)` of the phase of `f`, paired with `y`, sum to the integral of `|f|`. -/
theorem sum_mul_integral_conj_mul_normalize {t : Finset ι} {f : ι → Ω → 𝕜}
    (hf : ∀ i ∈ t, Integrable (f i) μ) (y : ι → 𝕜) :
    ∑ i ∈ t, y i * ∫ ω, conj (f i ω) *
        NormedSpace.normalize (∑ j ∈ t, f j ω * conj (y j)) ∂μ =
      ((∫ ω, ‖∑ i ∈ t, f i ω * conj (y i)‖ ∂μ : ℝ) : 𝕜) := by
  have hsum : Integrable (fun ω ↦ ∑ j ∈ t, f j ω * conj (y j)) μ :=
    integrable_finsetSum _ fun j hj ↦ (hf j hj).mul_const _
  have hint (i : ι) (hi : i ∈ t) : Integrable (fun ω ↦ conj (f i ω) *
      NormedSpace.normalize (∑ j ∈ t, f j ω * conj (y j))) μ :=
    (memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 (hf i hi)).star).mul_bdd
      hsum.aestronglyMeasurable.normalize (ae_of_all _ fun ω ↦ NormedSpace.norm_normalize_le_one _)
  simp_rw [← integral_const_mul]
  rw [← integral_conj_mul_normalize, ← integral_finsetSum _ fun i hi ↦ (hint i hi).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [map_sum, map_mul, RCLike.conj_conj, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end MeasureTheory
