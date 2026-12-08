/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# Multiplication by a root density as a change of measure in `L²`

Let `μ ≪ ν` be σ-finite measures with density `q = dμ/dν`. Multiplication by `√q` carries
functions on `(α, μ)` to functions on `(α, ν)` without changing the `L²` seminorm:
`‖√q • f‖_{L²(ν)} = ‖f‖_{L²(μ)}`. This file proves this for `MeasureTheory.eLpNorm`, with no
measurability hypothesis on `f` (a function that is not almost everywhere strongly measurable has
infinite seminorm on both sides), together with the chain rule for root densities.

## Main results

* `MeasureTheory.Measure.sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv`: the chain rule
  `√(dμ/dν) * √(dν/dκ) = √(dμ/dκ)`, `κ`-almost everywhere, for `μ ≪ ν`.
* `MeasureTheory.aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff`: `√(dμ/dν) • f` is almost
  everywhere strongly measurable for `ν` if and only if `f` is for `μ`.
* `MeasureTheory.eLpNorm_two_sqrt_toReal_rnDeriv_smul`: `‖√(dμ/dν) • f‖_{L²(ν)} = ‖f‖_{L²(μ)}`.
* `MeasureTheory.memLp_two_sqrt_toReal_rnDeriv_smul_iff`: `√(dμ/dν) • f ∈ L²(ν)` if and only if
  `f ∈ L²(μ)`.
* `MeasureTheory.Measure.norm_sq_toLp_sqrt_toReal_rnDeriv`: the class of `√(dμ/dν)` in `L²(ν)`
  has squared norm `μ univ`.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

/-- **Chain rule for root densities.** If `μ ≪ ν`, then `√(dμ/dν) * √(dν/dκ) = √(dμ/dκ)`
almost everywhere for `κ`. -/
theorem Measure.sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv {κ : Measure α} [SigmaFinite μ]
    [SigmaFinite ν] [SigmaFinite κ] (hμν : μ ≪ ν) :
    (fun x ↦ √(μ.rnDeriv ν x).toReal * √(ν.rnDeriv κ x).toReal) =ᵐ[κ]
      fun x ↦ √(μ.rnDeriv κ x).toReal := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := κ) hμν] with x hx
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}

/-- For `μ ≪ ν`, the function `(dμ/dν) • f` is almost everywhere strongly measurable for `ν` if
and only if `f` is for `μ`. -/
theorem aestronglyMeasurable_toReal_rnDeriv_smul_iff [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν) :
    AEStronglyMeasurable (fun x ↦ (μ.rnDeriv ν x).toReal • f x) ν ↔
      AEStronglyMeasurable f μ := by
  have hμ : ν.withDensity (fun x ↦ ((μ.rnDeriv ν x).toNNReal : ℝ≥0∞)) = μ :=
    (withDensity_congr_ae ((μ.rnDeriv_lt_top ν).mono fun x hx ↦ ENNReal.coe_toNNReal hx.ne)).trans
      (Measure.withDensity_rnDeriv_eq μ ν hμν)
  rw [← hμ, aestronglyMeasurable_withDensity_iff (μ.measurable_rnDeriv ν).ennreal_toNNReal, hμ]
  simp only [ENNReal.coe_toNNReal_eq_toReal]

/-- For `μ ≪ ν`, the function `√(dμ/dν) • f` is almost everywhere strongly measurable for `ν` if
and only if `f` is for `μ`. Nothing is asked of `f` where the density vanishes. -/
theorem aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff [SigmaFinite μ]
    [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν) :
    AEStronglyMeasurable (fun x ↦ √(μ.rnDeriv ν x).toReal • f x) ν ↔
      AEStronglyMeasurable f μ := by
  have hs : AEStronglyMeasurable (fun x ↦ √(μ.rnDeriv ν x).toReal) ν :=
    (μ.measurable_rnDeriv ν).ennreal_toReal.sqrt.aestronglyMeasurable
  rw [← aestronglyMeasurable_toReal_rnDeriv_smul_iff hμν]
  refine ⟨fun h ↦ (hs.smul h).congr (.of_forall fun x ↦ ?_),
    fun h ↦ (hs.inv₀.smul h).congr (.of_forall fun x ↦ ?_)⟩
  · rw [Pi.smul_apply', smul_smul, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  · rw [Pi.smul_apply', Pi.inv_apply, smul_smul, inv_mul_eq_div, Real.div_sqrt]

/-- **Multiplication by a root density is an `L²` isometry.** For `μ ≪ ν` with density `q`,
`‖√q • f‖_{L²(ν)} = ‖f‖_{L²(μ)}`, for every function `f`. -/
theorem eLpNorm_two_sqrt_toReal_rnDeriv_smul [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν]
    (hμν : μ ≪ ν) (f : α → E) :
    eLpNorm (fun x ↦ √(μ.rnDeriv ν x).toReal • f x) 2 ν = eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have hf' := (aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff hμν).mpr hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
    congr 1
    nth_rw 2 [← Measure.withDensity_rnDeriv_eq μ ν hμν]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable ν (μ.measurable_rnDeriv ν)
      (μ.rnDeriv_lt_top ν)]
    refine lintegral_congr_ae ((μ.rnDeriv_lt_top ν).mono fun x hx ↦ ?_)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Pi.mul_apply, eNorm_smul, mul_pow,
      Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable
      (mt (aestronglyMeasurable_sqrt_toReal_rnDeriv_smul_iff hμν).mp hf)]

/-- For `μ ≪ ν` with density `q`, the function `√q • f` is in `L²(ν)` if and only if `f` is in
`L²(μ)`. -/
theorem memLp_two_sqrt_toReal_rnDeriv_smul_iff [SigmaFinite μ] [μ.HaveLebesgueDecomposition ν]
    (hμν : μ ≪ ν) :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal • f x) 2 ν ↔ MemLp f 2 μ := by
  rw [MemLp, MemLp, eLpNorm_two_sqrt_toReal_rnDeriv_smul hμν]

/-- The class of the root density `√(dμ/dν)` in `L²(ν)` has squared norm `μ univ`, for a finite
measure `μ ≪ ν`. -/
theorem Measure.norm_sq_toLp_sqrt_toReal_rnDeriv [IsFiniteMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) :
    ‖(Measure.memLp_two_sqrt_toReal_rnDeriv μ ν).toLp _‖ ^ 2 = μ.real Set.univ := by
  have h := eLpNorm_two_sqrt_toReal_rnDeriv_smul hμν (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [Lp.norm_toLp, h, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, eNorm_one, one_mul,
    ← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num [Measure.real]

end MeasureTheory
