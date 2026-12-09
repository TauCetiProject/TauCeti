/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon–Nikodym derivatives in Lᵖ

If `ν ≤ μ` and `μ` is finite, the density of `ν` with respect to `μ` times any fixed vector
belongs to every `Lᵖ(μ)`. In particular, it can be paired with an `L²` function to integrate
against `ν`.

For `μ ≪ ν`, multiplication by the root density `√(dμ/dν)` preserves the `L²` seminorm,
including for functions that are not almost everywhere strongly measurable. The corresponding
measurability and `MemLp` equivalences also hold for functions valued in a real normed space.
The root density itself has squared `L²(ν)` norm `μ.real Set.univ`.
-/

public section

namespace MeasureTheory.Measure

/-- If `ν ≤ μ` with `μ` finite, the real Radon–Nikodym derivative of `ν` with respect to `μ`
times any fixed vector belongs to `Lᵖ(μ)`. -/
theorem memLp_toReal_rnDeriv_smul_const {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure X) {μ : Measure X}
    [IsFiniteMeasure μ] (hν : ν ≤ μ) (p : ENNReal) (c : E) :
    MemLp (fun x ↦ (ν.rnDeriv μ x).toReal • c) p μ := by
  have hm := ((ν.measurable_rnDeriv μ).ennreal_toReal.stronglyMeasurable.smul_const c)
  refine MemLp.of_bound hm.aestronglyMeasurable ‖c‖ ?_
  filter_upwards [rnDeriv_le_one_of_le hν] with x hx
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using ENNReal.toReal_mono (by simp) hx)

end MeasureTheory.Measure

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}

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
    conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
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
  rw [Lp.norm_toLp, h, eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top]
  norm_num [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Measure.real]

end MeasureTheory
