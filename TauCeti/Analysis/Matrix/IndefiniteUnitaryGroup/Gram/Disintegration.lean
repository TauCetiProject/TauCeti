/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Gram.Polar
public import TauCeti.Analysis.Matrix.Hermitian.Gram
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.ContinuousFamily
import TauCeti.Probability.Kernel.Randomization
import Mathlib.Probability.Kernel.WithDensity

/-!
# Disintegration along the Gram map on bases

Let `A` be an invertible Hermitian complex matrix of size `r`, let `U(A) = Matrix.unitaryGroupOf A`,
and let `σ` be a section of the Gram map `Y ↦ Yᴴ A Y` over an open set `V` of Hermitian matrices
(`Matrix.IsGramSection A V σ`). This file studies the kernel

`T ↦ 2 ^ (-r) |det A| ^ (-2 r) · (g ↦ g σ(T))_* μ^c`,

where `μ^c` is the Cayley measure (`Matrix.unitaryGroupOf.cayleyMeasure`) of `U(A)` built from
`TauCeti.skewHermitianLebesgue r`. For `T ∈ V` the measure at `T` is carried by the Gram fiber
`{Y | Yᴴ A Y = T}` and is finite on compact sets. By the polar formula
`Matrix.IsGramSection.lintegral_eq`, these measures disintegrate Lebesgue measure on
`{Y | Yᴴ A Y ∈ V}` against `TauCeti.hermitianLebesgue r`. They depend continuously on `T ∈ V` when
tested against compactly supported continuous functions.

The disintegration and the continuity are the hypotheses on a family of measures in
`TauCeti.isLeFiberMeasure_iff_le_of_disintegration`, which characterizes the measures below the
fiber measure of a map at a point. The kernel provides such a family for the Gram map at every
point of `V`.

## Main definitions

* `Matrix.unitaryGroupOf.gramFiberKernel`: the kernel above.

## Main results

* `Matrix.unitaryGroupOf.gramFiberKernel_apply`: the measure at `T` as a scaled pushforward.
* `Matrix.unitaryGroupOf.ae_gram_gramFiberKernel`: the measure at `T` is carried by the Gram fiber
  over `T`.
* `Matrix.unitaryGroupOf.isFiniteMeasureOnCompacts_gramFiberKernel`: the measure at `T` is finite on
  compact sets.
* `Matrix.unitaryGroupOf.continuousOn_lintegral_gramFiberKernel`: continuous dependence on `T`.
* `Matrix.IsGramSection.lintegral_eq_lintegral_gramFiberKernel`: the disintegration of Lebesgue
  measure.

## References

* A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113
  (1965), 1–87, no. 6 (fiber measures).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped CompactlySupported ENNReal Matrix.Norms.Frobenius NNReal Pointwise

namespace Matrix
variable {r : ℕ}

/-- The kernel sending a Hermitian matrix `T` to `(2 ^ r * |det A| ^ (2 * r))⁻¹` times the image of
the Cayley measure of `U(A)`, built from `TauCeti.skewHermitianLebesgue r`, under `g ↦ g * σ T`. The
constant is that of the polar formula `Matrix.IsGramSection.lintegral_eq`. The function `σ` is meant
to be measurable, as in `Matrix.unitaryGroupOf.gramFiberKernel_apply`; the value `0` is used when
`(T, g) ↦ g * σ T` is not measurable. -/
def unitaryGroupOf.gramFiberKernel (A : Matrix (Fin r) (Fin r) ℂ)
    [MeasurableSpace (unitaryGroupOf A)]
    (σ : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ) → Matrix (Fin r) (Fin r) ℂ) :
    Kernel (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ)) (Matrix (Fin r) (Fin r) ℂ) :=
  ((Kernel.id ×ₖ Kernel.const _ (unitaryGroupOf.cayleyMeasure A (skewHermitianLebesgue r))).map
    fun p ↦ (p.2.val : Matrix (Fin r) (Fin r) ℂ) * σ p.1).withDensity
      fun _ _ ↦ (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹

variable {A : Matrix (Fin r) (Fin r) ℂ}
  {V : Set (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ))}
  {σ : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ) → Matrix (Fin r) (Fin r) ℂ}

private theorem gramFiberKernel_scale_ne_top (hAu : IsUnit A) :
    (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.2 (by simp [eNorm_ne_zero.2 ((isUnit_iff_isUnit_det A).1 hAu).ne_zero])

variable [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]
namespace unitaryGroupOf
/-- For measurable `σ`, the measure at `T` is the scaled Cayley measure mapped by `g ↦ g * σ T`. -/
theorem gramFiberKernel_apply (hσ : Measurable σ)
    (T : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ)) :
    gramFiberKernel A σ T = (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ •
      (cayleyMeasure A (skewHermitianLebesgue r)).map
        (fun g ↦ (g.val : Matrix (Fin r) (Fin r) ℂ) * σ T) := by
  have : SFinite (cayleyMeasure A (skewHermitianLebesgue r)) :=
    by rw [cayleyMeasure_def]; infer_instance
  rw [gramFiberKernel, Kernel.withDensity_apply _ measurable_const, withDensity_const,
    Kernel.map_id_prod_const_apply]
  exact measurable_matrix_mul.comp ((continuous_val.measurable.comp measurable_snd).prodMk
    (hσ.comp measurable_fst))

private theorem lintegral_gramFiberKernel (hσ : Measurable σ)
    {K : Matrix (Fin r) (Fin r) ℂ → ℝ≥0∞} (hK : Measurable K)
    (T : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ)) :
    ∫⁻ Y, K Y ∂gramFiberKernel A σ T = (2 ^ r * ‖A.det‖ₑ ^ (2 * r))⁻¹ *
      ∫⁻ g, K ((g.val : Matrix (Fin r) (Fin r) ℂ) * σ T)
        ∂cayleyMeasure A (skewHermitianLebesgue r) := by
  rw [gramFiberKernel_apply hσ, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hK (continuous_val.matrix_mul continuous_const).measurable]

/-- If `σ T` has Gram matrix `T`, the kernel at `T` is carried by that Gram fiber. -/
theorem ae_gram_gramFiberKernel (hσ : Measurable σ)
    (hA : A.IsHermitian) {T} (hT : hA.gram (σ T) = T) :
    ∀ᵐ Y ∂gramFiberKernel A σ T, hA.gram Y = T := by
  rw [gramFiberKernel_apply hσ]
  refine Measure.ae_smul_measure ((ae_map_iff
    (continuous_val.matrix_mul continuous_const).measurable.aemeasurable
    (measurableSet_eq_fun hA.measurable_gram measurable_const)).2 ?_) _
  exact ae_of_all _ fun g ↦ (hA.gram_mul (mem_unitaryGroupOf_iff.mp g.property) (σ T)).trans hT

/-- If `σ T` is invertible, the kernel at `T` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_gramFiberKernel (hσ : Measurable σ)
    (hA : A.IsHermitian) (hAu : IsUnit A) {T} (hσT : IsUnit (σ T)) :
    IsFiniteMeasureOnCompacts (gramFiberKernel A σ T) := by
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue r) hA hAu
  let R := (hσT.unit.mulRightLinearEquiv ℂ).toContinuousLinearEquiv.toHomeomorph
  have hp : IsProperMap (fun g : unitaryGroupOf A ↦ g.val * σ T) := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph,
      LinearEquiv.coe_toContinuousLinearEquiv', Units.mulRightLinearEquiv_apply,
      IsUnit.unit_spec, R] using R.isProperMap.comp (isClosedEmbedding_val hAu).isProperMap
  rw [gramFiberKernel_apply hσ]
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap
    (cayleyMeasure A (skewHermitianLebesgue r)) hp
  exact IsFiniteMeasureOnCompacts.smul _ (gramFiberKernel_scale_ne_top hAu)

/-- Lower integrals of compactly supported nonnegative continuous tests vary continuously on an
open set on which `σ` is continuous and takes invertible values. -/
theorem continuousOn_lintegral_gramFiberKernel (hσ : Measurable σ) (hV : IsOpen V)
    (hσC : ContinuousOn σ V) (hσU : ∀ T ∈ V, IsUnit (σ T))
    (hA : A.IsHermitian) (hAu : IsUnit A) (f : C_c(Matrix (Fin r) (Fin r) ℂ, ℝ≥0)) :
    ContinuousOn (fun T ↦ ∫⁻ Y, f Y ∂gramFiberKernel A σ T) V := by
  have := isHaarMeasure_cayleyMeasure (skewHermitianLebesgue r) hA hAu
  have : LocallyCompactSpace (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ)) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ _
  intro T hT
  obtain ⟨W, hW, hTW, hWV⟩ := exists_compact_subset hV hT
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have hσW := continuousOn_iff_continuous_domRestrict.mp (hσC.mono hWV)
  let u (t : W) : GL (Fin r) ℂ := (hσU t (hWV t.property)).unit
  have hu (t : W) : (u t : Matrix (Fin r) (Fin r) ℂ) = σ t := (hσU t (hWV t.property)).unit_spec
  have huc : Continuous u := IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuous_iff.mpr
    (hσW.congr fun t ↦ (hu t).symm)
  -- A single compact set contains the support in the group variable for all parameters in W.
  let L := tsupport f * range (fun t : W ↦ ((u t)⁻¹ : GL (Fin r) ℂ).val)
  have hL := f.hasCompactSupport.mul (isCompact_range (Units.continuous_val.comp huc.inv))
  have hzero (t : W) (g : unitaryGroupOf A) (hg : g.val.val ∉ L) : f (g.val * σ t) = 0 := by
    refine image_eq_zero_of_notMem_tsupport (fun ht ↦ hg ?_)
    simpa only [← hu t, Units.mul_inv_cancel_right] using
      Set.mul_mem_mul ht (mem_range_self (f := fun t : W ↦ ((u t)⁻¹ : GL (Fin r) ℂ).val) t)
  have hcont := continuous_lintegral_of_forall_notMem_eq_zero
    (μ := cayleyMeasure A (skewHermitianLebesgue r))
    (Φ := fun p : W × unitaryGroupOf A ↦ (f ((p.2.val : Matrix (Fin r) (Fin r) ℂ) * σ p.1) : ℝ≥0∞))
    (ENNReal.continuous_coe.comp (f.continuous.comp
      ((continuous_val.comp continuous_snd).matrix_mul (hσW.comp continuous_fst))))
    (fun _ ↦ ENNReal.coe_ne_top) ((isClosedEmbedding_val hAu).isCompact_preimage hL)
    (fun t g hg ↦ by simp only [hzero t g hg, ENNReal.coe_zero])
  have hcont' := (ENNReal.continuous_const_mul (gramFiberKernel_scale_ne_top hAu)).comp hcont
  refine ((continuousOn_iff_continuous_domRestrict.mpr (hcont'.congr ?_)).continuousAt
    (mem_interior_iff_mem_nhds.mp hTW)).continuousWithinAt
  intro t
  have hf : Measurable fun Y ↦ (f Y : ℝ≥0∞) := (ENNReal.continuous_coe.comp f.continuous).measurable
  rw [Set.domRestrict_apply]
  exact (lintegral_gramFiberKernel hσ hf t).symm
end unitaryGroupOf

namespace IsGramSection
open unitaryGroupOf
/-- The kernel disintegrates Lebesgue measure over the domain `V` of the Gram section: for
measurable `K ≥ 0`, the integral of `K` over `{Y | Yᴴ A Y ∈ V}` is the integral over `T ∈ V`, for
`TauCeti.hermitianLebesgue r`, of the integral of `K` against the kernel at `T`. -/
theorem lintegral_eq_lintegral_gramFiberKernel (hσ : IsGramSection A V σ)
    (hA : A.IsHermitian) (hAu : IsUnit A) {K : Matrix (Fin r) (Fin r) ℂ → ℝ≥0∞}
    (hK : Measurable K) :
    ∫⁻ Y in hA.gram ⁻¹' V, K Y =
      ∫⁻ T in V, (∫⁻ Y, K Y ∂gramFiberKernel A σ T) ∂hermitianLebesgue r := by
  rw [hA.preimage_gram, hσ.lintegral_eq hA hAu hK,
    ← lintegral_const_mul' _ _ (gramFiberKernel_scale_ne_top hAu)]
  refine setLIntegral_congr_fun hσ.isOpen.measurableSet fun T _ ↦ ?_
  rw [unitaryGroupOf.lintegral_gramFiberKernel hσ.measurable hK T]
end IsGramSection
end Matrix
