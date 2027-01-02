/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Determinantal.Kernel.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integrals of kernel determinants

The factorial count moments of a determinantal point process with kernel `K` with respect to `μ`
are the integrals `∫_{s 0 × ⋯ × s (n - 1)} det [K (xᵢ, xⱼ)] dμⁿ` of its kernel determinants,
through their real parts. This file evaluates and bounds these integrals for the kernel alone,
with no point process in sight.

* With one index the integral is `∫_{s 0} K x x dμ`, and with two indices it is the iterated
  integral of `K x x K y y - K x y K y x`.
* For an almost everywhere positive semidefinite kernel, Hadamard's inequality bounds the integral
  by `∏ᵢ ∫_{s i} K x x dμ`, so the kernel determinant is integrable over the box when these
  diagonal integrals are finite, and the two-index integral is
  `(∫_B K x x dμ) (∫_{B'} K y y dμ) - ∫_B ∫_{B'} ‖K x y‖² dμ dμ` when the diagonal is integrable on
  `B` and `B'`.

## Main results

* `TauCeti.setLIntegral_ofReal_re_det_fin_one`: the integral with one index.
* `TauCeti.setLIntegral_ofReal_re_det_fin_two`: the integral with two indices.
* `TauCeti.IsAEPSDKernel.setLIntegral_ofReal_re_det_le_prod`: Hadamard's inequality under the
  integral.
* `TauCeti.IsAEPSDKernel.integrableOn_det`: the kernel determinant is integrable over every box on
  whose sides the diagonal has finite integral.
* `TauCeti.IsAEPSDKernel.toReal_setLIntegral_two_point`: the two-index integral in real form.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2.
-/

public section

noncomputable section

open MeasureTheory Matrix Set Function
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- With one index the integral of the kernel determinant over a window is the integral of the
diagonal `K x x` over it. -/
theorem setLIntegral_ofReal_re_det_fin_one (K : S → S → 𝕜) (μ : Measure S)
    (s : Fin 1 → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ y in s 0, ENNReal.ofReal (RCLike.re (K y y)) ∂μ := by
  have he := (measurePreserving_funUnique μ (Fin 1)).symm.restrict_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (univ.pi s)
  refine (he.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det))).symm.trans ?_
  simp [det_unique, Set.preimage, Set.mem_pi, Fin.forall_fin_one]

/-- The integral of the two-point kernel determinant over `s 0 × s 1` is the iterated integral of
`K x x K y y - K x y K y x`. -/
theorem setLIntegral_ofReal_re_det_fin_two {K : S → S → 𝕜} (hK : Measurable (uncurry K))
    (μ : Measure S) [SigmaFinite μ] (s : Fin 2 → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ x in s 0, ∫⁻ y in s 1,
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  have hf : Measurable fun x : Fin 2 → S ↦
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) :=
    (RCLike.continuous_re.measurable.comp (measurable_det_submatrix hK)).ennreal_ofReal
  rw [Measure.restrict_pi_pi,
    ← (measurePreserving_piFinTwo fun i ↦ μ.restrict (s i)).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod _ ?_]
  · simp [Matrix.det_fin_two]
  · exact (hf.comp (MeasurableEquiv.measurable _)).aemeasurable

namespace IsAEPSDKernel

variable {K : S → S → 𝕜} {μ : Measure S}

/-- **Hadamard's inequality under the integral**: for an almost everywhere positive semidefinite
kernel, the integral of the kernel determinant over `s 0 × ⋯ × s (n - 1)` is at most
`∏ᵢ ∫_{s i} K x x dμ`, since `det [K (xᵢ, xⱼ)] ≤ ∏ᵢ K (xᵢ, xᵢ)` at almost every tuple. -/
theorem setLIntegral_ofReal_re_det_le_prod [SigmaFinite μ] (hK : IsAEPSDKernel K μ)
    (hKm : Measurable (uncurry K)) {n : ℕ} (s : Fin n → Set S) :
    ∫⁻ x in univ.pi s,
      ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) ∂(Measure.pi fun _ ↦ μ) ≤
      ∏ i, ∫⁻ x in s i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ := by
  have hdiag : Measurable fun x ↦ ENNReal.ofReal (RCLike.re (K x x)) :=
    (measurable_re_apply_self hKm).ennreal_ofReal
  rw [Measure.restrict_pi_pi,
    ← lintegral_fintype_prod_eq_prod (fun i ↦ μ.restrict (s i)) fun _ ↦ hdiag]
  have hpsd : ∀ᵐ x ∂(Measure.pi fun i ↦ μ.restrict (s i)),
      ((Matrix.of K).submatrix x x).PosSemidef := by
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_of_ae (isAEPSDKernel_iff.1 hK n)
  refine lintegral_mono_ae (hpsd.mono fun x hx ↦ ?_)
  calc ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
      ≤ ENNReal.ofReal (∏ i, RCLike.re (K (x i) (x i))) :=
        ENNReal.ofReal_le_ofReal (by simpa using hx.re_det_le_prod_re_diag)
    _ = ∏ i, ENNReal.ofReal (RCLike.re (K (x i) (x i))) :=
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by simpa using hx.re_apply_self_nonneg i

/-- **Integrability of the kernel determinants**: for an almost everywhere positive semidefinite
measurable kernel, the kernel determinant is integrable over every box `s 0 × ⋯ × s (n - 1)` on
whose sides the diagonal has finite integral, by Hadamard's inequality. -/
theorem integrableOn_det [SigmaFinite μ] (hK : IsAEPSDKernel K μ) (hKm : Measurable (uncurry K))
    {n : ℕ} (s : Fin n → Set S)
    (hfin : ∀ i, ∫⁻ x in s i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    IntegrableOn (fun x : Fin n → S ↦ ((Matrix.of K).submatrix x x).det) (univ.pi s)
      (Measure.pi fun _ ↦ μ) := by
  refine ⟨(measurable_det_submatrix hKm).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  calc ∫⁻ x in univ.pi s, ‖((Matrix.of K).submatrix x x).det‖ₑ ∂(Measure.pi fun _ ↦ μ)
      = ∫⁻ x in univ.pi s, ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
          ∂(Measure.pi fun _ ↦ μ) := by
        refine lintegral_congr_ae
          ((ae_restrict_of_ae (isAEPSDKernel_iff.1 hK n)).mono fun x hx ↦ ?_)
        have hD : ‖((Matrix.of K).submatrix x x).det‖ =
            RCLike.re ((Matrix.of K).submatrix x x).det := by
          simpa using congrArg RCLike.re (RCLike.norm_of_nonneg' hx.det_nonneg)
        simp only [← ofReal_norm, hD]
    _ ≤ ∏ i, ∫⁻ x in s i, ENNReal.ofReal (RCLike.re (K x x)) ∂μ :=
        hK.setLIntegral_ofReal_re_det_le_prod hKm s
    _ < ∞ := ENNReal.prod_lt_top fun i _ ↦ (hfin i).lt_top

/-- The iterated integral of the two-point kernel determinant over `B × B'` in real form, for an
almost everywhere positive semidefinite measurable kernel with integrable diagonal on `B` and
`B'`: it is `(∫_B K x x dμ) (∫_{B'} K y y dμ) - ∫_B ∫_{B'} ‖K x y‖² dμ dμ`. -/
theorem toReal_setLIntegral_two_point [SigmaFinite μ] (hK : IsAEPSDKernel K μ)
    (hKm : Measurable (uncurry K)) {B B' : Set S}
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ)
    (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ) :
    (∫⁻ x in B, ∫⁻ y in B',
        ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ).toReal =
      (∫ x in B, RCLike.re (K x x) ∂μ) * (∫ y in B', RCLike.re (K y y) ∂μ) -
        ∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have hKm' : Measurable fun p : S × S ↦ K p.1 p.2 := hKm
  have hdiag : Measurable fun x ↦ K x x := hKm'.comp measurable_diag
  have hF : Measurable fun p : S × S ↦
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) :=
    RCLike.continuous_re.measurable.comp (((hdiag.comp measurable_fst).mul
      (hdiag.comp measurable_snd)).sub (hKm'.mul (hKm'.comp measurable_swap)))
  have hn : Measurable fun p : S × S ↦ ‖K p.1 p.2‖ ^ 2 := hKm'.norm.pow_const 2
  have hae : ∀ᵐ p ∂(μ.restrict B).prod (μ.restrict B'),
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) =
          RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 ∧
        ‖K p.1 p.2‖ ^ 2 ≤ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae hK.ae_re_det_two_point
  have hprod : Integrable (fun p : S × S ↦ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2))
      ((μ.restrict B).prod (μ.restrict B')) :=
    hBi.mul_prod hB'i
  have hnorm : Integrable (fun p : S × S ↦ ‖K p.1 p.2‖ ^ 2)
      ((μ.restrict B).prod (μ.restrict B')) :=
    hprod.mono' hn.aestronglyMeasurable
      (hae.mono fun p hp ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hp.2)
  have heq : (fun p : S × S ↦ RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1))
      =ᵐ[(μ.restrict B).prod (μ.restrict B')]
        fun p ↦ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 :=
    hae.mono fun p hp ↦ hp.1
  have hnonneg : 0 ≤ᵐ[(μ.restrict B).prod (μ.restrict B')] fun p : S × S ↦
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) :=
    hae.mono fun p hp ↦ (sub_nonneg.2 hp.2).trans_eq hp.1.symm
  rw [← lintegral_prod _ hF.ennreal_ofReal.aemeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hnonneg hF.aestronglyMeasurable,
    integral_congr_ae heq, integral_sub hprod hnorm,
    integral_prod_mul (fun x ↦ RCLike.re (K x x)) fun y ↦ RCLike.re (K y y),
    integral_prod _ hnorm]

end IsAEPSDKernel

end TauCeti
