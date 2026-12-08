/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# From mean representations to the K-method

Splitting an intersection-valued mean representation at a positive scale bounds the
K-functional by a prefix integral in the first endpoint and a tail integral in the second.
The weighted Hardy inequalities then control the K-method norm by the two weighted norms
of a representation with the same exponent. Taking the infimum over representations gives
the continuous inclusion of the diagonal second mean domain into the K-method domain.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [CompleteSpace X₀] [CompleteSpace X₁]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {u : ℝ → C.inter} {x : C.SumSpace}

/-- Splitting a mean representation over a measurable set gives a decomposition in the two
endpoints, bounded by the corresponding integrals of endpoint norms. The right side may be
infinite; no global endpoint integrability is required. -/
theorem IsMeanRepresentation.ofReal_kFunctional_le (hu : C.IsMeanRepresentation u x)
    {t : ℝ} (ht : 0 < t) {s : Set ℝ} (hs : MeasurableSet s) :
    ENNReal.ofReal (C.kFunctional t x) ≤
      (∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
        ENNReal.ofReal t * ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  by_cases hfin : (∫⁻ r in s, ‖C.interFst (u r)‖ₑ ∂multHaar) +
      ENNReal.ofReal t * ∫⁻ r in sᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar = ∞
  · rw [hfin]; exact le_top
  have h₀ : IntegrableOn (fun r ↦ C.interFst (u r)) s multHaar :=
    ⟨C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 (ENNReal.add_ne_top.1 hfin).1)⟩
  have h₁ : IntegrableOn (fun r ↦ C.interSnd (u r)) sᶜ multHaar :=
    ⟨C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable.restrict,
      hasFiniteIntegral_iff_eNorm.2 (ENNReal.lt_top_of_mul_ne_top_right
        (ENNReal.add_ne_top.1 hfin).2 (ENNReal.ofReal_pos.2 ht).ne')⟩
  have hdecomp :
      C.fstToSum (∫ r in s, C.interFst (u r) ∂multHaar) +
        C.sndToSum (∫ r in sᶜ, C.interSnd (u r) ∂multHaar) = x := by
    have hfst := (C.fstToSum.restrictScalars ℝ).integral_comp_comm h₀
    have hsnd := (C.sndToSum.restrictScalars ℝ).integral_comp_comm h₁
    simp only [ContinuousLinearMap.coe_restrictScalars', ← C.fstToSum_interFst] at hfst hsnd
    rw [← hfst, ← hsnd]
    exact (integral_add_compl hs hu.integrable).trans hu.integral_eq
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ ‖∫ r in s, C.interFst (u r) ∂multHaar‖ₑ +
          ENNReal.ofReal t * ‖∫ r in sᶜ, C.interSnd (u r) ∂multHaar‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (kFunctional_le ht.le hdecomp)
    _ ≤ _ := add_le_add (eNorm_integral_le_lintegral_eNorm _)
      (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _)

/-- The K-functional is bounded by the prefix integral of the first endpoint norm and the
tail integral of the second endpoint norm of any mean representation. -/
theorem IsMeanRepresentation.ofReal_kFunctional_le_prefix_add_tail
    (hu : C.IsMeanRepresentation u x) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (C.kFunctional t x) ≤
      (∫⁻ r in Ioc 0 t, ‖C.interFst (u r)‖ₑ ∂multHaar) +
        ENNReal.ofReal t * ∫⁻ r in Ici t, ‖C.interSnd (u r)‖ₑ ∂multHaar := by
  have hprefix : (Iic t : Set ℝ) =ᵐ[multHaar] Ioc 0 t :=
    ae_pos_multHaar.mono fun r hr ↦ by simp [hr]
  calc ENNReal.ofReal (C.kFunctional t x)
      ≤ (∫⁻ r in Iic t, ‖C.interFst (u r)‖ₑ ∂multHaar) +
          ENNReal.ofReal t * ∫⁻ r in (Iic t)ᶜ, ‖C.interSnd (u r)‖ₑ ∂multHaar :=
        hu.ofReal_kFunctional_le ht measurableSet_Iic
    _ ≤ _ := by
      rw [setLIntegral_congr hprefix, compl_Iic]
      exact add_le_add le_rfl (mul_le_mul_right (lintegral_mono_set (μ := multHaar)
        (f := fun r ↦ ‖C.interSnd (u r)‖ₑ) Ioi_subset_Ici_self) _)

/-- A mean representation with a common exponent `p ≥ 1` controls the K-method norm by
`θ⁻¹` times its first weighted norm plus `(1 - θ)⁻¹` times its second weighted norm.
This includes `p = ∞` and allows either weighted norm to be infinite. -/
theorem IsMeanRepresentation.kMethodENorm_le (hu : C.IsMeanRepresentation u x)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal θ⁻¹ * C.meanENormFst θ p u +
      ENNReal.ofReal (1 - θ)⁻¹ * C.meanENormSnd θ p u := by
  let P := fun t ↦ ENNReal.ofReal (t ^ (-θ)) *
    ∫⁻ r in Ioc 0 t, ‖C.interFst (u r)‖ₑ ∂multHaar
  let Q := fun t ↦ ENNReal.ofReal (t ^ (1 - θ)) *
    ∫⁻ r in Ici t, ‖C.interSnd (u r)‖ₑ ∂multHaar
  have hfst : eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (-θ)) * ‖C.interFst (u r)‖ₑ) p multHaar =
      C.meanENormFst θ p u := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    rw [meanENormFst_def]
    exact eLpNorm_ofReal (fun r ↦ r ^ (-θ) * ‖C.interFst (u r)‖)
      (ae_pos_multHaar.mono fun r hr ↦ by positivity)
  have hsnd : eLpNorm (fun r ↦ ENNReal.ofReal (r ^ (1 - θ)) * ‖C.interSnd (u r)‖ₑ) p multHaar =
      C.meanENormSnd θ p u := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
    rw [meanENormSnd_def]
    exact eLpNorm_ofReal (fun r ↦ r ^ (1 - θ) * ‖C.interSnd (u r)‖)
      (ae_pos_multHaar.mono fun r hr ↦ by positivity)
  calc C.kMethodENorm θ p x ≤ eLpNorm (P + Q) p multHaar := by
        rw [kMethodENorm_def]
        apply eLpNorm_mono_eNorm_ae (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x)
        filter_upwards [ae_pos_multHaar] with t ht
        have hpow : t ^ (-θ) * t = t ^ (1 - θ) := by
          rw [← Real.rpow_add_one ht.ne']
          congr 1
          ring
        simpa [P, Q, eNorm_mul, Real.eNorm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.eNorm_of_nonneg (kFunctional_nonneg ht.le), mul_add, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), hpow] using
          mul_le_mul_right (hu.ofReal_kFunctional_le_prefix_add_tail ht)
            (ENNReal.ofReal (t ^ (-θ)))
    _ ≤ eLpNorm P p multHaar + eLpNorm Q p multHaar := eLpNorm_add_le hp
    _ ≤ _ := by
      exact add_le_add
        ((eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hθ.1 hp
          (C.interFst.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm).trans_eq
            (congrArg (ENNReal.ofReal θ⁻¹ * ·) hfst))
        ((eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le (sub_pos.2 hθ.2) hp
          (C.interSnd.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).eNorm).trans_eq
            (congrArg (ENNReal.ofReal (1 - θ)⁻¹ * ·) hsnd))

/-- The K-method norm is controlled by the diagonal second mean, uniformly over all
`1 ≤ p ≤ ∞`, with constant `θ⁻¹ + (1 - θ)⁻¹`. -/
theorem kMethodENorm_le_secondMean (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (x : C.SumSpace) :
    C.kMethodENorm θ p x ≤ ENNReal.ofReal (θ⁻¹ + (1 - θ)⁻¹) * C.secondMean θ p p x := by
  have hθ1 : 0 < 1 - θ := sub_pos.2 hθ.2
  have hpos : 0 < θ⁻¹ + (1 - θ)⁻¹ := add_pos (inv_pos.2 hθ.1) (inv_pos.2 hθ1)
  rw [secondMean_def, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hpos).ne'
    ENNReal.ofReal_ne_top]
  refine le_iInf fun u ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hu ↦ (hu.kMethodENorm_le hθ hp).trans ?_
  rw [ENNReal.ofReal_add (inv_nonneg.2 hθ.1.le) (inv_nonneg.2 hθ1.le), add_mul]
  exact add_le_add (mul_le_mul_right (le_max_left _ _) _)
    (mul_le_mul_right (le_max_right _ _) _)

/-- Finite diagonal second mean implies membership in the real K-method space, including
at the infinite exponent. -/
theorem mem_kMethod_of_secondMean_lt_top (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hx : C.secondMean θ p p x < ∞) : x ∈ C.kMethod θ p :=
  mem_kMethod_iff.2 ((kMethodENorm_le_secondMean hθ hp x).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx))

end TauCeti.CompatibleCouple
