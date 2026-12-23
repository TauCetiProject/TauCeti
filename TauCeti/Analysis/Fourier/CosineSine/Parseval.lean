/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.CosineSine
public import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Basic.Real.Sign
import TauCeti.MeasureTheory.Function.LpSeminorm.HalfLine
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Parseval identities for the Fourier cosine and sine transforms

For functions on the positive half-line in `L¹ ∩ L²`, both transforms are square integrable
and preserve the `L²` inner product on that half-line. The identities follow from
`MeasureTheory.Integrable.integral_inner_fourier_fourier` on the real line, using even and odd
extensions respectively.

## References

* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed.,
  (2.14.9), p. 102, and (2.14.12), p. 103, with the normalization of `fourierCos` and
  `fourierSin`.
-/

public section

open MeasureTheory Set Complex TauCeti
open scoped FourierTransform ComplexConjugate ComplexInnerProductSpace

namespace MeasureTheory.IntegrableOn

variable {f g : ℝ → ℂ}

private theorem integral_Ioi_eq_of_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (heven : Function.Even F) (h : ∫ x, F x = ∫ x, G |x|) :
    ∫ x in Ioi (0 : ℝ), F x = ∫ x in Ioi (0 : ℝ), G x := by
  have hfold := setIntegral_setOf_nonneg_of_even (μ := volume) (.of_forall heven)
    (g := id) measurable_id.aemeasurable (.of_forall fun _ ↦ rfl)
    (measure_singleton (0 : ℝ))
  change ∫ x in Ici (0 : ℝ), F x = _ at hfold
  rwa [integral_Ici_eq_integral_Ioi, h, integral_comp_abs_eq_two_smul,
    inv_smul_smul₀ two_ne_zero] at hfold

/-- The Fourier cosine transform of a function in `L¹ ∩ L²` on `(0, ∞)` is square integrable
on the real line. -/
theorem memLp_fourierCos_two (hf : IntegrableOn f (Ioi 0))
    (hf₂ : MemLp f 2 (volume.restrict (Ioi 0))) : MemLp (fourierCos f) 2 := by
  rw [funext (fourierCos_eq_fourier hf)]
  exact (MeasureTheory.integrable_comp_abs hf).memLp_fourier_two
    (hf₂.comp_abs (measure_singleton 0))

/-- The Fourier sine transform of a function in `L¹ ∩ L²` on `(0, ∞)` is square integrable
on the real line. -/
theorem memLp_fourierSin_two (hf : IntegrableOn f (Ioi 0))
    (hf₂ : MemLp f 2 (volume.restrict (Ioi 0))) : MemLp (fourierSin f) 2 := by
  rw [funext (fourierSin_eq_fourier hf)]
  have he : Integrable (fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) := by
    simpa only [real_smul] using hf.integrable_sign_smul_comp_abs
  exact (he.memLp_fourier_two (by simpa only [real_smul] using hf₂.sign_smul_comp_abs)).const_mul I

/-- **Parseval's identity for the Fourier cosine transform** on `L¹ ∩ L²` of the positive
half-line. -/
theorem integral_fourierCos_mul_conj (hf : IntegrableOn f (Ioi 0))
    (hf₂ : MemLp f 2 (volume.restrict (Ioi 0))) (hg : IntegrableOn g (Ioi 0))
    (hg₂ : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ ξ in Ioi (0 : ℝ), fourierCos f ξ * conj (fourierCos g ξ) =
      ∫ x in Ioi (0 : ℝ), f x * conj (g x) := by
  have h := (MeasureTheory.integrable_comp_abs hg).integral_inner_fourier_fourier
    (hg₂.comp_abs (measure_singleton 0)) (MeasureTheory.integrable_comp_abs hf)
    (hf₂.comp_abs (measure_singleton 0))
  simp only [RCLike.inner_apply, ← fourierCos_eq_fourier hf, ← fourierCos_eq_fourier hg] at h
  exact integral_Ioi_eq_of_even (fun ξ ↦ by simp) h

/-- **Parseval's identity for the Fourier sine transform** on `L¹ ∩ L²` of the positive
half-line. -/
theorem integral_fourierSin_mul_conj (hf : IntegrableOn f (Ioi 0))
    (hf₂ : MemLp f 2 (volume.restrict (Ioi 0))) (hg : IntegrableOn g (Ioi 0))
    (hg₂ : MemLp g 2 (volume.restrict (Ioi 0))) :
    ∫ ξ in Ioi (0 : ℝ), fourierSin f ξ * conj (fourierSin g ξ) =
      ∫ x in Ioi (0 : ℝ), f x * conj (g x) := by
  have hf' : Integrable (fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) := by
    simpa only [real_smul] using hf.integrable_sign_smul_comp_abs
  have hg' : Integrable (fun x : ℝ ↦ (Real.sign x : ℂ) * g |x|) := by
    simpa only [real_smul] using hg.integrable_sign_smul_comp_abs
  have h := hg'.integral_inner_fourier_fourier
    (by simpa only [real_smul] using hg₂.sign_smul_comp_abs) hf'
    (by simpa only [real_smul] using hf₂.sign_smul_comp_abs)
  have hleft : (∫ ξ, fourierSin f ξ * conj (fourierSin g ξ)) =
      ∫ ξ, ⟪𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * g |x|) ξ,
        𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) ξ⟫ := by
    apply integral_congr_ae
    filter_upwards with ξ
    rw [fourierSin_eq_fourier hf, fourierSin_eq_fourier hg]
    simpa only [RCLike.inner_apply, smul_eq_mul] using
      inner_smul_smul_of_norm_eq_one Complex.norm_I
        (𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * g |x|) ξ)
        (𝓕 (fun x : ℝ ↦ (Real.sign x : ℂ) * f |x|) ξ)
  have hright : (∫ x, ⟪(Real.sign x : ℂ) * g |x|, (Real.sign x : ℂ) * f |x|⟫) =
      ∫ x, f |x| * conj (g |x|) := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    have hnorm : ‖(Real.sign x : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_sign_of_ne_zero hx]
    simpa only [RCLike.inner_apply, smul_eq_mul] using
      inner_smul_smul_of_norm_eq_one hnorm (g |x|) (f |x|)
  rw [← hleft, hright] at h
  exact integral_Ioi_eq_of_even (fun ξ ↦ by simp) h

end MeasureTheory.IntegrableOn
