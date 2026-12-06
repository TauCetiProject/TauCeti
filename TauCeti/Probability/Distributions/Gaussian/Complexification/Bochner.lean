/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Gaussian complexification of operators on Bochner spaces

The real and imaginary coordinate maps identify `Lᵖ(μ; GaussianComplexification p X)`
algebraically with the complexification of `Lᵖ(μ; X)`. This makes coordinatewise extension
available as a complex-linear operator. Gaussian averaging shows that it preserves the norm
of a bounded real operator, including an operator defined on a real subspace of `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (complexification of operators on Bochner spaces).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

open TauCeti
open TauCeti.GaussianComplexification renaming reCLM → gaussianRe
open TauCeti.GaussianComplexification renaming imCLM → gaussianIm
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal

namespace MeasureTheory.Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Type*} [MeasurableSpace S] {μ : Measure S}

private theorem assemble_coordinates (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianReal (p := p)).toContinuousLinearMap.compLp (gaussianRe.compLp f) +
      Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp
        (gaussianIm.compLp f) = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp
    (gaussianRe.compLp f))
      (Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp
        (gaussianIm.compLp f)),
    Lp.coeFn_smul Complex.I ((gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp
      (gaussianIm.compLp f)),
    (gaussianReal (p := p) (X := X)).toContinuousLinearMap.coeFn_compLp (gaussianRe.compLp f),
    (gaussianReal (p := p) (X := X)).toContinuousLinearMap.coeFn_compLp (gaussianIm.compLp f),
    gaussianRe.coeFn_compLp f, gaussianIm.coeFn_compLp f] with s ha hs hr hi hfr hfi
  simpa only [ha, hs, Pi.add_apply, Pi.smul_apply, hr, hi, hfr, hfi,
    LinearIsometry.coe_toContinuousLinearMap] using GaussianComplexification.re_add_I_smul_im (f s)

private theorem coordinates_assemble (z : Complexification (Lp X p μ)) :
    (⟨gaussianRe.compLp ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
        Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      gaussianIm.compLp ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
        Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im)⟩ :
        Complexification (Lp X p μ)) = z := by
  apply Complexification.ext
  · -- Expose the real record coordinate before comparing Lᵖ representatives.
    change gaussianRe.compLp ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
      Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im) = z.re
    apply Lp.ext
    filter_upwards [(gaussianRe (p := p) (X := X)).coeFn_compLp
        ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
          Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      Lp.coeFn_add ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re)
        (Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      Lp.coeFn_smul Complex.I ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      (gaussianReal (p := p)).toContinuousLinearMap.coeFn_compLp z.re,
      (gaussianReal (p := p)).toContinuousLinearMap.coeFn_compLp z.im] with s hr ha hs hf hg
    simp only [hr, ha, Pi.add_apply, hs, Pi.smul_apply, hf, hg,
      LinearIsometry.coe_toContinuousLinearMap]
    simp
  · -- Expose the imaginary record coordinate before comparing Lᵖ representatives.
    change gaussianIm.compLp ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
      Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im) = z.im
    apply Lp.ext
    filter_upwards [(gaussianIm (p := p) (X := X)).coeFn_compLp
        ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re +
          Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      Lp.coeFn_add ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.re)
        (Complex.I • (gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      Lp.coeFn_smul Complex.I ((gaussianReal (p := p)).toContinuousLinearMap.compLp z.im),
      (gaussianReal (p := p)).toContinuousLinearMap.coeFn_compLp z.re,
      (gaussianReal (p := p)).toContinuousLinearMap.coeFn_compLp z.im] with s hi ha hs hf hg
    simp only [hi, ha, Pi.add_apply, hs, Pi.smul_apply, hf, hg,
      LinearIsometry.coe_toContinuousLinearMap]
    simp

/-- The coordinate identification of Gaussian-valued `Lᵖ` with the algebraic complexification
of `Lᵖ` with the real fibre `X`. The source has the Bochner norm with Gaussian fibre norm;
the target is used only as an algebraic complex vector space. -/
def gaussianComplexificationEquiv :
    Lp (GaussianComplexification p X) p μ ≃ₗ[ℂ] Complexification (Lp X p μ) where
  toFun f := ⟨gaussianRe.compLp f, gaussianIm.compLp f⟩
  invFun z := (gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp z.re +
    Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp z.im
  left_inv := assemble_coordinates
  right_inv := coordinates_assemble
  map_add' f g := by
    ext <;> simp [ContinuousLinearMap.compLp_add]
  map_smul' c f := by
    apply Complexification.ext <;>
      simp only [Complexification.smul_re, Complexification.smul_im, RingHom.id_apply]
    all_goals apply Lp.ext
    all_goals
      filter_upwards [gaussianRe.coeFn_compLp (c • f), gaussianIm.coeFn_compLp (c • f),
        gaussianRe.coeFn_compLp f, gaussianIm.coeFn_compLp f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c.re (gaussianRe.compLp f), Lp.coeFn_smul c.im (gaussianIm.compLp f),
        Lp.coeFn_smul c.im (gaussianRe.compLp f), Lp.coeFn_smul c.re (gaussianIm.compLp f),
        Lp.coeFn_sub (c.re • gaussianRe.compLp f) (c.im • gaussianIm.compLp f),
        Lp.coeFn_add (c.im • gaussianRe.compLp f) (c.re • gaussianIm.compLp f)]
        with s hr hi hfr hfi hs hrr hii hir hri hsub hadd
      simp only [hr, hi, hs, hsub, hadd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        hrr, hii, hir, hri, hfr, hfi, GaussianComplexification.reCLM_complex_smul,
        GaussianComplexification.imCLM_complex_smul]

@[simp] theorem gaussianComplexificationEquiv_re (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianComplexificationEquiv f).re = gaussianRe.compLp f := (rfl)

@[simp] theorem gaussianComplexificationEquiv_im (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianComplexificationEquiv f).im = gaussianIm.compLp f := (rfl)

/-- The inverse coordinate identification assembles the real and imaginary `Lᵖ` classes. -/
theorem gaussianComplexificationEquiv_symm_apply (z : Complexification (Lp X p μ)) :
    gaussianComplexificationEquiv.symm z =
      (gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp z.re +
      Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap.compLp z.im := (rfl)

/-- The real inclusion of `Lᵖ` corresponds to the real algebraic inclusion. -/
@[simp] theorem gaussianComplexificationEquiv_compLp_ofReal (f : Lp X p μ) :
    gaussianComplexificationEquiv ((gaussianReal (p := p)).toContinuousLinearMap.compLp f) =
      Complexification.ofReal f := by
  apply Complexification.ext <;>
    simp only [gaussianComplexificationEquiv_re, gaussianComplexificationEquiv_im,
      Complexification.ofReal_re, Complexification.ofReal_im]
  all_goals apply Lp.ext
  all_goals
    filter_upwards [gaussianRe.coeFn_compLp
        ((gaussianReal (p := p)).toContinuousLinearMap.compLp f),
      gaussianIm.coeFn_compLp
        ((gaussianReal (p := p)).toContinuousLinearMap.compLp f),
      (gaussianReal (p := p)).toContinuousLinearMap.coeFn_compLp f,
      Lp.coeFn_zero X p μ]
      with s hr hi hf hz
    simp only [hr, hi, hf, hz, LinearIsometry.coe_toContinuousLinearMap, Pi.zero_apply]
    simp

/-- The Bochner norm is the `Lᵖ` norm of the Gaussian norm of the two real coordinates. -/
theorem eNorm_eq_eLpNorm_gaussianPairNorm (f : Lp (GaussianComplexification p X) p μ) :
    ‖f‖ₑ = eLpNorm (fun s ↦ Complexification.gaussianPairNorm p
      (⟨(gaussianComplexificationEquiv f).re s, (gaussianComplexificationEquiv f).im s⟩ :
        Complexification X)) p μ := by
  rw [Lp.eNorm_def, ← eLpNorm_norm f (Lp.aestronglyMeasurable f)]
  apply eLpNorm_congr_ae
  filter_upwards [gaussianRe.coeFn_compLp f, gaussianIm.coeFn_compLp f] with s hr hi
  simp only [gaussianComplexificationEquiv_re, gaussianComplexificationEquiv_im, hr, hi,
    GaussianComplexification.reCLM_apply, GaussianComplexification.imCLM_apply,
    GaussianComplexification.norm_def]

end MeasureTheory.Lp
