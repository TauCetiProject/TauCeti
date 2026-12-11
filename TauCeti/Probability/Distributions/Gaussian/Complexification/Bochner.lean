/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Coordinates of Gaussian-valued Bochner spaces

The real and imaginary coordinate maps identify `Lᵖ(μ; GaussianComplexification p X)`
algebraically with the complexification of `Lᵖ(μ; X)`, through the complex-linear equivalence
`MeasureTheory.Lp.gaussianComplexificationEquiv`. In these coordinates the Bochner norm is the
`Lᵖ` norm of the pointwise Gaussian norm of the two real coordinates
(`MeasureTheory.Lp.eNorm_eq_eLpNorm_gaussianPairNorm`). The norm-preserving complexification of
real operators in `Complexification/Operator.lean` is built on these two facts.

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

/-! The fibre identities between the coordinate maps and the real inclusion, from which the
`Lᵖ` identities below follow by `ContinuousLinearMap.compLp_compLp`. -/

private theorem gaussianRe_comp_gaussianReal :
    gaussianRe ∘L (gaussianReal (p := p) (X := X)).toContinuousLinearMap = .id ℝ X := by
  ext x; simp

private theorem gaussianIm_comp_gaussianReal :
    gaussianIm ∘L (gaussianReal (p := p) (X := X)).toContinuousLinearMap = 0 := by
  ext x; simp

private theorem gaussianRe_comp_I_smul_gaussianReal :
    gaussianRe ∘L (Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap) = 0 := by
  ext x; simp

private theorem gaussianIm_comp_I_smul_gaussianReal :
    gaussianIm ∘L (Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap) =
      .id ℝ X := by
  ext x; simp

private theorem gaussianReal_comp_add_I_smul_gaussianReal_comp :
    (gaussianReal (p := p) (X := X)).toContinuousLinearMap ∘L gaussianRe +
      (Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap) ∘L gaussianIm =
      .id ℝ _ := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simpa using GaussianComplexification.re_add_I_smul_im z

private theorem gaussianRe_comp_smul (c : ℂ) :
    gaussianRe ∘L (c • .id ℝ (GaussianComplexification p X)) =
      c.re • gaussianRe + (-c.im) • gaussianIm :=
  ContinuousLinearMap.ext fun z ↦
    (GaussianComplexification.reCLM_complex_smul z c).trans (by simp [sub_eq_add_neg])

private theorem gaussianIm_comp_smul (c : ℂ) :
    gaussianIm ∘L (c • .id ℝ (GaussianComplexification p X)) =
      c.im • gaussianRe + c.re • gaussianIm :=
  ContinuousLinearMap.ext fun z ↦
    (GaussianComplexification.imCLM_complex_smul z c).trans (by simp)

/-- The bundled real inclusion of `Lᵖ` is postcomposition with the fibre inclusion. -/
private theorem gaussianReal_compLpₗᵢ_eq (f : Lp X p μ) :
    (gaussianReal (p := p)).compLpₗᵢ p μ f =
      (gaussianReal (p := p)).toContinuousLinearMap.compLp f :=
  congr($(LinearIsometry.toContinuousLinearMap_compLpₗᵢ p μ (gaussianReal (p := p) (X := X))) f)

/-- Assembling two real classes `a + I • b` as a single postcomposition. -/
private theorem assemble_eq_compLp (a b : Lp X p μ) :
    (gaussianReal (p := p)).compLpₗᵢ p μ a + Complex.I • (gaussianReal (p := p)).compLpₗᵢ p μ b =
      (gaussianReal (p := p)).toContinuousLinearMap.compLp a +
        (Complex.I • (gaussianReal (p := p) (X := X)).toContinuousLinearMap).compLp b := by
  rw [ContinuousLinearMap.smul_compLp, gaussianReal_compLpₗᵢ_eq, gaussianReal_compLpₗᵢ_eq]

private theorem gaussianRe_compLp_assemble (a b : Lp X p μ) :
    gaussianRe.compLp ((gaussianReal (p := p)).compLpₗᵢ p μ a +
      Complex.I • (gaussianReal (p := p)).compLpₗᵢ p μ b) = a := by
  rw [assemble_eq_compLp, ContinuousLinearMap.compLp_add, ContinuousLinearMap.compLp_compLp,
    ContinuousLinearMap.compLp_compLp, gaussianRe_comp_gaussianReal,
    gaussianRe_comp_I_smul_gaussianReal, ContinuousLinearMap.id_compLp,
    ContinuousLinearMap.zero_compLp, add_zero]

private theorem gaussianIm_compLp_assemble (a b : Lp X p μ) :
    gaussianIm.compLp ((gaussianReal (p := p)).compLpₗᵢ p μ a +
      Complex.I • (gaussianReal (p := p)).compLpₗᵢ p μ b) = b := by
  rw [assemble_eq_compLp, ContinuousLinearMap.compLp_add, ContinuousLinearMap.compLp_compLp,
    ContinuousLinearMap.compLp_compLp, gaussianIm_comp_gaussianReal,
    gaussianIm_comp_I_smul_gaussianReal, ContinuousLinearMap.id_compLp,
    ContinuousLinearMap.zero_compLp, zero_add]

private theorem assemble_coordinates (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianReal (p := p)).compLpₗᵢ p μ (gaussianRe.compLp f) +
      Complex.I • (gaussianReal (p := p)).compLpₗᵢ p μ (gaussianIm.compLp f) = f := by
  rw [assemble_eq_compLp, ContinuousLinearMap.compLp_compLp, ContinuousLinearMap.compLp_compLp,
    ← ContinuousLinearMap.add_compLp, gaussianReal_comp_add_I_smul_gaussianReal_comp,
    ContinuousLinearMap.id_compLp]

/-- A complex scalar multiple is postcomposition with the real-linear scalar map. -/
private theorem complex_smul_eq_compLp (c : ℂ) (f : Lp (GaussianComplexification p X) p μ) :
    c • f = (c • ContinuousLinearMap.id ℝ (GaussianComplexification p X)).compLp f := by
  rw [ContinuousLinearMap.smul_compLp, ContinuousLinearMap.id_compLp]

/-- The coordinate identification of Gaussian-valued `Lᵖ` with the algebraic complexification
of `Lᵖ` with the real fibre `X`. The source has the Bochner norm with Gaussian fibre norm;
the target is used only as an algebraic complex vector space. -/
def gaussianComplexificationEquiv :
    Lp (GaussianComplexification p X) p μ ≃ₗ[ℂ] Complexification (Lp X p μ) where
  toFun f := ⟨gaussianRe.compLp f, gaussianIm.compLp f⟩
  invFun z := (gaussianReal (p := p) (X := X)).compLpₗᵢ p μ z.re +
    Complex.I • (gaussianReal (p := p) (X := X)).compLpₗᵢ p μ z.im
  left_inv := assemble_coordinates
  right_inv z :=
    Complexification.ext (gaussianRe_compLp_assemble z.re z.im)
      (gaussianIm_compLp_assemble z.re z.im)
  map_add' f g := by
    ext <;> simp [ContinuousLinearMap.compLp_add]
  map_smul' c f := by
    apply Complexification.ext <;>
      simp only [Complexification.smul_re, Complexification.smul_im, RingHom.id_apply] <;>
      rw [complex_smul_eq_compLp, ContinuousLinearMap.compLp_compLp]
    · rw [gaussianRe_comp_smul, ContinuousLinearMap.add_compLp, ContinuousLinearMap.smul_compLp,
        ContinuousLinearMap.smul_compLp, neg_smul, ← sub_eq_add_neg]
    · rw [gaussianIm_comp_smul, ContinuousLinearMap.add_compLp, ContinuousLinearMap.smul_compLp,
        ContinuousLinearMap.smul_compLp]

@[simp] theorem gaussianComplexificationEquiv_re (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianComplexificationEquiv f).re = gaussianRe.compLp f := (rfl)

@[simp] theorem gaussianComplexificationEquiv_im (f : Lp (GaussianComplexification p X) p μ) :
    (gaussianComplexificationEquiv f).im = gaussianIm.compLp f := (rfl)

/-- The inverse coordinate identification assembles the real and imaginary `Lᵖ` classes. -/
theorem gaussianComplexificationEquiv_symm_apply (z : Complexification (Lp X p μ)) :
    gaussianComplexificationEquiv.symm z =
      (gaussianReal (p := p) (X := X)).compLpₗᵢ p μ z.re +
      Complex.I • (gaussianReal (p := p) (X := X)).compLpₗᵢ p μ z.im := (rfl)

/-- The real inclusion of `Lᵖ` corresponds to the real algebraic inclusion. -/
@[simp] theorem gaussianComplexificationEquiv_ofRealLI_compLpₗᵢ (f : Lp X p μ) :
    gaussianComplexificationEquiv ((gaussianReal (p := p)).compLpₗᵢ p μ f) =
      Complexification.ofReal f := by
  apply Complexification.ext <;>
    simp only [gaussianComplexificationEquiv_re, gaussianComplexificationEquiv_im,
      Complexification.ofReal_re, Complexification.ofReal_im] <;>
    rw [gaussianReal_compLpₗᵢ_eq, ContinuousLinearMap.compLp_compLp]
  · rw [gaussianRe_comp_gaussianReal, ContinuousLinearMap.id_compLp]
  · rw [gaussianIm_comp_gaussianReal, ContinuousLinearMap.zero_compLp]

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

namespace TauCeti.GaussianComplexification

open ContinuousLinearMap

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace S] {μ : Measure S}

/-- The real coordinate of a complex elementary tensor is the difference of two real tensors. -/
@[simp] theorem reCLM_compLp_toSpanSingleton (z : GaussianComplexification p X) (φ : Lp ℂ q μ) :
    reCLM.compLp ((toSpanSingleton ℂ z).compLp φ) =
      (toSpanSingleton ℝ (reCLM z)).compLp (Complex.reCLM.compLp φ) -
        (toSpanSingleton ℝ (imCLM z)).compLp (Complex.imCLM.compLp φ) := by
  have h : reCLM ∘L ((toSpanSingleton ℂ z).restrictScalars ℝ) =
      (toSpanSingleton ℝ (reCLM z)) ∘L Complex.reCLM +
        (-1 : ℝ) • ((toSpanSingleton ℝ (imCLM z)) ∘L Complex.imCLM) := by
    ext c
    simp [sub_eq_add_neg]
  -- Restricting scalars leaves the function used by postcomposition unchanged.
  have hφ : (toSpanSingleton ℂ z).compLp φ =
      ((toSpanSingleton ℂ z).restrictScalars ℝ).compLp φ := by
    rfl
  rw [hφ, compLp_compLp, h,
    add_compLp, smul_compLp, ← compLp_compLp, ← compLp_compLp, neg_one_smul,
    sub_eq_add_neg]

/-- The imaginary coordinate of a complex elementary tensor is the sum of two real tensors. -/
@[simp] theorem imCLM_compLp_toSpanSingleton (z : GaussianComplexification p X) (φ : Lp ℂ q μ) :
    imCLM.compLp ((toSpanSingleton ℂ z).compLp φ) =
      (toSpanSingleton ℝ (reCLM z)).compLp (Complex.imCLM.compLp φ) +
        (toSpanSingleton ℝ (imCLM z)).compLp (Complex.reCLM.compLp φ) := by
  have h : imCLM ∘L ((toSpanSingleton ℂ z).restrictScalars ℝ) =
      (toSpanSingleton ℝ (reCLM z)) ∘L Complex.imCLM +
        (toSpanSingleton ℝ (imCLM z)) ∘L Complex.reCLM := by
    ext c
    simp
  -- Restricting scalars leaves the function used by postcomposition unchanged.
  have hφ : (toSpanSingleton ℂ z).compLp φ =
      ((toSpanSingleton ℂ z).restrictScalars ℝ).compLp φ := by
    rfl
  rw [hφ, compLp_compLp, h,
    add_compLp, ← compLp_compLp, ← compLp_compLp]

end TauCeti.GaussianComplexification
