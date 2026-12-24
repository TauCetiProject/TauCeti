/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Periodic.Conjugation
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Transference
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Algebra
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Real periodic Hilbert transforms

The periodic Hilbert multiplier on the Gaussian complexification of a real Banach space
restricts to a real operator with the same norm. Its square is the constant mean minus the
identity. For `1 < p < ∞`, its norm equals the line Hilbert multiplier norm on the Gaussian
complexification, and restricting the real periodic operator to mean-zero inputs preserves
its norm. All constants refer to the Gaussian complexification at the same exponent `p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1, 5.2–5.4 and 5.7.
-/

public noncomputable section

open MeasureTheory TauCeti
open AddCircle (haarAddCircle)
open Int (periodicHilbertSymbol)
open GaussianComplexification renaming ofRealLI → gaussianReal
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- The real restriction of a periodic Hilbert multiplier squares to the constant mean minus
the identity, including on inputs with nonzero mean. -/
theorem apply_apply_eq_const_integral_sub_of_real_periodicHilbert
    {a : ℝ} [Fact (0 < a)]
    (H : Lp X p (haarAddCircle (T := a)) →L[ℝ]
      Lp X p (haarAddCircle (T := a)))
    (T : Lp (GaussianComplexification p X) p (haarAddCircle (T := a)) →L[ℂ]
      Lp (GaussianComplexification p X) p (haarAddCircle (T := a)))
    (hT : ∀ f n, AddCircle.fourierCoeff (T f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (hH : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p haarAddCircle f) =
      (gaussianReal (p := p)).compLpₗᵢ p haarAddCircle (H f))
    (f : Lp X p (haarAddCircle (T := a))) :
    H (H f) = Lp.const p haarAddCircle (∫ x, f x ∂haarAddCircle) - f := by
  let J : Lp X p (haarAddCircle (T := a)) →ₗᵢ[ℝ]
      Lp (GaussianComplexification p X) p (haarAddCircle (T := a)) :=
    (gaussianReal (p := p)).compLpₗᵢ p haarAddCircle
  have hmean : (∫ x, J f x ∂haarAddCircle) =
      gaussianReal (p := p) (∫ x, f x ∂haarAddCircle) := by
    rw [integral_congr_ae ((gaussianReal (p := p)).coeFn_compLpₗᵢ f)]
    exact (gaussianReal (p := p)).toContinuousLinearMap.integral_comp_comm
      ((Lp.memLp f).integrable Fact.out)
  have hconst (x : X) : J (Lp.const p haarAddCircle x) =
      Lp.const p haarAddCircle (gaussianReal (p := p) x) := by
    apply Lp.ext
    filter_upwards [(gaussianReal (p := p)).coeFn_compLpₗᵢ (Lp.const p haarAddCircle x),
      Lp.coeFn_const p haarAddCircle x,
      Lp.coeFn_const p haarAddCircle (gaussianReal (p := p) x)] with t h₁ h₂ h₃
    simp only [J, h₁, h₂, h₃, Function.const_apply]
  apply J.injective
  calc
    J (H (H f)) = T (T (J f)) := by rw [hH, hH]
    _ = Lp.const p haarAddCircle (∫ x, J f x ∂haarAddCircle) - J f :=
      T.toLinearMap.apply_apply_eq_const_integral_sub_of_periodicHilbert hT _
    _ = J (Lp.const p haarAddCircle (∫ x, f x ∂haarAddCircle) - f) := by
      rw [map_sub, hconst, hmean]

/-- On real Banach-valued periodic `Lᵖ`, the Hilbert norm is unchanged when its inputs are
restricted to have integral zero. The complex realization is specified by its Fourier
coefficients and intertwines the real isometric inclusions. -/
theorem norm_le_iff_mean_zero_of_real_periodicHilbert
    (H : Lp X p (haarAddCircle (T := (1 : ℝ))) →L[ℝ]
      Lp X p (haarAddCircle (T := (1 : ℝ))))
    (T : Lp (GaussianComplexification p X) p (haarAddCircle (T := (1 : ℝ))) →L[ℂ]
      Lp (GaussianComplexification p X) p (haarAddCircle (T := (1 : ℝ))))
    (hT : ∀ f n, AddCircle.fourierCoeff (T f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (hH : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p haarAddCircle f) =
      (gaussianReal (p := p)).compLpₗᵢ p haarAddCircle (H f))
    (hp : 1 < p) (C : ℝ≥0) :
    ‖H‖ ≤ C ↔ ∀ f : Lp X p (haarAddCircle (T := (1 : ℝ))),
      (∫ x, f x ∂haarAddCircle) = 0 → ‖H f‖ ≤ C * ‖f‖ := by
  constructor
  · intro h f _
    exact H.le_of_opNorm_le h f
  intro h
  let M := (Set.setIntegralLp (𝕜 := ℝ) (F := X) (p := p)
    (μ := haarAddCircle (T := (1 : ℝ))) Set.univ (by simp)).ker
  let B := H.comp M.subtypeL
  have hB : ‖B‖ ≤ C := B.opNorm_le_bound C.coe_nonneg fun f ↦ h f.val (by
    simpa only [M, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Set.setIntegralLp_apply, Measure.restrict_univ] using f.property)
  have hext : T.comp M.gaussianLp.subtypeL = B.gaussianComplexify := by
    apply (B.eq_gaussianComplexify_iff _).2
    intro f
    simpa only [comp_apply, Submodule.coe_gaussianLpOfRealLI, B,
      Submodule.subtypeL_apply] using hH f.val
  rw [← T.norm_eq_of_ofRealLI_compLpₗᵢ_comm H hH,
    T.norm_le_iff_mean_zero_of_periodicHilbert hp Fact.out hT C]
  intro f hf
  have hmean : ∫ x, f x ∂haarAddCircle = 0 := by
    simpa only [TauCeti.fourierCoeff_zero_eq_integral] using hf
  have hmem : f ∈ M.gaussianLp := by
    simp only [Submodule.mem_gaussianLp, Lp.gaussianComplexificationEquiv_re,
      Lp.gaussianComplexificationEquiv_im]
    constructor
    · simp only [M, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Set.setIntegralLp_apply, Measure.restrict_univ]
      rw [GaussianComplexification.reCLM.integral_compLp,
        GaussianComplexification.reCLM.integral_comp_comm ((Lp.memLp f).integrable Fact.out),
        hmean, map_zero]
    · simp only [M, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Set.setIntegralLp_apply, Measure.restrict_univ]
      rw [GaussianComplexification.imCLM.integral_compLp,
        GaussianComplexification.imCLM.integral_comp_comm ((Lp.memLp f).integrable Fact.out),
        hmean, map_zero]
  have hb := B.gaussianComplexify.le_of_opNorm_le (by simpa using hB) ⟨f, hmem⟩
  rw [← hext] at hb
  exact hb

end ContinuousLinearMap

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- A line Hilbert bound on the Gaussian complexification gives a real periodic Hilbert
transform whose norm equals that line multiplier norm. Its complex companion has the usual
Fourier coefficients and determines its action on every real input. -/
theorem FourierMultiplierBound.exists_real_periodicHilbertTransform {C : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
      ContinuousLinearMap.id ℂ (GaussianComplexification p X)) C)
    (hp : 1 < p) :
    ∃ (T : Lp (GaussianComplexification p X) p (haarAddCircle (T := (1 : ℝ))) →L[ℂ]
        Lp (GaussianComplexification p X) p (haarAddCircle (T := (1 : ℝ))))
      (H : Lp X p (haarAddCircle (T := (1 : ℝ))) →L[ℝ]
        Lp X p (haarAddCircle (T := (1 : ℝ)))),
      ‖H‖ ≤ C ∧ ‖H‖ₑ = fourierMultiplierNorm p (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ∧
      (∀ f n, AddCircle.fourierCoeff (T f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n) ∧
      ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p haarAddCircle f) =
        (gaussianReal (p := p)).compLpₗᵢ p haarAddCircle (H f) := by
  obtain ⟨T, hbound, hT, -⟩ := exists_periodicHilbertTransform_of_bound Fact.out C
    ((fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp Fact.out).mp h)
  obtain ⟨H, ⟨hH, hnorm⟩, -⟩ := T.existsUnique_real_restriction_of_periodicMultiplier hT
    (fun n ↦ by simp)
  refine ⟨T, H, hnorm ▸ hbound, ?_, hT, fun f ↦ (hH f).symm⟩
  rw [← ofReal_norm, hnorm, ofReal_norm]
  exact T.enorm_eq_fourierMultiplierNorm_of_periodicHilbert hp Fact.out hT

end TauCeti
