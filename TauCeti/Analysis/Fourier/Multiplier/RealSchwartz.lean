/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Complexification
public import TauCeti.Analysis.Fourier.Multiplier.Norm
public import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.Analysis.Fourier.Multiplier.Extension

/-!
# Real Schwartz tests for scalar Fourier multipliers

A bounded real operator with the scalar multiplier formula on real Banach-valued Schwartz
functions gives a multiplier on the Gaussian complexification with the same bound.
For conjugate-symmetric symbols the converse holds, so these real tests characterize all
admissible multiplier bounds, including the absence of a bounded realization.

The tests use the real isometric inclusion into the Gaussian complexification to express the
Fourier formula. They therefore require no Fourier transform on a real Banach space. Gaussian
averaging preserves the operator norm, and decomposition into real and imaginary Schwartz
functions passes the formula to complex inputs without a loss in the constant. The construction
uses `ContinuousLinearMap.gaussianComplexify`, and the passage to the full core uses
`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 2.1 and 5.2–5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti

open GaussianComplexification renaming ofRealLI → gaussianReal

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ}

omit [CompleteSpace X] in
private theorem gaussianComplexify_schwartz_formula
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)))
    (hA : ∀ g : 𝓢(V, X),
      ((gaussianReal (p := p)).compLpₗᵢ p volume (A (g.toLp p volume)) :
        V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (fun x ↦ gaussianReal (p := p) (g x)) ξ))
    (f : 𝓢(V, GaussianComplexification p X)) :
    ((A.comp (⊤ : Submodule ℝ (Lp X p (volume : Measure V))).subtypeL).gaussianComplexify
      ⟨f.toLp p volume, by simp⟩ :
      V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (f : V → GaussianComplexification p X) ξ) := by
  let M : Submodule ℝ (Lp X p (volume : Measure V)) := ⊤
  let B := A.comp M.subtypeL
  let realLp (g : 𝓢(V, X)) : M := ⟨g.toLp p volume, by simp [M]⟩
  let F : M.gaussianLp := ⟨f.toLp p volume, by simp [M]⟩
  let u := f.postcompCLM (GaussianComplexification.reCLM (p := p))
  let v := f.postcompCLM (GaussianComplexification.imCLM (p := p))
  let R := u.postcompCLM (gaussianReal (p := p)).toContinuousLinearMap
  let J := v.postcompCLM (gaussianReal (p := p)).toContinuousLinearMap
  have hdec : f = R + Complex.I • J := by
    ext x : 1
    exact (GaussianComplexification.re_add_I_smul_im (f x)).symm
  have hinput : F = M.gaussianLpOfRealLI (realLp u) +
      Complex.I • M.gaussianLpOfRealLI (realLp v) := by
    apply Subtype.ext
    simp only [F, realLp, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_gaussianLpOfRealLI]
    rw [hdec, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add, map_smul]
    simp only [SchwartzMap.toLpCLM_apply, R, J, SchwartzMap.toLp_postcompCLM,
      LinearIsometry.toContinuousLinearMap_compLp]
  have hfreq : (fun ξ ↦ m ξ • 𝓕 (f : V → GaussianComplexification p X) ξ) =
      (fun ξ ↦ m ξ • 𝓕 (R : V → GaussianComplexification p X) ξ) +
        Complex.I • (fun ξ ↦ m ξ • 𝓕 (J : V → GaussianComplexification p X) ξ) := by
    rw [← SchwartzMap.fourier_coe, hdec, FourierTransform.fourier_add,
      FourierTransform.fourier_smul]
    ext ξ : 1
    simp [smul_add, smul_comm (m ξ) Complex.I, SchwartzMap.fourier_coe]
  have hi (g : 𝓢(V, GaussianComplexification p X)) :
      Integrable (fun ξ ↦ m ξ • 𝓕 (g : V → GaussianComplexification p X) ξ) := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using
      hm.integrable_apply (by simpa only [SchwartzMap.fourier_coe] using (𝓕 g).integrable)
  have hreal (g : 𝓢(V, X)) :
      ((gaussianReal (p := p)).compLpₗᵢ p volume (B (realLp g)) :
        V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕
        (g.postcompCLM (gaussianReal (p := p)).toContinuousLinearMap :
          V → GaussianComplexification p X) ξ) := by
    simpa only [B, realLp, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      SchwartzMap.coe_postcompCLM, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap]
      using hA g
  -- Name the full-space input so the decomposition rewrite sees the same subtype element.
  change (B.gaussianComplexify F : V → GaussianComplexification p X) =ᵐ[volume] _
  rw [hinput, map_add, map_smul, B.gaussianComplexify_ofReal, B.gaussianComplexify_ofReal]
  rw [hfreq, (hi R).fourierInv_add ((hi J).smul Complex.I), Real.fourierInv_const_smul]
  exact (Lp.coeFn_add _ _).trans ((hreal u).add
    ((Lp.coeFn_smul Complex.I _).trans ((hreal v).const_smul Complex.I)))

omit [CompleteSpace X] in
private theorem eLpNorm_fourierInv_le_of_real_schwartz
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)))
    (hA : ∀ g : 𝓢(V, X),
      ((gaussianReal (p := p)).compLpₗᵢ p volume (A (g.toLp p volume)) :
        V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (fun x ↦ gaussianReal (p := p) (g x)) ξ))
    (f : 𝓢(V, GaussianComplexification p X)) :
    eLpNorm (𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (f : V → GaussianComplexification p X) ξ)) p volume ≤
      ‖A‖ₑ * eLpNorm (f : V → GaussianComplexification p X) p volume := by
  let B := A.comp (⊤ : Submodule ℝ (Lp X p (volume : Measure V))).subtypeL
  let F : (⊤ : Submodule ℝ (Lp X p (volume : Measure V))).gaussianLp :=
    ⟨f.toLp p volume, by simp⟩
  have hb : ‖B‖ ≤ ‖A‖ := (A.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg A) (Submodule.norm_subtypeL_le _))
  have hnorm : ‖B.gaussianComplexify F‖ ≤ ‖A‖ * ‖f.toLp p volume‖ :=
    (B.gaussianComplexify.le_opNorm F).trans
      (mul_le_mul_of_nonneg_right (by simpa using hb) (norm_nonneg (f.toLp p volume)))
  have he := ENNReal.ofReal_le_ofReal hnorm
  rw [ENNReal.ofReal_mul (norm_nonneg A)] at he
  simp only [ofReal_norm, Lp.eNorm_def] at he
  rw [eLpNorm_congr_ae (gaussianComplexify_schwartz_formula A hm hA f),
    eLpNorm_congr_ae (f.coeFn_toLp
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume)] at he
  exact he

end TauCeti

namespace ContinuousLinearMap

open TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ}

/-- A real operator satisfying the multiplier formula on real Banach-valued Schwartz
functions bounds the Gaussian-complexified multiplier by its operator norm. -/
theorem fourierMultiplierBound_of_real_schwartz
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)))
    (hA : ∀ g : 𝓢(V, X),
      ((gaussianReal (p := p)).compLpₗᵢ p volume (A (g.toLp p volume)) :
        V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (fun x ↦ gaussianReal (p := p) (g x)) ξ)) :
    FourierMultiplierBound p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) ‖A‖₊ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine FourierMultiplierBound.of_eLpNorm_le hp0 hm fun a ha hap ↦ ?_
  apply eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap (Fact.out : p ≠ ∞) hm
    (fun s ↦ ?_) ha hap
  let f : 𝓢(V, GaussianComplexification p X) := 𝓕⁻ s
  have he := eLpNorm_fourierInv_le_of_real_schwartz A hm hA f
  have hF : 𝓕 (f : V → GaussianComplexification p X) =
      (s : V → GaussianComplexification p X) := by
    rw [← SchwartzMap.fourier_coe]
    simp only [f, FourierTransform.fourier_fourierInv_eq]
  rw [hF] at he
  simpa only [f,
    SchwartzMap.fourierInv_coe, smul_apply, id_apply, eNorm_eq_nnNorm] using he

end ContinuousLinearMap

namespace TauCeti

open GaussianComplexification renaming ofRealLI → gaussianReal

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ} {C : ℝ≥0}

/-- For a conjugate-symmetric scalar symbol, real Schwartz realizations characterize
exactly the admissible Gaussian multiplier bounds. The endpoint `p = 1` is included. -/
theorem fourierMultiplierBound_iff_exists_real_schwartz
    (hm : IsFourierSymbol volume
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)))
    (hs : ∀ᵐ ξ ∂volume, m (-ξ) = star (m ξ)) :
    FourierMultiplierBound p
        (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) C ↔
      ∃ A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V),
        ‖A‖ ≤ C ∧ ∀ g : 𝓢(V, X),
          ((gaussianReal (p := p)).compLpₗᵢ p volume (A (g.toLp p volume)) :
            V → GaussianComplexification p X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (fun x ↦ gaussianReal (p := p) (g x)) ξ) := by
  constructor
  · intro h
    obtain ⟨T, A, hTnorm, hAnorm, hT, hA⟩ := h.exists_extension_and_real_restriction hs
    refine ⟨A, hAnorm.trans_le hTnorm, fun g ↦ ?_⟩
    let f := g.postcompCLM (gaussianReal (p := p)).toContinuousLinearMap
    rw [hA, ← LinearIsometry.toContinuousLinearMap_compLp,
      ← SchwartzMap.toLp_postcompCLM]
    simpa only [smul_apply, ContinuousLinearMap.id_apply, f,
      SchwartzMap.coe_postcompCLM, Function.comp_def, LinearIsometry.coe_toContinuousLinearMap]
      using fourierMultiplier_apply_schwartz_of_frequency
        (m := fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) hT f
  · rintro ⟨A, hnorm, hA⟩
    exact (A.fourierMultiplierBound_of_real_schwartz hm hA).mono
      (by exact_mod_cast hnorm)

end TauCeti

namespace ContinuousLinearMap

open TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] {m : V → ℂ}

/-- The norm of a real Schwartz realization is exactly the optimal multiplier norm on
the Gaussian complexification, rather than merely an upper bound for it. -/
theorem enorm_eq_fourierMultiplierNorm_of_real_schwartz
    (A : Lp X p (volume : Measure V) →L[ℝ] Lp X p (volume : Measure V))
    (hm : IsFourierSymbol volume
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)))
    (hA : ∀ g : 𝓢(V, X),
      ((gaussianReal (p := p)).compLpₗᵢ p volume (A (g.toLp p volume)) :
        V → GaussianComplexification p X) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ • 𝓕 (fun x ↦ gaussianReal (p := p) (g x)) ξ)) :
    ‖A‖ₑ = fourierMultiplierNorm p
      (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ (GaussianComplexification p X)) := by
  refine le_antisymm (le_fourierMultiplierNorm_iff.mpr fun C hC ↦ ?_)
    (by simpa only [eNorm_eq_nnNorm] using
      (A.fourierMultiplierBound_of_real_schwartz hm hA).norm_le)
  obtain ⟨T, hnorm, hT, _⟩ := exists_fourierMultiplier_extension (Fact.out : p ≠ ∞)
    (fun _ ha _ ↦ hC.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (hC.memLp_and_eLpNorm_le ha hap).2)
  let i := (gaussianReal (p := p) (X := X)).compLpₗᵢ p (volume : Measure V)
  have heq : i.toContinuousLinearMap.comp A =
      (T.restrictScalars ℝ).comp i.toContinuousLinearMap := by
    apply ext_schwartzMap_toLp (Fact.out : p ≠ ∞)
    intro g
    let f := g.postcompCLM (gaussianReal (p := p)).toContinuousLinearMap
    have hTf := fourierMultiplier_apply_schwartz_of_frequency hT f
    rw [SchwartzMap.toLp_postcompCLM, LinearIsometry.toContinuousLinearMap_compLp] at hTf
    simp only [comp_apply, coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap, i]
    apply Lp.ext
    exact (hA g).trans (by
      simpa only [smul_apply, id_apply, f, SchwartzMap.coe_postcompCLM,
        Function.comp_def, LinearIsometry.coe_toContinuousLinearMap] using hTf.symm)
  have hnormA : ‖A‖ ≤ C := by
    apply A.opNorm_le_bound C.val_nonneg
    intro f
    calc
      ‖A f‖ = ‖i (A f)‖ := (i.norm_map _).symm
      _ = ‖T (i f)‖ := congrArg norm (congrArg (fun S ↦ S f) heq)
      _ ≤ C * ‖f‖ := by simpa only [i.norm_map] using T.le_of_opNorm_le hnorm (i f)
  simpa only [ofReal_norm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hnormA

end ContinuousLinearMap
