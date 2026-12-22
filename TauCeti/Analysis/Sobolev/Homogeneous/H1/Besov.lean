/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous.Besov
public import TauCeti.Analysis.Sobolev.Homogeneous.Fourier
import TauCeti.Analysis.Sobolev.Homogeneous.Complete

/-!
# The energy space `\dot H^1` as a Littlewood–Paley space

Let `E` be a Euclidean space of dimension `n > 2` and let `1/q + 1/n = 1/2`. The energy space
`\dot H^1` (`TauCeti.HomogeneousH1`), the completion of the complex test functions in the gradient
norm, embeds in `L^q`. This file identifies it with the two spaces built from homogeneous
Littlewood–Paley blocks:

* `TauCeti.HomogeneousH1.equivHomogeneousSobolevSpace`: `\dot H^1 = \dot W^{1,2}`, isometrically;
* `TauCeti.HomogeneousH1.equivHomogeneousBesovSpace`: `\dot H^1 = \dot B^1_{2,2}`, with equivalent
  norms, where Besov classes are taken modulo distributions with spectrum at the origin.

Both identifications are the identity on distributions: they send `f` to its realisation in `L^q`
(`TauCeti.HomogeneousH1.toDistr_equivHomogeneousSobolevSpace`,
`TauCeti.HomogeneousH1.exists_equivHomogeneousBesovSpace_eq_mk`), and the inverse of the second
sends a Besov class to the function in `L^q` that is its realisation in `𝓢'_h`
(`TauCeti.HomogeneousH1.sobolevEmbeddingL_equivHomogeneousBesovSpace_symm_mk`).

The proof compares Fourier transforms. The transform of the realisation `u` of `f` is the function
`fourierRep f`, and that of `g = √(-Δ) f ∈ L²` is `2π‖ξ‖ fourierRep f`, so `Pⱼ g = |D| Pⱼ u` for
every `j`. Both `u ∈ L^q` and `g ∈ L²` vanish at low frequencies because `q` and `2` are finite.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2
  (homogeneous Sobolev and Besov spaces).
-/

public section

noncomputable section

open FourierTransform MeasureTheory Module TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.HomogeneousH1

variable {q : ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem one_lt_finrank_mul (hd : 2 < finrank ℝ E) :
    (1 : ℝ) < finrank ℝ E * (2 : ℝ≥0∞).toReal⁻¹ := by
  have : (2 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  rw [ENNReal.toReal_ofNat]
  linarith

/-- The blocks of `√(-Δ) f` are the Riesz derivatives of the blocks of the realisation of `f`. -/
theorem homogeneousLittlewoodPaleyBlock_invSqrtNegLaplacian_symm
    (φ : ContDiffBump (0 : E)) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) (j : ℤ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    haveI := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
    homogeneousLittlewoodPaleyBlock ℂ φ j (invSqrtNegLaplacian.symm f : 𝓢'(E, ℂ)) =
      rieszDerivBlock ℂ φ 1 j (sobolevEmbeddingL hexp f : 𝓢'(E, ℂ)) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
  have hm := (φ.littlewoodPaleyPiece
    (TauCeti.contDiffOn_ofReal_two_pi_mul_norm_rpow 1) j).hasTemperateGrowth
  ext ψ
  rw [rieszDerivBlock_eq_fourierMultiplierCLM_littlewoodPaleyPiece,
    homogeneousLittlewoodPaleyBlock_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply,
    fourierMultiplierCLM_apply, fourierInv_apply, fourierInv_apply, smulLeftCLM_apply_apply,
    smulLeftCLM_apply_apply, fourier_sobolevEmbeddingL_apply hq hexp,
    Lp.fourier_toTemperedDistribution_eq, fourier_invSqrtNegLaplacian_symm,
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ((coeFn_sqrtNegLaplacianFourierEquiv f).mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (φ.hasTemperateGrowth_ofReal_littlewoodPaley j),
    SchwartzMap.smulLeftCLM_apply_apply hm, φ.coe_littlewoodPaleyPiece]
  simp only [sqrtNegLaplacianSymbol_apply, Real.rpow_one, Complex.real_smul, smul_eq_mul]
  ring

/-- **`\dot H^1 = \dot W^{1,2}`.** In dimension greater than two the energy space is linearly
isometric to the realised homogeneous Sobolev space of order `1` and integrability `2`: `f` is sent
to the element with Riesz derivative `√(-Δ) f`, whose distribution is the realisation of `f` in
`L^q`, `1/q + 1/n = 1/2` (`TauCeti.HomogeneousH1.toDistr_equivHomogeneousSobolevSpace`). -/
def equivHomogeneousSobolevSpace (φ : ContDiffBump (0 : E)) (hd : 2 < finrank ℝ E) :
    HomogeneousH1 E ≃ₗᵢ[ℂ] HomogeneousSobolevSpace ℂ φ 1 2 :=
  haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
  invSqrtNegLaplacian.symm.trans
    (HomogeneousSobolevSpace.equivLp ENNReal.ofNat_ne_top (one_lt_finrank_mul hd)).symm

theorem equivHomogeneousSobolevSpace_symm_apply (φ : ContDiffBump (0 : E)) (hd : 2 < finrank ℝ E)
    (u : HomogeneousSobolevSpace ℂ φ 1 2) :
    haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
    (equivHomogeneousSobolevSpace φ hd).symm u = invSqrtNegLaplacian u.rieszDeriv :=
  haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
  congrArg invSqrtNegLaplacian (HomogeneousSobolevSpace.equivLp_apply _ _ u)

@[simp]
theorem rieszDeriv_equivHomogeneousSobolevSpace (φ : ContDiffBump (0 : E))
    (hd : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
    (equivHomogeneousSobolevSpace φ hd f).rieszDeriv = invSqrtNegLaplacian.symm f :=
  haveI := Module.nontrivial_of_finrank_pos (R := ℝ) (pos_of_gt hd)
  HomogeneousSobolevSpace.rieszDeriv_equivLp_symm _ _ _

/-- The identification of `\dot H^1` with `\dot W^{1,2}` is the identity on distributions: it sends
`f` to its realisation in `L^q`. -/
theorem toDistr_equivHomogeneousSobolevSpace (φ : ContDiffBump (0 : E)) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    (equivHomogeneousSobolevSpace φ (two_lt_of_inv_add_inv_eq_inv_two hq hexp) f).toDistr =
      (sobolevEmbeddingL hexp f : 𝓢'(E, ℂ)) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let _ := nontrivial_of_inv_add_inv_eq_inv two_ne_zero hexp
  have hmem {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (g : Lp ℂ r (volume : Measure E)) :
      (g : 𝓢'(E, ℂ)) ∈ vanishingAtLowFrequencies ℂ φ :=
    (mem_vanishingAtLowFrequenciesLp φ).1
      (vanishingAtLowFrequenciesLp_eq_top (F := ℂ) φ hr ▸ Submodule.mem_top)
  let u : HomogeneousSobolevSpace ℂ φ 1 2 :=
    { toDistr := sobolevEmbeddingL hexp f
      mem_vanishingAtLowFrequencies_toDistr := hmem hq _
      rieszDeriv := invSqrtNegLaplacian.symm f
      mem_vanishingAtLowFrequencies_rieszDeriv := hmem ENNReal.ofNat_ne_top _
      homogeneousLittlewoodPaleyBlock_rieszDeriv :=
        homogeneousLittlewoodPaleyBlock_invSqrtNegLaplacian_symm φ hq hexp f }
  exact congrArg HomogeneousSobolevSpace.toDistr <| HomogeneousSobolevSpace.rieszDeriv_injective
    (a₂ := u) (rieszDeriv_equivHomogeneousSobolevSpace φ _ f)

/-- **`\dot H^1 = \dot B^1_{2,2}` with equivalent norms**, in dimension greater than two. An element
`f` of the energy space is sent to the class of its realisation in `L^q`, `1/q + 1/n = 1/2`. Besov
classes are taken modulo distributions with spectrum at the origin, on which the Besov seminorm
vanishes. -/
def equivHomogeneousBesovSpace (φ : ContDiffBump (0 : E)) (hd : 2 < finrank ℝ E) :
    HomogeneousH1 E ≃L[ℂ] SeparationQuotient (HomogeneousBesovSpace ℂ φ 1 2 2) :=
  (equivHomogeneousSobolevSpace φ hd).toContinuousLinearEquiv.trans
    (HomogeneousSobolevSpace.equivHomogeneousBesovSpace
      (HomogeneousBesovSpace.realizationCondition_one_two_two hd))

@[simp]
theorem equivHomogeneousBesovSpace_apply (φ : ContDiffBump (0 : E)) (hd : 2 < finrank ℝ E)
    (f : HomogeneousH1 E) :
    equivHomogeneousBesovSpace φ hd f = SeparationQuotient.mk
      (HomogeneousSobolevSpace.toHomogeneousBesovSpaceTwo φ 1 ℂ
        (equivHomogeneousSobolevSpace φ hd f)) :=
  HomogeneousSobolevSpace.equivHomogeneousBesovSpace_apply _ _

theorem equivHomogeneousBesovSpace_symm_apply (φ : ContDiffBump (0 : E)) (hd : 2 < finrank ℝ E)
    (x : SeparationQuotient (HomogeneousBesovSpace ℂ φ 1 2 2)) :
    (equivHomogeneousBesovSpace φ hd).symm x = (equivHomogeneousSobolevSpace φ hd).symm
      ((HomogeneousSobolevSpace.equivHomogeneousBesovSpace
        (HomogeneousBesovSpace.realizationCondition_one_two_two hd)).symm x) := (rfl)

/-- The realisation of `f ∈ \dot H^1` in `L^q` lies in `\dot B^1_{2,2}`, and the identification of
`\dot H^1` with `\dot B^1_{2,2}` sends `f` to its class. -/
theorem exists_equivHomogeneousBesovSpace_eq_mk (φ : ContDiffBump (0 : E)) (hq : q ≠ ∞)
    (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹) (f : HomogeneousH1 E) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ u : HomogeneousBesovSpace ℂ φ 1 2 2, u.toDistr = (sobolevEmbeddingL hexp f : 𝓢'(E, ℂ)) ∧
      equivHomogeneousBesovSpace φ (two_lt_of_inv_add_inv_eq_inv_two hq hexp) f =
        SeparationQuotient.mk u :=
  ⟨HomogeneousSobolevSpace.toHomogeneousBesovSpaceTwo φ 1 ℂ (equivHomogeneousSobolevSpace φ _ f),
    (HomogeneousSobolevSpace.toDistr_toHomogeneousBesovSpaceTwo _).trans
      (toDistr_equivHomogeneousSobolevSpace φ hq hexp f),
    equivHomogeneousBesovSpace_apply φ _ f⟩

/-- **Every class in `\dot B^1_{2,2}` is realised by a function in `L^q`**, `1/q + 1/n = 1/2`: the
realisation of `u` in `𝓢'_h` is the Sobolev realisation of the corresponding element of
`\dot H^1`. -/
theorem sobolevEmbeddingL_equivHomogeneousBesovSpace_symm_mk (φ : ContDiffBump (0 : E))
    (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (u : HomogeneousBesovSpace ℂ φ 1 2 2) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    have hd := two_lt_of_inv_add_inv_eq_inv_two hq hexp
    (sobolevEmbeddingL hexp ((equivHomogeneousBesovSpace φ hd).symm (SeparationQuotient.mk u)) :
      𝓢'(E, ℂ)) = HomogeneousBesovSpace.realization
        (HomogeneousBesovSpace.realizationCondition_one_two_two hd) u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  dsimp only
  rw [← toDistr_equivHomogeneousSobolevSpace φ hq hexp, equivHomogeneousBesovSpace_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,
    HomogeneousSobolevSpace.toDistr_equivHomogeneousBesovSpace_symm_mk]

end TauCeti.HomogeneousH1
