/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.ScalarL1
public import TauCeti.Analysis.Fourier.ComplexMeasure.Uniqueness
import TauCeti.Analysis.Fourier.Multiplier.Measure
import TauCeti.Analysis.Fourier.Multiplier.Translation
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Convolution.Representation

/-!
# Representing scalar L¹ Fourier multipliers by complex measures

Every scalar symbol defining a bounded Fourier multiplier on `L¹` with a nonzero complex
Banach fibre is almost everywhere the Fourier–Stieltjes transform of a unique finite complex
measure. The measure has regular variation bounded by any admissible multiplier constant.

The scalar realization commutes with translations, so the measure representation on continuous
inputs applies. Testing its inverse Fourier formula on a nowhere-zero Gaussian identifies the
symbol almost everywhere. Fourier–Stieltjes uniqueness then gives uniqueness of the measure,
including at atoms and for singular measures. No continuity of the original symbol is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
  {m : V → ℂ} {C : ℝ≥0}

/-- A scalar L¹ multiplier on a nonzero complex Banach fibre is the Fourier–Stieltjes
transform, almost everywhere, of a unique finite complex measure of regular variation.
Its total variation is at most the given multiplier bound. -/
theorem FourierMultiplierBound.existsUnique_complexMeasure_one
    (h : FourierMultiplierBound 1 (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ X) C) :
    ∃! ν : ComplexMeasure V, ν.variation.Regular ∧
      ν.variation.real Set.univ ≤ C ∧ m =ᵐ[volume] ν.fourier := by
  have hs := h.scalar_of_bochner
  obtain ⟨T, hnorm, hT, -⟩ := exists_fourierMultiplier_extension ENNReal.one_ne_top
    (fun _ ha _ ↦ hs.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (hs.memLp_and_eLpNorm_le ha hap).2)
  obtain ⟨ν, hreg, hvar, hν⟩ := T.exists_vectorMeasure_convolution_eq
    (T.apply_translateLp_of_fourier ENNReal.one_ne_top
      (fourierMultiplier_apply_schwartz_of_frequency hT))
  let η : ComplexMeasure V := ν
  have heq : m =ᵐ[volume] η.fourier := by
    let g : 𝓢(V, ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
    let f : 𝓢(V, ℂ) := 𝓕⁻ g
    have hginv : (f : V → ℂ) = 𝓕⁻ (g : V → ℂ) := SchwartzMap.fourierInv_coe g
    have hgp : MemLp (𝓕⁻ (g : V → ℂ)) 1 volume := by
      rw [← hginv]
      exact f.memLp 1 one_ne_zero
    have hinput : hgp.toLp (𝓕⁻ (g : V → ℂ)) = f.integrable.toL1 f :=
      MemLp.toLp_congr _ _ (.of_forall fun x ↦ congrFun hginv.symm x)
    have hm : Integrable (fun ξ ↦ m ξ * g ξ) := by
      simpa using hs.isFourierSymbol.integrable_apply g.integrable
    have hn : Integrable (fun ξ ↦ η.fourier ξ * g ξ) :=
      η.integrable_fourier_smul g.integrable
    have hout := (hT g g.integrable hgp).symm
    rw [hinput] at hout
    have hconv := hν f.toZeroAtInfty f.integrable
    have hmul : ContinuousLinearMap.mul ℝ ℂ = (ContinuousLinearMap.lsmul ℝ ℂ).flip := by
      ext a b
      simp [mul_comm]
    simp only [SchwartzMap.toZeroAtInfty_apply, hginv, hmul] at hconv
    have hfourier : 𝓕⁻ (fun ξ ↦ m ξ * g ξ) = 𝓕⁻ (fun ξ ↦ η.fourier ξ * g ξ) := by
      apply Continuous.ae_eq_iff_eq volume hm.continuous_fourierInv hn.continuous_fourierInv |>.mp
      filter_upwards [hout, hconv] with x hx hy
      simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        using hx.trans (hy.trans (η.integral_fourierInv_eq g.integrable x))
    filter_upwards [hm.ae_eq_of_fourierInv_eq hn hfourier] with ξ hξ
    exact mul_right_cancel₀ (by simp [g] : g ξ ≠ 0) hξ
  refine ⟨η, ⟨hreg, hvar.trans hnorm, heq⟩, fun η hη ↦ ?_⟩
  exact ComplexMeasure.fourier_ae_eq_iff.mp (hη.2.2.symm.trans heq)

end TauCeti
