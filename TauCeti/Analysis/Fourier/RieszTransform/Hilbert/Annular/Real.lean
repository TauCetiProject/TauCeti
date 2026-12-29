/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.NormConvergence
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Real
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Norm convergence of real annular Hilbert integrals

On a real UMD space, annular Hilbert integrals converge in Bochner `Lᵖ` as the inner
and outer cutoffs tend independently to zero and infinity. The limit has norm at most
twice the product of the original space's lower and upper real-sign randomized constants,
squares to minus the identity, and has the usual Fourier formula on real Schwartz tensors.

The isometric real inclusion into the Gaussian complexification commutes with the annular
integrals. Thus convergence to any real restriction of a complex Hilbert realization follows
from the complex convergence theorem, without changing either the exponent or the constants.
No separability or reflexivity assumption is needed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.1.13 and Sections 5.2–5.4.
-/

public noncomputable section

open Filter MeasureTheory Topology TauCeti
open TauCeti.GaussianComplexification renaming ofRealLI → gaussianReal
open scoped ENNReal NNReal FourierTransform

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- Annular Hilbert integrals converge in `Lᵖ` to a real restriction of a complex Hilbert
realization. The two cutoffs vary independently, and the UMD bounds are those of the original
real space. The complex realization need only agree with its symbol on Schwartz inputs. -/
theorem tendsto_eLpNorm_integral_hilbertKernel_sub_of_complexification
    (H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ))
    (T : Lp (GaussianComplexification p X) p (volume : Measure ℝ) →L[ℂ]
      Lp (GaussianComplexification p X) p (volume : Measure ℝ))
    (hp : 1 < p) {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
    (hT : ∀ g : SchwartzMap ℝ (GaussianComplexification p X),
      (T (g.toLp p volume) : ℝ → GaussianComplexification p X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • 𝓕 (g : ℝ → GaussianComplexification p X) ξ))
    (hH : ∀ f, T ((gaussianReal (p := p)).compLpₗᵢ p volume f) =
      (gaussianReal (p := p)).compLpₗᵢ p volume (H f))
    (f : Lp X p (volume : Measure ℝ)) :
    Tendsto (fun u : ℝ × ℝ ↦ eLpNorm
      ((fun x ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
        (Real.pi * t)⁻¹ • f (x - t)) - (H f : ℝ → X)) p volume)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  let J := gaussianReal (p := p) (X := X)
  let g := J.compLpₗᵢ p volume f
  have hg := J.coeFn_compLpₗᵢ f
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (T.tendsto_hilbertAnnularIntegralLp_of_fourier hp (Fact.out : p ≠ ∞)
      (hB.gaussianComplexification.cubeBound hA.gaussianComplexification) hT g)
  apply hlim.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
  have hi := hilbertAnnularIntegralLp_ae_eq_strict p (R := u.2) hu (Lp.memLp g)
  simp only [Lp.toLp_coeFn] at hi
  have hJ (x : ℝ) :
      (∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • g (x - t)) =
        J (∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
          (Real.pi * t)⁻¹ • f (x - t)) := by
    calc
      _ = ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
          J ((Real.pi * t)⁻¹ • f (x - t)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae
          ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hg)] with t ht
        rw [ht, map_smul]
      _ = _ := J.integral_comp_comm _
  simp only [Pi.sub_def]
  rw [← J.eLpNorm_comp (fun x ↦
    (∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2}, (Real.pi * t)⁻¹ • f (x - t)) - H f x)
    p volume]
  apply eLpNorm_congr_ae
  have hTf : (T g : ℝ → GaussianComplexification p X) =ᵐ[volume] fun x ↦ J (H f x) := by
    rw [hH]
    exact J.coeFn_compLpₗᵢ (H f)
  filter_upwards [hi, hTf] with x hx hy
  simp only [hx, hy, hJ, map_sub]

end ContinuousLinearMap

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]

/-- Finite lower and upper real-sign randomized martingale bounds give a real Hilbert
transform of norm at most twice their product. Every annular Hilbert integral converges to
this operator in `Lᵖ`, with independently varying cutoffs. The square identity and the Fourier
formula on real Schwartz tensors identify the limit and its normalization. -/
theorem exists_real_hilbertTransform_tendsto_annularIntegralLp
    (hp : 1 < p) {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B) :
    ∃ H : Lp X p (volume : Measure ℝ) →L[ℝ] Lp X p (volume : Measure ℝ),
      ‖H‖ ≤ (2 * (A * B) : ℝ≥0) ∧
      H.comp H = -ContinuousLinearMap.id ℝ (Lp X p (volume : Measure ℝ)) ∧
      (∀ (φ : SchwartzMap ℝ ℝ) (v : X),
        (H ((φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v)).toLp p volume) : ℝ → X)
          =ᵐ[volume] fun x ↦
            (𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ *
              𝓕 (fun y : ℝ ↦ (φ y : ℂ)) ξ) x).re • v) ∧
      ∀ f : Lp X p (volume : Measure ℝ), Tendsto (fun u : ℝ × ℝ ↦ eLpNorm
        ((fun x ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
          (Real.pi * t)⁻¹ • f (x - t)) - (H f : ℝ → X)) p volume)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  obtain ⟨T, H, hnorm, hnormH, hT, hH, hsquare, hschwartz⟩ :=
    exists_real_hilbertTransform_of_randomBound hA hB
  refine ⟨H, hnormH.trans_le hnorm, hsquare, hschwartz, fun f ↦ ?_⟩
  apply H.tendsto_eLpNorm_integral_hilbertKernel_sub_of_complexification T hp hA hB
    (fun g ↦ ?_) hH f
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
    fourierMultiplier_apply_schwartz_of_frequency
      (m := fun ξ ↦ rieszSymbol (1 : ℝ) ξ •
        ContinuousLinearMap.id ℂ (GaussianComplexification p X))
      (fun a ha hap ↦ by
        simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
          hT a ha hap) g

end TauCeti
