/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Fourier
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.RieszDerivative.Decay
import TauCeti.Analysis.Fourier.RieszDerivative.Even
import TauCeti.Analysis.Fourier.RieszDerivative.Symmetry
import TauCeti.MeasureTheory.Integral.RieszPotential.Density

/-!
# Schwartz functions as Riesz potentials

Let `E` be a real inner product space of finite dimension `n` and `0 < α < n`. The Riesz potential
of order `α` is inverted by the Riesz derivative `D^α`, the Fourier multiplier with symbol
`(2π‖ξ‖)^α`: for a Schwartz function `f`,

`∫ ‖x - y‖ ^ (α - n) • D^α f y dy = (2π)^α / A(n, α) • f x`,

with Landkof's constant `A(n, α)` (`TauCeti.rieszPotentialConst`). So every real Schwartz function,
in particular every smooth function of compact support, is the Riesz potential of an absolutely
continuous signed measure. Its density is `𝓕⁻ (A(n, α) ‖ξ‖^α 𝓕 f)`, which is continuous and
bounded by a multiple of `(1 + ‖x‖) ^ (-(n + α))`. For `α = 2` the density is `-Δf / ((n - 2) σ)`,
where `σ` is the area of the unit sphere of `E`.

This lets one recover a measure from its potential: integrating `f` against `ν` is integrating
the potential of `ν` against the density. The decay makes that integral converge as soon as the
potential of `ν` is finite somewhere.

The proof is the Fourier transform of the Riesz kernel, paired with the translate
`y ↦ D^α f (x - y)`. This function need not be Schwartz, but it is integrable with an explicit
Fourier transform.

## Main declarations

* `SchwartzMap.integrable_rpow_smul_rieszDeriv`: the Riesz kernel is integrable against `D^α f`.
* `SchwartzMap.integral_rpow_smul_rieszDeriv`: the Riesz potential inverts the Riesz derivative.
* `TauCeti.exists_rieszPotential_eq`: a real Schwartz function is the Riesz potential of a signed
  measure with a continuous density of order `(1 + ‖x‖) ^ (-(n + α))`.
* `SchwartzMap.fourierInv_rieszPotentialConst_two_mul_rpow_smul_fourier`: at order two that
  density is `-Δf / ((n - 2) σ)`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, Lemma 1.1, p. 74.
-/

public section

open MeasureTheory Module FourierTransform
open scoped ENNReal Laplacian SchwartzMap Real RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] {α : ℝ}

namespace SchwartzMap

/-- For `0 < α ≤ n`, the Riesz kernel of order `α` with any pole is integrable against the Riesz
derivative of order `α` of a Schwartz function. -/
theorem integrable_rpow_smul_rieszDeriv (f : 𝓢(E, F)) (hα : 0 < α) (hαn : α ≤ finrank ℝ E)
    (x : E) : Integrable fun y ↦ ‖x - y‖ ^ (α - finrank ℝ E) • f.rieszDeriv α y := by
  have h := (TauCeti.integrable_norm_sub_rpow_mul_norm_and_integral_le
    (f.integrable_rieszDeriv hα.le) (ae_le_lpNorm_exponent_top (f.memLp_top_rieszDeriv α))
    (sub_nonpos.2 hαn) (by linarith) x).1
  refine h.mono' (((by fun_prop : Measurable fun y : E ↦
    ‖x - y‖ ^ (α - finrank ℝ E)).aestronglyMeasurable).smul
      (f.uniformContinuous_rieszDeriv α).continuous.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Away from the origin, the weight `‖ξ‖ ^ (-α)` cancels the symbol in the Fourier transform of a
reflected translate of the Riesz derivative. -/
private theorem rpow_smul_fourier_rieszDeriv_sub_left (f : 𝓢(E, F))
    (hα : 0 < α) (x : E) {ξ : E} (hξ : ξ ≠ 0) :
    ‖ξ‖ ^ (-α) • 𝓕 (fun y ↦ f.rieszDeriv α (x - y)) ξ =
      (2 * π) ^ α • (𝐞 ⟪-ξ, x⟫ • 𝓕 f (-ξ)) := by
  have h := TauCeti.fourier_comp_sub_const (fun y ↦ f.rieszDeriv α (-y)) x ξ
  simp only [neg_sub] at h
  have hneg : 𝓕 (fun y ↦ f.rieszDeriv α (-y)) ξ = 𝓕 (f.rieszDeriv α) (-ξ) := by
    rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg]
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hr : ‖ξ‖ ^ (-α) * (2 * π * ‖ξ‖) ^ α = (2 * π) ^ α := by
    rw [Real.mul_rpow (by positivity) hξ'.le, mul_left_comm, ← Real.rpow_add hξ', neg_add_cancel,
      Real.rpow_zero, mul_one]
  rw [h, hneg, f.fourier_rieszDeriv hα.le]
  dsimp only
  rw [norm_neg, inner_neg_left, real_inner_comm x ξ, smul_comm (‖ξ‖ ^ (-α)), smul_smul, hr,
    smul_comm]

/-- **The Riesz potential inverts the Riesz derivative**: for `0 < α < n` and a Schwartz function
`f` with values in a complex Banach space,

`∫ ‖x - y‖ ^ (α - n) • D^α f y dy = (2π)^α / A(n, α) • f x`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. The integral converges
absolutely (`SchwartzMap.integrable_rpow_smul_rieszDeriv`). -/
theorem integral_rpow_smul_rieszDeriv [CompleteSpace F] (f : 𝓢(E, F)) (hα : 0 < α)
    (hαn : α < finrank ℝ E) (x : E) :
    ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f.rieszDeriv α y =
      ((2 * π) ^ α / TauCeti.rieszPotentialConst (finrank ℝ E) α) • f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.cast_pos.1 (hα.trans hαn))
  -- The inversion integral of `𝓕 f` at `x`, after the reflection `ξ ↦ -ξ`.
  let G : E → F := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • 𝓕 f ξ
  have hG : Integrable G := (𝓕 f).integrable.fourierChar_smul (by fun_prop)
  have hGx : ∫ ξ, G (-ξ) = f x := by
    rw [integral_neg_eq_self G volume, ← Real.fourierInv_eq, ← fourierInv_coe,
      fourierInv_fourier_eq]
  have hF : (fun ξ ↦ ‖ξ‖ ^ (-α) • 𝓕 (fun y ↦ f.rieszDeriv α (x - y)) ξ) =ᵐ[volume]
      fun ξ ↦ (2 * π) ^ α • G (-ξ) :=
    (Measure.ae_ne volume 0).mono fun ξ hξ ↦ f.rpow_smul_fourier_rieszDeriv_sub_left hα x hξ
  have hk : Integrable fun y ↦ ‖y‖ ^ (α - finrank ℝ E) • f.rieszDeriv α (x - y) := by
    simpa only [sub_sub_cancel] using
      (f.integrable_rpow_smul_rieszDeriv hα hαn.le x).comp_sub_left x
  have hk' : Integrable fun ξ ↦ ‖ξ‖ ^ (-α) • 𝓕 (fun y ↦ f.rieszDeriv α (x - y)) ξ :=
    (hG.comp_neg.smul ((2 * π) ^ α)).congr hF.symm
  calc ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) • f.rieszDeriv α y
      = ∫ y, ‖y‖ ^ (α - finrank ℝ E) • f.rieszDeriv α (x - y) := by
        rw [← integral_sub_left_eq_self _ volume x]
        simp only [sub_sub_cancel]
    _ = _ := by
        rw [((f.integrable_rieszDeriv hα.le).comp_sub_left
            x).integral_rpow_smul_eq_integral_fourier hα hαn hk hk',
          integral_congr_ae hF, integral_smul, hGx, smul_smul, inv_mul_eq_div]

end SchwartzMap

namespace TauCeti

/-- The density in `TauCeti.exists_rieszPotential_eq` is a multiple of the Riesz derivative of `f`,
regarded as a complex-valued function. -/
private theorem fourierInv_const_mul_rpow_smul_fourier (f : 𝓢(E, ℝ)) (A α : ℝ) (x : E) :
    𝓕⁻ (fun ξ ↦ (A * ‖ξ‖ ^ α) • 𝓕 (fun y ↦ (f y : ℂ)) ξ) x =
      ((A / (2 * π) ^ α : ℝ) : ℂ) * (f.postcompCLM Complex.ofRealCLM).rieszDeriv α x := by
  set g : 𝓢(E, ℂ) := f.postcompCLM Complex.ofRealCLM
  have hg (y : E) : g y = f y := by simp [g]
  have h2π : 0 < (2 * π) ^ α := by positivity
  have h : (fun ξ ↦ (A * ‖ξ‖ ^ α) • 𝓕 (fun y ↦ (f y : ℂ)) ξ) =
      ((A / (2 * π) ^ α : ℝ) : ℂ) • fun ξ ↦ (2 * π * ‖ξ‖) ^ α • 𝓕 g ξ := by
    funext ξ
    rw [SchwartzMap.fourier_coe, funext hg, Pi.smul_apply, Complex.coe_smul, smul_smul,
      Real.mul_rpow (by positivity) (norm_nonneg ξ), ← mul_assoc, div_mul_cancel₀ _ h2π.ne']
  rw [h, Real.fourierInv_const_smul, Pi.smul_apply, ← SchwartzMap.rieszDeriv_apply, smul_eq_mul]

/-- **Smooth functions are Riesz potentials** (Landkof, Lemma 1.1, p. 74). Let `0 < α < n`, where
`n = finrank ℝ E`, and let `f` be a real Schwartz function, for instance a smooth function of
compact support (`HasCompactSupport.toSchwartzMap`). Then `f` is the Riesz potential of order `α`
of an absolutely continuous signed measure. Its density `ψ`

* is continuous and bounded by a multiple of `(1 + ‖x‖) ^ (-(n + α))`, hence integrable;
* is the inverse Fourier transform of `A(n, α) ‖ξ‖ ^ α 𝓕 f ξ`, where `A(n, α)` is
  `TauCeti.rieszPotentialConst`.

The potential of the signed measure is the difference of the potentials of the measures with
densities the positive and the negative part of `ψ`, both of which are finite everywhere. -/
theorem exists_rieszPotential_eq (hα : 0 < α) (hαn : α < finrank ℝ E) (f : 𝓢(E, ℝ)) :
    ∃ ψ : E → ℝ, Continuous ψ ∧
      (∃ C : ℝ, ∀ x, |ψ x| ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ E + α))) ∧
      (∀ x, (ψ x : ℂ) = 𝓕⁻ (fun ξ ↦ (rieszPotentialConst (finrank ℝ E) α * ‖ξ‖ ^ α) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) x) ∧
      ∀ x,
        rieszPotential (volume.withDensity fun y ↦ ENNReal.ofReal (ψ y)) α
          (fun _ : E ↦ (1 : ℝ)) x ≠ ∞ ∧
        rieszPotential (volume.withDensity fun y ↦ ENNReal.ofReal (-ψ y)) α
          (fun _ : E ↦ (1 : ℝ)) x ≠ ∞ ∧
        f x =
          (rieszPotential (volume.withDensity fun y ↦ ENNReal.ofReal (ψ y)) α
            (fun _ : E ↦ (1 : ℝ)) x).toReal -
          (rieszPotential (volume.withDensity fun y ↦ ENNReal.ofReal (-ψ y)) α
            (fun _ : E ↦ (1 : ℝ)) x).toReal := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.cast_pos.1 (hα.trans hαn))
  set A := rieszPotentialConst (finrank ℝ E) α
  have hA : 0 < A := rieszPotentialConst_pos hα hαn
  have h2π : 0 < (2 * π) ^ α := by positivity
  set g : 𝓢(E, ℂ) := f.postcompCLM Complex.ofRealCLM
  have hg (y : E) : g y = f y := by simp [g]
  set c : ℝ := A / (2 * π) ^ α
  have hre (x : E) := f.ofReal_re_rieszDeriv_postcompCLM α x
  obtain ⟨C, hC⟩ := g.exists_norm_rieszDeriv_le (s := α) (by linarith)
  have hcont : Continuous fun x ↦ c * (g.rieszDeriv α x).re :=
    continuous_const.mul
      (Complex.continuous_re.comp (g.uniformContinuous_rieszDeriv α).continuous)
  refine ⟨fun x ↦ c * (g.rieszDeriv α x).re, hcont, ⟨c * C, fun x ↦ ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : 0 < c), mul_assoc]
    gcongr
    exact (Complex.abs_re_le_norm _).trans (hC x)
  · rw [fourierInv_const_mul_rpow_smul_fourier, Complex.ofReal_mul, hre]
  · -- The real potential of the density is `f x`; split it into positive and negative parts.
    have hint := ((g.integrable_rpow_smul_rieszDeriv hα hαn.le x).re).const_mul c
    have hval := congrArg Complex.re (g.integral_rpow_smul_rieszDeriv hα hαn x)
    rw [← RCLike.re_eq_complex_re,
      ← integral_re (g.integrable_rpow_smul_rieszDeriv hα hαn.le x)] at hval
    have he (y : E) : c * RCLike.re (‖x - y‖ ^ (α - finrank ℝ E) • g.rieszDeriv α y) =
        ‖x - y‖ ^ (α - finrank ℝ E) * (c * (g.rieszDeriv α y).re) := by
      simp only [RCLike.re_eq_complex_re, Complex.smul_re, smul_eq_mul]
      ring
    simp only [he] at hint
    have hfx : ∫ y, ‖x - y‖ ^ (α - finrank ℝ E) * (c * (g.rieszDeriv α y).re) = f x := by
      simp only [← he]
      rw [integral_const_mul, hval]
      simp only [RCLike.re_eq_complex_re, Complex.smul_re, hg, Complex.ofReal_re, smul_eq_mul]
      rw [← mul_assoc, div_mul_div_cancel₀ h2π.ne', div_self hA.ne', one_mul]
    rw [← hfx]
    exact rieszPotential_withDensity_ofReal_sub (measure_singleton x) hint

end TauCeti

namespace SchwartzMap

/-- **The density at order two** (Landkof, Lemma 1.1, p. 74). For `α = 2`, the density
`𝓕⁻ (A(n, 2) ‖ξ‖ ^ 2 𝓕 f)` of `TauCeti.exists_rieszPotential_eq` is `-Δf / ((n - 2) σ)`, where
`n = finrank ℝ E` and `σ` is the area of the unit sphere of `E`. That theorem applies at `α = 2`
when `n > 2`; the present identity needs no condition on `n`, and for `n = 2` both sides are
zero. -/
theorem fourierInv_rieszPotentialConst_two_mul_rpow_smul_fourier (f : 𝓢(E, ℝ)) (x : E) :
    𝓕⁻ (fun ξ ↦ (TauCeti.rieszPotentialConst (finrank ℝ E) 2 * ‖ξ‖ ^ (2 : ℝ)) •
        𝓕 (fun y ↦ (f y : ℂ)) ξ) x =
      ((-Δ f x / ((finrank ℝ E - 2) * (volume : Measure E).toSphere.real Set.univ) : ℝ) : ℂ) := by
  have h2π : (2 * π) ^ 2 ≠ 0 := by positivity
  rw [TauCeti.fourierInv_const_mul_rpow_smul_fourier, rieszDeriv_two, laplacian_postcompCLM,
    TauCeti.rieszPotentialConst_two, Real.rpow_two, div_div_cancel_left₀ h2π]
  simp [div_eq_inv_mul]

end SchwartzMap
