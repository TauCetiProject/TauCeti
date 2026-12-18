/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# The convolution and integration rules for the Laplace transform

The Laplace transform turns the one-sided convolution `(f ∗ g)(t) = ∫₀ᵗ f(u) g(t - u) du` into a
product: if the Laplace integrals of `f` and `g` converge absolutely at `s`, then so does that of
`f ∗ g`, and its value is the product of the two (DLMF 1.14.30–1.14.31). The case `g = 1` is the
rule for integrals: for `Re s > 0` the transform of `t ↦ ∫₀ᵗ f(u) du` is that of `f` divided by `s`.

The convolution is Mathlib's forward convolution `MeasureTheory.posConvolution`, here with respect
to a continuous complex-bilinear map; only the values of `f` and `g` on `(0, ∞)` enter.

## Main results

* `TauCeti.HasLaplace.posConvolution`: the convolution theorem, for functions with values in
  complex Banach spaces and any continuous bilinear map.
* `TauCeti.HasLaplace.intervalIntegral_mul`: the convolution theorem for complex-valued functions.
* `TauCeti.HasLaplace.intervalIntegral`: the rule for integrals.

## References

* W. Arendt, C. J. K. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Proposition 1.6.4, p. 37, and Corollary 1.6.5,
  p. 38.
* NIST *Digital Library of Mathematical Functions*, §1.14(iii), <https://dlmf.nist.gov/1.14.iii>,
  equations 1.14.30 and 1.14.31.
-/

public section

open MeasureTheory Set Complex

namespace TauCeti

/-- **The convolution theorem for the Laplace transform.** Let `f` and `g` take values in complex
Banach spaces and let `L` be a continuous complex-bilinear map into a third one. If `f` and `g`
have Laplace transforms `z` and `w` at `s`, then the forward convolution
`t ↦ ∫₀ᵗ L (f u) (g (t - u)) du` has Laplace transform `L z w` at `s`. -/
theorem HasLaplace.posConvolution {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℝ → E} {g : ℝ → E'} {s : ℂ} {z : E} {w : E'} (hf : HasLaplace f s z)
    (hg : HasLaplace g s w) (L : E →L[ℂ] E' →L[ℂ] F) :
    HasLaplace (MeasureTheory.posConvolution f g (L.bilinearRestrictScalars ℝ ℝ)) s (L z w) := by
  set B := L.bilinearRestrictScalars ℝ ℝ
  have hexp (t u : ℝ) : B (cexp (-s * u) • f u) (cexp (-s * ↑(t - u)) • g (t - u)) =
      cexp (-s * t) • B (f u) (g (t - u)) := by
    simp only [B, ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', map_smul, smul_apply, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have key : (fun t : ℝ ↦ cexp (-s * t) • MeasureTheory.posConvolution f g B volume t) =
      MeasureTheory.posConvolution (fun t : ℝ ↦ cexp (-s * t) • f t)
        (fun t : ℝ ↦ cexp (-s * t) • g t) B volume := by
    funext t
    simp only [MeasureTheory.posConvolution, hexp, intervalIntegral.integral_smul,
      indicator_smul_apply]
  rw [hasLaplace_iff, key]
  refine ⟨(integrable_posConvolution hf.integrable hg.integrable _).integrableOn, ?_⟩
  have h := integral_posConvolution hf.integrable hg.integrable B
  rw [hf.integral_eq, hg.integral_eq] at h
  exact (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ indicator_of_mem ht _).trans h

/-- **The convolution theorem for the Laplace transform** of complex-valued functions (DLMF
1.14.30–1.14.31): if `f` and `g` have Laplace transforms `z` and `w` at `s`, then
`t ↦ ∫₀ᵗ f(u) g(t - u) du` has Laplace transform `z w` at `s`. -/
theorem HasLaplace.intervalIntegral_mul {f g : ℝ → ℂ} {s z w : ℂ} (hf : HasLaplace f s z)
    (hg : HasLaplace g s w) :
    HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u * g (t - u)) s (z * w) := by
  refine (hasLaplace_congr_Ioi fun t ht ↦ ?_).mp (hf.posConvolution hg (.mul ℂ ℂ))
  -- on `(0, ∞)` the convolution is the interval integral of the products
  simp only [MeasureTheory.posConvolution, indicator_of_mem ht,
    ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply']

/-- **The rule for integrals**: if `f` has Laplace transform `z` at a point `s` with `0 < Re s`,
then its primitive `t ↦ ∫₀ᵗ f(u) du` has Laplace transform `s⁻¹ • z` at `s`. -/
theorem HasLaplace.intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {s : ℂ} {z : E} (hf : HasLaplace f s z) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) s (s⁻¹ • z) := by
  by_cases hE : CompleteSpace E
  · have h := hf.posConvolution (hasLaplace_one hs) (ContinuousLinearMap.lsmul ℂ ℂ).flip
    refine (hasLaplace_congr_Ioi fun t ht ↦ ?_).mp h
    -- on `(0, ∞)` the convolution with `1` is the interval integral of `f`
    simp only [MeasureTheory.posConvolution, indicator_of_mem ht,
      ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, one_smul]
  · -- in an incomplete space every Bochner integral is `0` by convention
    have hz : z = 0 := by rw [← hf.integral_eq, integral_of_not_completeSpace hE]
    simp [hz, intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_of_not_completeSpace hE]

end TauCeti
