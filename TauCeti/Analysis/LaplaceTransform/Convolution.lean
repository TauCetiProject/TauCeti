/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.LaplaceTransform.Basic

/-!
# The convolution theorem for one-sided Laplace transforms

The Laplace convolution of `f` and `g` is `(f ∗ g)(t) = ∫₀ᵗ f(u) g(t - u) du` for `t > 0`, and `0`
for `t ≤ 0`. In Mathlib this is `MeasureTheory.posConvolution f g L`, the convolution on `ℝ` of the
zero extensions of `f` and `g` to `(-∞, 0]`, taken with respect to a continuous bilinear map `L`.
This file proves that the Laplace integral turns this convolution into a product: if
`∫₀^∞ e^{-st} f(t) dt = F` and `∫₀^∞ e^{-st} g(t) dt = G` converge absolutely, then so does the
Laplace integral of `f ∗ g` at `s`, and it equals `L F G`. For `f, g : ℝ → ℂ` and `L` the
multiplication of `ℂ` this is `F(s) G(s)`.

Only the values of `f` and `g` on `(0, ∞)` enter, and no sign condition on `Re s` is needed. Since
the Laplace integrals of `f` and `g` converge absolutely on the closed half-plane `Re z ≥ Re s` once
they converge at `s` (`TauCeti.HasLaplace.integrableOn_of_re_le`), the theorem applies on that
whole half-plane.

The bilinear map is `ℂ`-bilinear, so that the exponential weight `e^{-st}` can be split between the
two factors; Mathlib's half-line convolution takes an `ℝ`-bilinear map, which is
`L.bilinearRestrictScalars ℝ ℝ`.

## Main results

* `TauCeti.cexp_neg_mul_smul_posConvolution`: `e^{-st} (f ∗ g)(t)` is the Laplace convolution of
  `u ↦ e^{-su} f(u)` and `u ↦ e^{-su} g(u)`.
* `TauCeti.HasLaplace.posConvolution`: the convolution theorem,
  `𝓛[f ∗ g](s) = L (𝓛[f](s)) (𝓛[g](s))`.

## References

* NIST *Digital Library of Mathematical Functions*, §1.14(iii), equations 1.14.30–1.14.31,
  <https://dlmf.nist.gov/1.14.iii>, for piecewise continuous functions of exponential growth.
* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Proposition 1.6.4, p. 37.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The exponential weight distributes over the Laplace convolution: `e^{-st} (f ∗ g)(t)` is the
Laplace convolution of `u ↦ e^{-su} f(u)` and `u ↦ e^{-su} g(u)`, for every `t` and every
measure `ν` used in the convolution integral. -/
theorem cexp_neg_mul_smul_posConvolution (L : E →L[ℂ] E' →L[ℂ] F) (f : ℝ → E) (g : ℝ → E')
    (ν : Measure ℝ) (s : ℂ) (t : ℝ) :
    Complex.exp (-s * t) • posConvolution f g (L.bilinearRestrictScalars ℝ ℝ) ν t =
      posConvolution (fun u ↦ Complex.exp (-s * u) • f u) (fun u ↦ Complex.exp (-s * u) • g u)
        (L.bilinearRestrictScalars ℝ ℝ) ν t := by
  simp only [posConvolution, indicator]
  split_ifs
  · rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ContinuousLinearMap.bilinearRestrictScalars_apply,
      ContinuousLinearMap.coe_restrictScalars', map_smul, smul_apply,
      smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [smul_zero]

/-- **The convolution theorem for Laplace transforms.** If `f` and `g` have the absolutely
convergent Laplace transforms `a` and `b` at `s`, then their Laplace convolution
`(f ∗ g)(t) = ∫₀ᵗ L (f u) (g (t - u)) du` has the absolutely convergent Laplace transform
`L a b` at `s`. -/
theorem HasLaplace.posConvolution [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F]
    {f : ℝ → E} {g : ℝ → E'} {s : ℂ} {a : E} {b : E'} (hf : HasLaplace f s a)
    (hg : HasLaplace g s b) (L : E →L[ℂ] E' →L[ℂ] F) :
    HasLaplace (MeasureTheory.posConvolution f g (L.bilinearRestrictScalars ℝ ℝ)) s (L a b) := by
  have heq := funext (cexp_neg_mul_smul_posConvolution L f g volume s)
  refine .intro ?_ ?_
  · rw [heq]
    exact (integrable_posConvolution hf.integrableOn hg.integrableOn _).restrict
  · rw [heq, ← hf.integral_eq, ← hg.integral_eq, MeasureTheory.posConvolution,
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ indicator_of_mem ht _,
      integral_posConvolution hf.integrableOn hg.integrableOn,
      ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars']

end TauCeti
