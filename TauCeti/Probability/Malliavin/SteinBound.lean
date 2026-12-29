/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Malliavin.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Stein.Kernel

/-!
# The Malliavin–Stein bounds

Let `W` be an isonormal Gaussian process on a real inner product space `H`, with
Malliavin derivative `D`, and let `F ∈ 𝔻^{1,2}` be a divergence of `u ∈ L²(P; H)`. Then
`E[F f(F)] = E[f′(F) ⟪DF, u⟫]` for every `C¹` function `f` with bounded derivative, so Stein's
method bounds the distance from the law of `F` to a normal law by the mean distance from the random
variable `⟪DF, u⟫` to the variance:

* `tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, u⟫|` for every `v > 0`;
* `|P(F ≤ z) - N(0, v)(-∞, z]| ≤ (1 / v) E|v - ⟪DF, u⟫|` for every `v > 0` and every real `z`;
* `W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, u⟫|`.

For complete `H`, a centred `F ∈ 𝔻^{1,2}` is a divergence of `u = −DL⁻¹F`, with `L⁻¹` the
pseudo-inverse of the Ornstein–Uhlenbeck generator, which gives the same bounds with the random
variance `⟪DF, −DL⁻¹F⟫`. Neither statement relates `v` to the variance of `F` or assumes that `F`
has a density.

## Main results

* `TauCeti.IsIsonormal.tvDist_map_le_of_isDivergence`: the three bounds for a divergence.
* `TauCeti.IsIsonormal.tvDist_map_le_of_mem_sobolev12`: the three bounds for a centred functional.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 5.1.3, p. 91.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Theorem 8.2.1, p. 136, Example 8.2.2, p. 137, and (8.16), p. 138.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal RealInnerProductSpace

namespace TauCeti.IsIsonormal

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

/-- **The Malliavin–Stein bounds for a divergence.** Let `F ∈ 𝔻^{1,2}` be a divergence of
`u ∈ L²(P; H)`, for an isonormal process. For every `v > 0` the total variation distance from the
law of `F` to `N(0, v)` is at most `(4 / v) E|v - ⟪DF, u⟫|`, and the distribution functions differ
at every point by at most `(1 / v) E|v - ⟪DF, u⟫|`. The `1`-Wasserstein distance to `N(0, 1)` is at
most `√(2/π) E|1 - ⟪DF, u⟫|`. -/
theorem tvDist_map_le_of_isDivergence (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) {u : Lp H 2 P} (hu : IsDivergence W P u F) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
        4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P ∧
      (∀ z, |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
        1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) ∧
      wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) := by
  have := hW.isProbabilityMeasure
  have hFm : AEMeasurable F P := (Lp.aestronglyMeasurable F).aemeasurable
  have hT : Integrable (fun ω ↦ ⟪malliavinDeriv W P F ω, u ω⟫) P := L2.integrable_inner (𝕜 := ℝ) _ _
  refine ⟨tvDist_map_le_of_integral_mul_comp_eq hFm hT hv fun f hf ↦ ?_, fun z ↦
    (abs_cdf_sub_cdf_le_kolmogorovDist _ _ z).trans <|
      kolmogorovDist_map_le_of_integral_mul_comp_eq hFm hT hv fun f hf ↦ ?_,
    wassersteinEDist_map_le_of_integral_mul_comp_eq hFm hT fun f hf ↦ ?_⟩
  · have hf := mem_tvSteinClass.1 hf
    exact hu.integral_mul_comp hW hF hf.1 ⟨_, hf.2.2⟩
  · have hf := mem_kolSteinClass.1 hf
    exact hu.integral_mul_comp hW hF hf.1 ⟨_, hf.2.2⟩
  · obtain ⟨hfd, -, hf', hlip⟩ := mem_steinClass.1 hf
    exact hu.integral_mul_comp hW hF (contDiff_one_iff_deriv.2 ⟨hfd, hlip.continuous⟩) ⟨_, hf'⟩

variable [CompleteSpace H] in
/-- **The Malliavin–Stein bounds for a centred functional.** Let `F ∈ 𝔻^{1,2}` be centred, for an
isonormal process on a complete `H`, with random variance `T = ⟪DF, −DL⁻¹F⟫`. For every `v > 0` the
total variation distance from the law of `F` to `N(0, v)` is at most `(4 / v) E|v - T|`, and the
distribution functions differ at every point by at most `(1 / v) E|v - T|`. The `1`-Wasserstein
distance to `N(0, 1)` is at most `√(2/π) E|1 - T|`. -/
theorem tvDist_map_le_of_mem_sobolev12 (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
        4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P ∧
      (∀ z, |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
        1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) ∧
      wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) := by
  have := hW.isProbabilityMeasure
  have hu := hW.isDivergence_neg_malliavinDeriv_ouPseudoInverse F
  rw [hF0, toL2_const, map_zero, sub_zero] at hu
  -- Pass from the class `-DL⁻¹F` to its pointwise values.
  have hneg := Lp.coeFn_neg (malliavinDeriv W P (ouPseudoInverse W P F))
  have hcongr (c : ℝ) : ∫ ω, |c - ⟪malliavinDeriv W P F ω,
      (-malliavinDeriv W P (ouPseudoInverse W P F)) ω⟫| ∂P = ∫ ω, |c - ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P :=
    integral_congr_ae (hneg.mono fun ω hω ↦ by simp only [hω, Pi.neg_apply])
  simpa only [hcongr] using hW.tvDist_map_le_of_isDivergence hF hu hv

end TauCeti.IsIsonormal
