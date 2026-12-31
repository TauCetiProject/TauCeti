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

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with
Malliavin derivative `D`, and let `F ∈ 𝔻^{1,2}` be a divergence of `u ∈ L²(P; H)`. Then
`E[F f(F)] = E[f′(F) ⟪DF, u⟫]` for every `C¹` function `f` with bounded derivative, so Stein's
method bounds the distance from the law of `F` to a normal law by the mean distance from the random
variable `⟪DF, u⟫` to the variance:

* `tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, u⟫|` for every `v > 0`;
* `|P(F ≤ z) - N(0, v)(-∞, z]| ≤ (1 / v) E|v - ⟪DF, u⟫|` for every `v > 0` and every real `z`;
* `W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, u⟫|`.

A centred `F ∈ 𝔻^{1,2}` is a divergence of `u = −DL⁻¹F`, with `L⁻¹` the
pseudo-inverse of the Ornstein–Uhlenbeck generator, which gives the same bounds with the random
variance `⟪DF, −DL⁻¹F⟫`. None of these statements relates `v` to the variance of `F` or assumes
that `F` has a density. The bounds for the total variation distance and for the distribution
functions hold for every divergence and every centred `F ∈ L²(P)`: outside `𝔻^{1,2}` the derivative
is `0` by convention, and their right sides are `4` and `1`.

## Main results

* `TauCeti.IsDivergence.tvDist_map_le`, `TauCeti.IsDivergence.abs_cdf_map_sub_le`,
  `TauCeti.IsDivergence.wassersteinEDist_map_le`: the bounds for a divergence, the first two
  without assuming `F ∈ 𝔻^{1,2}`.
* `TauCeti.IsIsonormal.tvDist_map_le_of_integral_eq_zero`,
  `TauCeti.IsIsonormal.abs_cdf_map_sub_le_of_integral_eq_zero`,
  `TauCeti.IsIsonormal.wassersteinEDist_map_le_of_integral_eq_zero`: the bounds for a centred
  functional, the first two without assuming `F ∈ 𝔻^{1,2}`.
* `TauCeti.IsIsonormal.tvDist_map_le_of_isDivergence`: the three bounds together, for a divergence
  in `𝔻^{1,2}`.
* `TauCeti.IsIsonormal.tvDist_map_le_of_mem_sobolev12`: the three bounds together, for a centred
  functional in `𝔻^{1,2}`.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 5.1.3, p. 91.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Theorem 8.2.1, p. 136, Example 8.2.2, p. 137, and (8.16), p. 138.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}
  {F : Lp ℝ 2 P} {u : Lp H 2 P}

omit [CompleteSpace H] in
/-- Outside `𝔻^{1,2}` the derivative is `0` by convention, so `(c / v) E|v - ⟪DF, u⟫| = c`. -/
private theorem div_mul_integral_abs_sub_inner_malliavinDeriv_of_notMem [IsProbabilityMeasure P]
    (hF : F ∉ sobolev12 W P) (u : Lp H 2 P) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    c / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P = c := by
  rw [malliavinDeriv_of_notMem hF, integral_congr_ae ((Lp.coeFn_zero H 2 P).mono fun ω hω ↦
    congrArg (fun x ↦ |(v : ℝ) - ⟪x, u ω⟫|) hω)]
  simp [hv]

/-! ### Divergences -/

namespace IsDivergence

/-- **The Malliavin–Stein bound in total variation, for a divergence.** For an isonormal process
on a complete `H`, let `F` be a divergence of `u`. Then for every `v > 0`,
`tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, u⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by convention,
the right side is `4` and the bound is trivial. -/
theorem tvDist_map_le (hu : IsDivergence W P u F) (hW : IsIsonormal W P) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · refine (Lp.aestronglyMeasurable F).aemeasurable.tvDist_map_le_of_integral_mul_comp_eq
      (L2.integrable_inner (𝕜 := ℝ) _ _) hv fun f hf ↦ ?_
    have hf := mem_tvSteinClass.1 hf
    exact hu.integral_mul_comp hW hF hf.1 ⟨_, hf.2.2⟩
  · rw [div_mul_integral_abs_sub_inner_malliavinDeriv_of_notMem hF u hv]
    refine tvDist_le_add.trans ?_
    simp only [probReal_univ]
    norm_num

/-- **The Malliavin–Stein bound for the distribution functions, for a divergence.** For an
isonormal process on a complete `H`, let `F` be a divergence of `u`. Then for every `v > 0` and
every `z`, `|P(F ≤ z) - N(0, v)(-∞, z]| ≤ (1 / v) E|v - ⟪DF, u⟫|`. For `F ∉ 𝔻^{1,2}`, where
`DF = 0` by convention, the right side is `1` and the bound is trivial. -/
theorem abs_cdf_map_sub_le (hu : IsDivergence W P u F) (hW : IsIsonormal W P) {v : ℝ≥0}
    (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · refine (abs_cdf_sub_cdf_le_kolmogorovDist _ _ z).trans <|
      (Lp.aestronglyMeasurable F).aemeasurable.kolmogorovDist_map_le_of_integral_mul_comp_eq
        (L2.integrable_inner (𝕜 := ℝ) _ _) hv fun f hf ↦ ?_
    have hf := mem_kolSteinClass.1 hf
    exact hu.integral_mul_comp hW hF hf.1 ⟨_, hf.2.2⟩
  · rw [div_mul_integral_abs_sub_inner_malliavinDeriv_of_notMem hF u hv]
    exact abs_cdf_sub_cdf_le_one _ _ z

/-- **The Malliavin–Stein bound in the Wasserstein distance, for a divergence.** For an isonormal
process on a complete `H`, let `F ∈ 𝔻^{1,2}` be a divergence of `u`. Then
`W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, u⟫|`. -/
theorem wassersteinEDist_map_le (hu : IsDivergence W P u F) (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) :
    wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) := by
  have := hW.isProbabilityMeasure
  refine (Lp.aestronglyMeasurable F).aemeasurable.wassersteinEDist_map_le_of_integral_mul_comp_eq
    (L2.integrable_inner (𝕜 := ℝ) _ _) fun f hf ↦ ?_
  obtain ⟨hfd, -, hf', hlip⟩ := mem_steinClass.1 hf
  exact hu.integral_mul_comp hW hF (contDiff_one_iff_deriv.2 ⟨hfd, hlip.continuous⟩) ⟨_, hf'⟩

end IsDivergence

namespace IsIsonormal

/-- **The Malliavin–Stein bounds for a divergence.** Let `F ∈ 𝔻^{1,2}` be a divergence of
`u ∈ L²(P; H)`, for an isonormal process. For every `v > 0` the total variation distance from the
law of `F` to `N(0, v)` is at most `(4 / v) E|v - ⟪DF, u⟫|`, and the distribution functions differ
at every point by at most `(1 / v) E|v - ⟪DF, u⟫|`. The `1`-Wasserstein distance to `N(0, 1)` is at
most `√(2/π) E|1 - ⟪DF, u⟫|`. -/
theorem tvDist_map_le_of_isDivergence (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hu : IsDivergence W P u F) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
        4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P ∧
      (∀ z, |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
        1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) ∧
      wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) :=
  ⟨hu.tvDist_map_le hW hv, hu.abs_cdf_map_sub_le hW hv, hu.wassersteinEDist_map_le hW hF⟩

/-! ### Centred functionals -/

/-- A centred functional `F` is a divergence of `−DL⁻¹F`. -/
private theorem isDivergence_of_integral_eq_zero (hW : IsIsonormal W P)
    (hF0 : ∫ ω, F ω ∂P = 0) :
    IsDivergence W P (-malliavinDeriv W P (ouPseudoInverse W P F)) F := by
  have := hW.isProbabilityMeasure
  simpa only [hF0, toL2_const, map_zero, sub_zero] using
    hW.isDivergence_neg_malliavinDeriv_ouPseudoInverse F

omit [CompleteSpace H] in
/-- The integral `E|c - ⟪DF, −w⟫|` is the same whether `w` is negated in `L²(P; H)` or
pointwise. -/
private theorem integral_abs_sub_inner_neg (c : ℝ) (F : Lp ℝ 2 P) (w : Lp H 2 P) :
    ∫ ω, |c - ⟪malliavinDeriv W P F ω, (-w) ω⟫| ∂P =
      ∫ ω, |c - ⟪malliavinDeriv W P F ω, -w ω⟫| ∂P :=
  integral_congr_ae ((Lp.coeFn_neg w).mono fun ω hω ↦ by simp only [hω, Pi.neg_apply])

/-- **The Malliavin–Stein bound in total variation, for a centred functional.** For an isonormal
process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0`,
`tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, −DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by
convention, the right side is `4` and the bound is trivial. -/
theorem tvDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  rw [← integral_abs_sub_inner_neg]
  exact (hW.isDivergence_of_integral_eq_zero hF0).tvDist_map_le hW hv

/-- **The Malliavin–Stein bound for the distribution functions, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0` and every `z`,
`|P(F ≤ z) - N(0, v)(-∞, z]| ≤ (1 / v) E|v - ⟪DF, −DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0`
by convention, the right side is `1` and the bound is trivial. -/
theorem abs_cdf_map_sub_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  rw [← integral_abs_sub_inner_neg]
  exact (hW.isDivergence_of_integral_eq_zero hF0).abs_cdf_map_sub_le hW hv z

/-- **The Malliavin–Stein bound in the Wasserstein distance, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ 𝔻^{1,2}`,
`W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, −DL⁻¹F⟫|`. -/
theorem wassersteinEDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) :
    wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω,
        -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) := by
  rw [← integral_abs_sub_inner_neg]
  exact (hW.isDivergence_of_integral_eq_zero hF0).wassersteinEDist_map_le hW hF

/-- **The Malliavin–Stein bounds for a centred functional.** Let `F ∈ 𝔻^{1,2}` be centred, for an
isonormal process on a complete `H`, with random variance `T = ⟪DF, −DL⁻¹F⟫`. For every `v > 0` the
total variation distance from the law of `F` to `N(0, v)` is at most `(4 / v) E|v - T|`, and the
distribution functions differ at every point by at most `(1 / v) E|v - T|`. The `1`-Wasserstein
distance to `N(0, 1)` is at most `√(2/π) E|1 - T|`. -/
theorem tvDist_map_le_of_mem_sobolev12 (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
        4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P ∧
      (∀ z, |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
        1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) ∧
      wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
        ENNReal.ofReal (√(2 / Real.pi) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω,
          -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) :=
  ⟨hW.tvDist_map_le_of_integral_eq_zero hF0 hv,
    hW.abs_cdf_map_sub_le_of_integral_eq_zero hF0 hv,
    hW.wassersteinEDist_map_le_of_integral_eq_zero hF hF0⟩

end IsIsonormal

end TauCeti
