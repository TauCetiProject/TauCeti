/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.RandomVariance
public import TauCeti.Probability.Malliavin.Divergence
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.Probability.Malliavin.IntegrationByParts

/-!
# The Malliavin–Stein bounds

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with
Malliavin derivative `D` and the pseudo-inverse `L⁻¹` of the Ornstein–Uhlenbeck generator. The
distance from the law of a functional `F` of `W` to a centred normal law is controlled by a
*random variance* `T` built from `DF`:

* if `F = δ(u)` is a divergence of `u`, then `T = ⟪DF, u⟫`;
* if `F` is centred, then `T = ⟪DF, -DL⁻¹F⟫`.

A centred `F` is a divergence of `-DL⁻¹F`
(`TauCeti.IsIsonormal.isDivergence_neg_malliavinDeriv_ouPseudoInverse`), so the second case is an
instance of the first. For a divergence `F = δ(u)` in `𝔻^{1,2}`,
`E[F g(F)] = E[g′(F) ⟪DF, u⟫]` for every `C¹` function `g` with bounded derivative
(`TauCeti.IsDivergence.integral_mul_comp`). The Stein bounds through a random variance then give,
for every `v > 0`,

* `tvDist (F, N(0, v)) ≤ (4 / v) E|v - T|`,
* `|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - T|` at every `z`, and
* `W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - T|`.

No relation between `v` and `E F²` is assumed, and the law of `F` needs no density. The total
variation distance `tvDist` is twice the one of the references, which explains the factor `4`.
The first two bounds hold for every `F`, since outside `𝔻^{1,2}` the derivative is `0` by
convention and their right sides are `4` and `1`.

## Main results

* `TauCeti.IsIsonormal.tvDist_map_le_of_isDivergence`,
  `TauCeti.IsIsonormal.abs_cdf_map_sub_le_of_isDivergence`,
  `TauCeti.IsIsonormal.wassersteinEDist_map_le_of_isDivergence`: the bounds for a divergence.
* `TauCeti.IsIsonormal.tvDist_map_le_of_integral_eq_zero`,
  `TauCeti.IsIsonormal.abs_cdf_map_sub_le_of_integral_eq_zero`,
  `TauCeti.IsIsonormal.wassersteinEDist_map_le_of_integral_eq_zero`: the bounds for a centred
  functional.

## References

* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Theorem 8.2.1, p. 136, (8.16), p. 138, and the remark after Example 8.2.2, p. 137.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 5.1.3, p. 91.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace NNReal ENNReal

namespace TauCeti

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {W : H → Ω → ℝ}
  {F : Lp ℝ 2 P} {u : Lp H 2 P}

namespace IsIsonormal

omit [CompleteSpace H] in
/-- Outside `𝔻^{1,2}` the derivative is `0` by convention, so `E|c - ⟪DF, w⟫| = |c|`. -/
private theorem integral_abs_sub_inner_malliavinDeriv_of_notMem [IsProbabilityMeasure P]
    (hF : F ∉ sobolev12 W P) (c : ℝ) (w : Ω → H) :
    ∫ ω, |c - ⟪malliavinDeriv W P F ω, w ω⟫| ∂P = |c| := by
  rw [malliavinDeriv_of_notMem hF, integral_congr_ae ((Lp.coeFn_zero H 2 P).mono fun ω hω ↦
    congrArg (fun x ↦ |c - ⟪x, w ω⟫|) hω)]
  simp

omit [CompleteSpace H] in
/-- Outside `𝔻^{1,2}` the total variation bound reads `tvDist ≤ 4`, which always holds. -/
private theorem tvDist_map_le_of_notMem [IsProbabilityMeasure P] (hF : F ∉ sobolev12 W P)
    (w : Ω → H) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, w ω⟫| ∂P := by
  rw [integral_abs_sub_inner_malliavinDeriv_of_notMem hF, abs_of_nonneg v.coe_nonneg,
    div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 hv)]
  refine tvDist_le_add.trans ?_
  simp only [probReal_univ]
  norm_num

omit [CompleteSpace H] in
/-- Outside `𝔻^{1,2}` the Kolmogorov bound reads `|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ 1`, which always
holds. -/
private theorem abs_cdf_map_sub_le_of_notMem [IsProbabilityMeasure P] (hF : F ∉ sobolev12 W P)
    (w : Ω → H) {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, w ω⟫| ∂P := by
  rw [integral_abs_sub_inner_malliavinDeriv_of_notMem hF, abs_of_nonneg v.coe_nonneg,
    div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 hv)]
  exact abs_cdf_sub_cdf_le_one _ _ z

/-! ### Divergences -/

/-- **The Malliavin–Stein bound in total variation, for a divergence.** For an isonormal process
on a complete `H`, let `F` be a divergence of `u`. Then for every `v > 0`,
`tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, u⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by
convention, the right side is `4` and the bound is trivial. -/
theorem tvDist_map_le_of_isDivergence (hW : IsIsonormal W P) (hu : IsDivergence W P u F)
    {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · exact Probability.tvDist_map_le_of_integral_mul_comp_eq
      (Lp.aestronglyMeasurable F).aemeasurable (L2.integrable_inner _ _)
      (fun _ hg _ hg' ↦ hu.integral_mul_comp hW hF hg hg') hv
  · exact tvDist_map_le_of_notMem hF _ hv

/-- **The Malliavin–Stein bound for the Kolmogorov distance, for a divergence.** For an isonormal
process on a complete `H`, let `F` be a divergence of `u`. Then for every `v > 0` and every `z`,
`|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - ⟪DF, u⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by
convention, the right side is `1` and the bound is trivial. -/
theorem abs_cdf_map_sub_le_of_isDivergence (hW : IsIsonormal W P) (hu : IsDivergence W P u F)
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · exact Probability.abs_cdf_map_sub_le_of_integral_mul_comp_eq
      (Lp.aestronglyMeasurable F).aemeasurable (L2.integrable_inner _ _)
      (fun _ hg _ hg' ↦ hu.integral_mul_comp hW hF hg hg') hv z
  · exact abs_cdf_map_sub_le_of_notMem hF _ hv z

/-- **The Malliavin–Stein bound in the Wasserstein distance, for a divergence.** For an isonormal
process on a complete `H`, let `F ∈ 𝔻^{1,2}` be a divergence of `u`. Then
`W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, u⟫|`. -/
theorem wassersteinEDist_map_le_of_isDivergence (hW : IsIsonormal W P) (hF : F ∈ sobolev12 W P)
    (hu : IsDivergence W P u F) :
    wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 - ⟪malliavinDeriv W P F ω, u ω⟫| ∂P) := by
  have := hW.isProbabilityMeasure
  exact Probability.wassersteinEDist_map_le_of_integral_mul_comp_eq
    (Lp.aestronglyMeasurable F).aemeasurable (L2.integrable_inner _ _)
    (fun _ hg _ hg' ↦ hu.integral_mul_comp hW hF hg hg')

/-! ### Centred functionals -/

omit [CompleteSpace H] in
/-- The integrand `|c - ⟪DF, -w⟫|` is the same whether `w` is negated in `L²(P; H)` or
pointwise. -/
private theorem integral_abs_sub_inner_neg (c : ℝ) (F : Lp ℝ 2 P) (w : Lp H 2 P) :
    ∫ ω, |c - ⟪malliavinDeriv W P F ω, (-w) ω⟫| ∂P =
      ∫ ω, |c - ⟪malliavinDeriv W P F ω, -w ω⟫| ∂P :=
  integral_congr_ae ((Lp.coeFn_neg w).mono fun ω hω ↦ by simp only [hω, Pi.neg_apply])

/-- **The Malliavin–Stein bound in total variation, for a centred functional.** For an isonormal
process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0`,
`tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, -DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by
convention, the right side is `4` and the bound is trivial. -/
theorem tvDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  rw [← integral_abs_sub_inner_neg]
  exact hW.tvDist_map_le_of_isDivergence
    (hW.isDivergence_neg_malliavinDeriv_ouPseudoInverse hF0) hv

/-- **The Malliavin–Stein bound for the Kolmogorov distance, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0` and every `z`,
`|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - ⟪DF, -DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0`
by convention, the right side is `1` and the bound is trivial. -/
theorem abs_cdf_map_sub_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  rw [← integral_abs_sub_inner_neg]
  exact hW.abs_cdf_map_sub_le_of_isDivergence
    (hW.isDivergence_neg_malliavinDeriv_ouPseudoInverse hF0) hv z

/-- **The Malliavin–Stein bound in the Wasserstein distance, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ 𝔻^{1,2}`,
`W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, -DL⁻¹F⟫|`. -/
theorem wassersteinEDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) :
    wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) := by
  rw [← integral_abs_sub_inner_neg]
  exact hW.wassersteinEDist_map_le_of_isDivergence hF
    (hW.isDivergence_neg_malliavinDeriv_ouPseudoInverse hF0)

end IsIsonormal

end TauCeti
