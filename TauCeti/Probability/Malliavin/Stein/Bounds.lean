/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.RandomVariance
public import TauCeti.Probability.Malliavin.Divergence
public import TauCeti.Probability.Malliavin.OrnsteinUhlenbeck
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Malliavin.ChainRule
import TauCeti.Probability.Malliavin.IntegrationByParts

/-!
# The Malliavin–Stein bounds

Let `W` be an isonormal Gaussian process on a complete real inner product space `H`, with
Malliavin derivative `D` and the pseudo-inverse `L⁻¹` of the Ornstein–Uhlenbeck generator. The
distance from the law of a functional `F` of `W` to a centred normal law is controlled by a
*random variance* `T` built from `DF`:

* if `F = δ(u)` is a divergence of `u`, then `T = ⟪DF, u⟫`;
* if `F` is centred, then `T = ⟪DF, -DL⁻¹F⟫`.

For `F ∈ 𝔻^{1,2}`, in both cases `E[F g(F)] = E[g′(F) T]` for every `C¹` function `g` with bounded
derivative: by the chain rule and the divergence relation in the first case, and by Malliavin
integration by parts in the second. The Stein bounds through a random variance then give, for
every `v > 0`,

* `tvDist (F, N(0, v)) ≤ (4 / v) E|v - T|`,
* `|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - T|` at every `z`, and
* `W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - T|`.

No relation between `v` and `E F²` is assumed, and the law of `F` needs no density. The total
variation distance `tvDist` is twice the one of the references, which explains the factor `4`.
The first two bounds hold for every `F`, since outside `𝔻^{1,2}` the derivative is `0` by
convention and their right sides are `4` and `1`.

## Main results

* `TauCeti.IsDivergence.integral_mul_comp`: `E[F g(F)] = E[g′(F) ⟪DF, u⟫]` for a divergence
  `F = δ(u)` in `𝔻^{1,2}`.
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

/-- **The divergence relation for functions of a divergence.** For an isonormal process on a
complete `H`, let `F ∈ 𝔻^{1,2}` be a divergence of `u`. Then for every `C¹` function `g` with
bounded derivative, `E[F g(F)] = E[g′(F) ⟪DF, u⟫]`. -/
theorem IsDivergence.integral_mul_comp (hW : IsIsonormal W P) (hu : IsDivergence W P u F)
    (hF : F ∈ sobolev12 W P) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ C, ∀ x, |deriv g x| ≤ C) :
    ∫ ω, F ω * g (F ω) ∂P = ∫ ω, deriv g (F ω) * ⟪malliavinDeriv W P F ω, u ω⟫ ∂P := by
  have := hW.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hg'
  -- `g(F)` and `g′(F) DF` are square integrable, and form a pair of the graph of `D`.
  have hm : MemLp (fun ω ↦ g (F ω)) 2 P :=
    LipschitzWith.comp_memLp_of_isFiniteMeasure (lipschitzWith_of_norm_fderiv_le
      (hg.differentiable one_ne_zero) fun x ↦ by
        rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
        exact hC x) (Lp.memLp F)
  have hd : MemLp (fun ω ↦ deriv g (F ω) • malliavinDeriv W P F ω) 2 P :=
    (memLp_top_of_bound ((hg.continuous_deriv le_rfl).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F)) C (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le
        (hC _))).smul (Lp.memLp (malliavinDeriv W P F))
  obtain ⟨hΦ, hDΦ⟩ := hW.mem_malliavinGraph_iff.1 (mk_mem_malliavinGraph_comp_real
    (mk_malliavinDeriv_mem_malliavinGraph hF) hg hC hm.coeFn_toLp hd.coeFn_toLp)
  -- The divergence relation tested against `g(F)`.
  have h := isDivergence_iff.1 hu _ hΦ
  rw [hDΦ, L2.inner_def, L2.inner_def] at h
  refine (integral_congr_ae (hm.coeFn_toLp.mono fun ω hω ↦ ?_)).trans (h.trans
    (integral_congr_ae (hd.coeFn_toLp.mono fun ω hω ↦ ?_)))
  · simp [hω]
  · simp only [hω, real_inner_smul_left]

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
    div_mul_cancel₀ _ (NNReal.coe_ne_zero.2 hv), abs_sub_le_iff]
  constructor <;> linarith [cdf_nonneg (P.map F) z, cdf_le_one (P.map F) z,
    cdf_nonneg (gaussianReal 0 v) z, cdf_le_one (gaussianReal 0 v) z]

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
      ((Lp.memLp F).integrable one_le_two) (L2.integrable_inner _ _)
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
      ((Lp.memLp F).integrable one_le_two) (L2.integrable_inner _ _)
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
    ((Lp.memLp F).integrable one_le_two) (L2.integrable_inner _ _)
    (fun _ hg _ hg' ↦ hu.integral_mul_comp hW hF hg hg')

/-! ### Centred functionals -/

/-- For a centred `F ∈ 𝔻^{1,2}`, `E[F g(F)] = E[g′(F) ⟪DF, -DL⁻¹F⟫]`: Malliavin integration by
parts with `E F = 0`. -/
private theorem integral_mul_comp_of_integral_eq_zero (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg' : ∃ C, ∀ x, |deriv g x| ≤ C) :
    ∫ ω, F ω * g (F ω) ∂P = ∫ ω, deriv g (F ω) *
      ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫ ∂P := by
  rw [hW.integral_mul_comp hF hg hg', hF0, zero_mul, zero_add]

omit [CompleteSpace H] in
/-- The random variance `⟪DF, -DL⁻¹F⟫` is integrable. -/
private theorem integrable_inner_neg_malliavinDeriv_ouPseudoInverse (F : Lp ℝ 2 P) :
    Integrable (fun ω ↦
      ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫) P := by
  simpa only [inner_neg_right, Pi.neg_def] using (L2.integrable_inner (𝕜 := ℝ) _ _).neg

/-- **The Malliavin–Stein bound in total variation, for a centred functional.** For an isonormal
process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0`,
`tvDist (F, N(0, v)) ≤ (4 / v) E|v - ⟪DF, -DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0` by
convention, the right side is `4` and the bound is trivial. -/
theorem tvDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map F) (gaussianReal 0 v) ≤
      4 / v * ∫ ω, |(v : ℝ) -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · exact Probability.tvDist_map_le_of_integral_mul_comp_eq
      ((Lp.memLp F).integrable one_le_two) (integrable_inner_neg_malliavinDeriv_ouPseudoInverse F)
      (fun _ hg _ hg' ↦ integral_mul_comp_of_integral_eq_zero hW hF hF0 hg hg') hv
  · exact tvDist_map_le_of_notMem hF _ hv

/-- **The Malliavin–Stein bound for the Kolmogorov distance, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ L²(P)`, for every `v > 0` and every `z`,
`|P(F ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - ⟪DF, -DL⁻¹F⟫|`. For `F ∉ 𝔻^{1,2}`, where `DF = 0`
by convention, the right side is `1` and the bound is trivial. -/
theorem abs_cdf_map_sub_le_of_integral_eq_zero (hW : IsIsonormal W P) (hF0 : ∫ ω, F ω ∂P = 0)
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map F) z - cdf (gaussianReal 0 v) z| ≤
      1 / v * ∫ ω, |(v : ℝ) -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P := by
  have := hW.isProbabilityMeasure
  by_cases hF : F ∈ sobolev12 W P
  · exact Probability.abs_cdf_map_sub_le_of_integral_mul_comp_eq
      ((Lp.memLp F).integrable one_le_two) (integrable_inner_neg_malliavinDeriv_ouPseudoInverse F)
      (fun _ hg _ hg' ↦ integral_mul_comp_of_integral_eq_zero hW hF hF0 hg hg') hv z
  · exact abs_cdf_map_sub_le_of_notMem hF _ hv z

/-- **The Malliavin–Stein bound in the Wasserstein distance, for a centred functional.** For an
isonormal process on a complete `H` and a centred `F ∈ 𝔻^{1,2}`,
`W₁ (F, N(0, 1)) ≤ √(2/π) E|1 - ⟪DF, -DL⁻¹F⟫|`. -/
theorem wassersteinEDist_map_le_of_integral_eq_zero (hW : IsIsonormal W P)
    (hF : F ∈ sobolev12 W P) (hF0 : ∫ ω, F ω ∂P = 0) :
    wassersteinEDist 1 (P.map F) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 -
        ⟪malliavinDeriv W P F ω, -malliavinDeriv W P (ouPseudoInverse W P F) ω⟫| ∂P) := by
  have := hW.isProbabilityMeasure
  exact Probability.wassersteinEDist_map_le_of_integral_mul_comp_eq
    ((Lp.memLp F).integrable one_le_two) (integrable_inner_neg_malliavinDeriv_ouPseudoInverse F)
    (fun _ hg _ hg' ↦ integral_mul_comp_of_integral_eq_zero hW hF hF0 hg hg')

end IsIsonormal

end TauCeti
