/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Topology.Algebra.Monoid

/-!
# The norming and centering constants of a domain of attraction

Let `X 0, X 1, …` be independent identically distributed real random variables with sums
`S n = X 0 + ⋯ + X (n - 1)`, and suppose that `(S n - b n) / a n` converges in distribution to a
law `ν`, with `a n > 0` for large `n`. If `ν` is not a point mass, then `a n → ∞` and
`b n / (n a n) → 0`. If `ν` is stable with index `α`, then `a` is regularly varying with index
`1 / α`: `a n = n ^ (1 / α) L(n)` for `n ≥ 1`, with `L` measurable and slowly varying, that is,
regularly varying with index `0`. This holds for every choice of the constants, not only for a
monotone or an explicit one. It gives the growth of the scale at which limit theorems for `S n` are
stated.

The centering `b` plays no role in the proofs of the results on `a`. With `φ` and `ψ` the
characteristic functions of `X 0` and `ν`, the convergence in distribution gives

  `‖φ(t / a n)‖ ^ n → ‖ψ(t)‖` for every `t`

(`ProbabilityTheory.iIndepFun.tendsto_norm_charFun_pow_of_tendstoInDistribution`), and the results
are first proved for any real sequence `a` with this property, for `|a n|` in place of `a n`. The
squares of these moduli are the characteristic functions of the symmetrized sums
(`MeasureTheory.Measure.charFun_map_smul_sub_prod_iidSumLaw`). These sums therefore converge in
distribution (`TauCeti.tendstoInDistribution_smul_sub_prod_iidSumLaw_iff`), and the convergence of
the moduli is locally uniform.

* If `a` had a bounded subsequence, then `‖φ(v)‖ ^ n = ‖φ(v a n / a n)‖ ^ n` would stay away from
  `0` along it for all small `v`, so `‖φ‖ = 1` near `0` and both laws would be point masses.
* If `n i → ∞` and `m i / n i → r > 0`, then
  `‖φ(t / a (n i))‖ ^ m i = (‖φ(t / a (n i))‖ ^ n i) ^ (m i / n i)` tends to
  `‖ψ(t)‖ ^ r = ‖ψ(r ^ (1 / α) t)‖`, and the convergence of types theorem, applied to the
  symmetrized sums of `m i` terms, gives `|a (m i)| / |a (n i)| → r ^ (1 / α)`. This is
  regular variation of `|a|`, by which the ratios also converge for `r = 0`.

For the centering, `(S n - b n) / a n` has the law of the sum of `n` independent random variables
with the law of `(X 0 - b n / n) / a n`. These laws converge to the point mass at `0`. If `X 0` is
not almost surely constant, this forces `1 / a n → 0`, so the laws of `X 0 / a n` converge to the
same point mass. The two variables differ by the constant `b n / (n a n)`, which therefore tends to
`0` (`MeasureTheory.TendstoInDistribution.exists_tendsto_sub_div_and_map_eq`).

## Main results

* `TauCeti.tendsto_abs_atTop_of_tendsto_norm_charFun_pow`,
  `TauCeti.isRegularlyVarying_abs_of_tendsto_norm_charFun_pow`: the results for a real sequence `a`
  with convergent moduli, where `ν` is not a point mass, respectively is stable with index `α`.
* `TauCeti.tendsto_abs_atTop_of_tendsto_norm_charFun_pow_of_ne_zero`: `|a n| → ∞` for any `ν`, if
  `μ` is not a point mass and `a n ≠ 0` for large `n`.
* `TauCeti.not_isDegenerate_of_tendsto_norm_charFun_pow`: if `ν` is not a point mass, neither is
  `μ`.
* `ProbabilityTheory.iIndepFun.tendsto_norming_atTop`: `a n → ∞` when `ν` is not a point mass.
* `ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming_of_map`,
  `ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming`: `b n / (n a n) → 0` when
  the law of `X 0` is not a point mass, in particular when `ν` is not a point mass.
* `ProbabilityTheory.iIndepFun.isRegularlyVarying_abs_norming`,
  `ProbabilityTheory.iIndepFun.isRegularlyVarying_norming`: `x ↦ |a ⌈x⌉₊|`, and `x ↦ a ⌈x⌉₊` if
  `a n > 0` for large `n`, is regularly varying with index `1 / α`.
* `ProbabilityTheory.iIndepFun.tendsto_norming_div`: `a (m i) / a (n i) → r ^ (1 / α)` when
  `n i → ∞` and `m i / n i → r`.
* `ProbabilityTheory.iIndepFun.exists_forall_abs_norming_div_le`: Potter's bounds. For `ε > 0` and
  some constant `C`, `|a m / a n| ≤ C max ((m / n) ^ (1 / α + ε)) ((m / n) ^ (1 / α - ε))` for all
  `m, n ≥ 1`, whatever the sign of the constants.
* `ProbabilityTheory.iIndepFun.eventually_rpow_le_and_le_rpow_abs_norming`: for `ε > 0`,
  `n ^ (1 / α - ε) ≤ |a n| ≤ n ^ (1 / α + ε)` for all large `n`.
* `ProbabilityTheory.iIndepFun.exists_isRegularlyVarying_zero_norming`: `a n = n ^ (1 / α) L(n)` for
  `n ≥ 1`, with `L` measurable and slowly varying.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters-Noordhoff, 1971, (2.1.4), p. 38, and (2.2.18), p. 46.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of
  Mathematics and its Applications 27, Cambridge University Press, 1987, §8.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

namespace TauCeti

variable {μ ν : Measure ℝ} {α : ℝ} {a : ℕ → ℝ}

/-! ### Constants with convergent moduli of characteristic functions -/

section Modulus

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t` along constants that are nonzero
for large `n` and have a bounded subsequence, then the characteristic function of `μ` has modulus
one near `0`. -/
private theorem eventually_norm_charFun_eq_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖))
    (ha0 : ∀ᶠ n in atTop, a n ≠ 0) (ha : ¬ Tendsto (fun n ↦ |a n|) atTop atTop) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ‖charFun μ v‖ = 1 := by
  -- The symmetrized sums divided by `a n` converge weakly.
  have hlim := ((tendstoInDistribution_smul_sub_prod_iidSumLaw_iff (μ := μ) (ν := ν)
    (k := fun n ↦ n) (r := fun n ↦ (a n)⁻¹)).2
      (by simpa only [smul_eq_mul, inv_mul_eq_div] using h)).tendsto
  set ρ₀ := ((ν.prod ν).map fun p ↦ p.1 - p.2).toProbabilityMeasure
  -- A subsequence `a (k j)` converges, to `a₀` say.
  obtain ⟨M, hM⟩ : ∃ M, ∃ᶠ n in atTop, a n ∈ Metric.ball 0 M := by
    simpa only [tendsto_atTop, not_forall, not_eventually, not_le, mem_ball_zero_iff,
      Real.norm_eq_abs] using ha
  obtain ⟨a₀, -, k, hk, hka⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_ball hM
  -- Then `‖φ v‖ ^ (2 k j) = ‖φ (v a (k j) / a (k j))‖ ^ (2 k j) → ‖ψ (v a₀)‖ ^ 2`, so `‖φ v‖ = 1`
  -- wherever `ψ (v a₀) ≠ 0`, hence near `0`.
  have hcont : Tendsto (fun v ↦ charFun (ρ₀ : Measure ℝ) (v * a₀)) (𝓝 0) (𝓝 1) := by
    have := (continuous_charFun_of_opensMeasurableSpace (μ := (ρ₀ : Measure ℝ))).comp
      (continuous_mul_const a₀)
    simpa [Function.comp_def] using this.tendsto 0
  filter_upwards [hcont.eventually_ne one_ne_zero] with v hv
  by_contra hne
  have hlt : ‖charFun μ v‖ < 1 := (norm_charFun_le_one v).lt_of_ne hne
  refine hv (tendsto_nhds_unique (tendsto_charFun_apply_of_tendsto (hlim.comp hk.tendsto_atTop)
    (hka.const_mul v)) ?_)
  have hpow := ((continuous_ofReal.tendsto _).comp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp hk.tendsto_atTop)).pow 2
  rw [ofReal_zero, zero_pow two_ne_zero] at hpow
  refine hpow.congr' ?_
  filter_upwards [hk.tendsto_atTop.eventually ha0] with j hj
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]
  rw [Measure.charFun_map_smul_sub_prod_iidSumLaw, smul_eq_mul, inv_mul_eq_div,
    mul_div_cancel_right₀ v hj]

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `μ` is a probability law
that is not a point mass and `a n ≠ 0` for large `n`, then `|a n| → ∞`. The limit `ν` may be a point
mass. -/
theorem tendsto_abs_atTop_of_tendsto_norm_charFun_pow_of_ne_zero [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖)) :
    Tendsto (fun n ↦ |a n|) atTop atTop := by
  have : IsProbabilityMeasure ν :=
    ν.norm_charFun_zero_eq_one_iff.1 (tendsto_nhds_unique (h 0) (by simp))
  by_contra hcon
  exact hμ (isDegenerate_of_frequently_norm_charFun_eq_one μ
    ((eventually_norm_charFun_eq_one h ha hcon).filter_mono nhdsWithin_le_nhds).frequently)

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `ν` is not a point mass,
then `μ` is not a point mass. -/
theorem not_isDegenerate_of_tendsto_norm_charFun_pow (hν : ¬ IsDegenerate ν)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖)) :
    ¬ IsDegenerate μ := fun hdeg ↦
  hν <| isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦
    tendsto_nhds_unique (h t) (by simp [hdeg.norm_charFun_eq_one])

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `μ` is a probability law and
`ν` is not a point mass, then `|a n| → ∞`. -/
theorem tendsto_abs_atTop_of_tendsto_norm_charFun_pow [IsProbabilityMeasure μ]
    (hν : ¬ IsDegenerate ν)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖)) :
    Tendsto (fun n ↦ |a n|) atTop atTop := by
  obtain ⟨t₁, ht₁⟩ : ∃ t, ‖charFun ν t‖ ≠ 1 := by
    by_contra! H
    exact hν (isDegenerate_of_forall_norm_charFun_eq_one ν H)
  -- `a n ≠ 0` for large `n`, as `‖φ (t₁ / a n)‖ ^ n = 1` when `a n = 0`.
  exact tendsto_abs_atTop_of_tendsto_norm_charFun_pow_of_ne_zero
    (not_isDegenerate_of_tendsto_norm_charFun_pow hν h)
    (((h t₁).eventually_ne ht₁).mono fun n hn h0 ↦ hn (by simp [h0])) h

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `μ` is a probability law and
`ν` is stable with index `α`, then
`‖charFun μ (c j * t / a (m j))‖ ^ m j → ‖charFun ν (r ^ (1 / α) * t)‖`, with
`c j = |a (m j)| / |a (n j)|`, for all sequences with `m j → ∞`, `n j → ∞` and
`m j / n j → r > 0`. -/
private theorem tendsto_norm_charFun_rescaled_pow [IsProbabilityMeasure μ]
    (hν : IsStableLawWithIndex α ν)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖))
    {m n : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (hmn : Tendsto (fun j ↦ (m j : ℝ) / n j) atTop (𝓝 r)) (t : ℝ) :
    Tendsto (fun j ↦ ‖charFun μ (|a (m j)| / |a (n j)| * t / a (m j))‖ ^ m j) atTop
      (𝓝 ‖charFun ν (r ^ α⁻¹ * t)‖) := by
  have ha := tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν.not_isDegenerate h
  have hψ : ‖charFun ν t‖ ≠ 0 :=
    norm_ne_zero_iff.2 (hν.isStableLaw.isInfinitelyDivisible.charFun_ne_zero t)
  rw [hν.norm_charFun_rpow_mul hr.le]
  refine (((h t).comp hn).rpow hmn (Or.inl hψ)).congr' ?_
  filter_upwards [(ha.comp hm).eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with j hmj hj
  have harg : ‖charFun μ (|a (m j)| / |a (n j)| * t / a (m j))‖ = ‖charFun μ (t / a (n j))‖ := by
    rw [← Measure.norm_charFun_abs, ← Measure.norm_charFun_abs _ (t / a (n j))]
    congr 2
    simp only [Function.comp_apply] at hmj
    simp only [abs_div, abs_mul, abs_abs]
    field_simp
  simp only [Function.comp_apply]
  rw [harg, ← Real.rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ (by positivity),
    Real.rpow_natCast]

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `μ` is a probability law and
`ν` is stable with index `α`, then `|a (m j)| / |a (n j)| → r ^ (1 / α)` for all sequences with
`n j → ∞` and `m j / n j → r > 0`. -/
private theorem tendsto_abs_div_abs_of_pos [IsProbabilityMeasure μ]
    (hν : IsStableLawWithIndex α ν)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖))
    {m n : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (hn : Tendsto n atTop atTop)
    (hmn : Tendsto (fun j ↦ (m j : ℝ) / n j) atTop (𝓝 r)) :
    Tendsto (fun j ↦ |a (m j)| / |a (n j)|) atTop (𝓝 (r ^ α⁻¹)) := by
  have := hν.isProbabilityMeasure
  have hm : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_iff.1 ((tendsto_natCast_atTop_iff.2 hn).num hr hmn)
  -- The laws `ρ n` of the symmetrized sums divided by `a n` converge weakly.
  let ρ (n : ℕ) : ProbabilityMeasure ℝ := (((iidSumLaw μ n).prod (iidSumLaw μ n)).map
    fun p ↦ (a n)⁻¹ • (p.1 - p.2)).toProbabilityMeasure
  let ρ₀ : ProbabilityMeasure ℝ := ((ν.prod ν).map fun p ↦ p.1 - p.2).toProbabilityMeasure
  have hρ (n : ℕ) (t : ℝ) :
      charFun (ρ n : Measure ℝ) t = ((‖charFun μ (t / a n)‖ ^ n : ℝ) : ℂ) ^ 2 := by
    rw [Measure.coe_toProbabilityMeasure, Measure.charFun_map_smul_sub_prod_iidSumLaw, smul_eq_mul,
      inv_mul_eq_div]
  have hρ₀ (t : ℝ) : charFun (ρ₀ : Measure ℝ) t = (‖charFun ν t‖ : ℂ) ^ 2 :=
    ν.charFun_map_sub_prod_self t
  have hlim : Tendsto ρ atTop (𝓝 ρ₀) :=
    ((tendstoInDistribution_smul_sub_prod_iidSumLaw_iff (k := fun n ↦ n)
      (r := fun n ↦ (a n)⁻¹)).2 (by simpa only [smul_eq_mul, inv_mul_eq_div] using h)).tendsto
  have hnd : ¬ IsDegenerate (ρ₀ : Measure ℝ) := fun hd ↦ hν.not_isDegenerate <|
    isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦ by
      have := hd.norm_charFun_eq_one t
      rwa [hρ₀, norm_pow, norm_real, norm_norm,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
  have hr' : 0 < r ^ α⁻¹ := Real.rpow_pos_of_pos hr _
  -- The symmetrized sums of `m j` terms converge under both normalizations.
  have hscaled : Tendsto (fun j ↦ affineMap (ρ (m j)) (|a (m j)| / |a (n j)|) 0) atTop
      (𝓝 (affineMap ρ₀ (r ^ α⁻¹) 0)) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    simp only [charFun_affineMap, hρ, hρ₀, zero_mul, ofReal_zero, Complex.exp_zero, mul_one]
    exact ((continuous_ofReal.tendsto _).comp
      (tendsto_norm_charFun_rescaled_pow hν h hr hn hm hmn t)).pow 2
  obtain ⟨a₀, b₀, ha₀, hlim₀, -, heq⟩ := convergence_of_types (fun j ↦ by positivity)
    (hlim.comp hm) hscaled hnd ((isDegenerate_affineMap_iff _ hr'.ne' _).not.2 hnd)
  rwa [(eq_and_eq_of_affineMap_eq hnd hr'.le ha₀.le heq).1]

/-- If `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, where `ν` is stable with index
`α`, then `x ↦ |a ⌈x⌉₊|` is regularly varying with index `1 / α`. -/
theorem isRegularlyVarying_abs_of_tendsto_norm_charFun_pow (hν : IsStableLawWithIndex α ν)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖)) :
    IsRegularlyVarying α⁻¹ (fun x ↦ |a ⌈x⌉₊|) := by
  have := hν.isProbabilityMeasure
  have : IsProbabilityMeasure μ := μ.norm_charFun_zero_eq_one_iff.1 <|
    tendsto_pow_atTop_nhds_one_iff.1 <| by
      simpa [ν.norm_charFun_zero_eq_one_iff.2 inferInstance] using h 0
  exact isRegularlyVarying_natCeil_of_tendsto_div
    ((tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν.not_isDegenerate h).eventually_gt_atTop 0)
    fun x hx _ _ hn hmn ↦ tendsto_abs_div_abs_of_pos hν h hx hn hmn

end Modulus

/-! ### The norming and centering constants of an independent sequence -/

section Sequence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}

/-- **Norming constants tend to infinity.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables, with
`a n > 0` for large `n`, converge in distribution to a law that is not a point mass, then
`a n → ∞`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norming_atTop (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto a atTop atTop :=
  (tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)).congr'
      (ha.mono fun _ ↦ abs_of_pos)

/-- If `Y` is not almost surely constant and `(Y - d n) / a n → 0` in distribution, then
`1 / a n → 0`. -/
private theorem tendsto_inv_of_tendstoInDistribution_sub_div {Y : Ω → ℝ} {d : ℕ → ℝ}
    (hY0 : ¬ IsDegenerate (P.map Y))
    (h : TendstoInDistribution (fun n ω ↦ (Y ω - d n) / a n) atTop (fun _ ↦ (0 : ℝ)) (fun _ ↦ P)
      P) : Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ n in atTop, ε ≤ |(a n)⁻¹| := by
    simpa only [Metric.tendsto_nhds, not_forall, not_eventually, not_lt, dist_zero_right,
      Real.norm_eq_abs, exists_prop] using hcon
  obtain ⟨v, hv⟩ := (eventually_norm_charFun_lt_one hY0).exists
  -- Along a subsequence `v a n` converges, and there `‖φ v‖` is the modulus at `v a n` of the
  -- characteristic function of `(Y - d n) / a n`, which converges to `1`.
  obtain ⟨k, hk, hkε⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨u, -, m, hm, hu⟩ := tendsto_subseq_of_bounded (x := fun j ↦ v * a (k j))
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := |v| * ε⁻¹)) fun j ↦ by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul]
      gcongr
      simpa [abs_inv] using inv_anti₀ hε (hkε j)
  have hlim := (tendsto_charFun_apply_of_tendsto
    (h.tendsto.comp (hk.comp hm).tendsto_atTop) hu).norm
  refine hv.ne (tendsto_nhds_unique (tendsto_const_nhds.congr fun j ↦ ?_)
    (hlim.trans_eq (by simp)))
  have ha0 : a (k (m j)) ≠ 0 := by
    simpa using abs_pos.1 (hε.trans_le (hkε (m j)))
  have hY : AEMeasurable Y P :=
    (((h.forall_aemeasurable (k (m j))).mul_const (a (k (m j)))).add_const (d (k (m j)))).congr
      (.of_forall fun ω ↦ by simp [ha0])
  have hmap : P.map (fun ω ↦ (Y ω - d (k (m j))) / a (k (m j))) =
      (P.map Y).map fun x ↦ (x - d (k (m j))) / a (k (m j)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY, Function.comp_def]
  simp [hmap, Measure.norm_charFun_map_sub_div, ha0]

/-- **The centering constants are `o(n a n)`, for summands that are not constant.** If the
normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random
variables converge in distribution, and the law of `X 0` is not a point mass, then
`b n / (n a n) → 0`. The limit can be a point mass, and the signs of the `a n` play no role. This
can fail for constant summands: for `X i = 1`, `a n = 1` and `b n = n` the limit is the point mass
at `0`, and `b n / (n a n) = 1` for `n ≥ 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming_of_map
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : ¬ IsDegenerate (P.map (X 0)))
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0) := by
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1 hconv
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hmap (n : ℕ) : P.map (fun ω ↦ (X 0 ω - b n / n) / a n) =
      (P.map (X 0)).map fun x ↦ (x - b n / n) / a n := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, Function.comp_def]
  -- Both the rows and `X 0 / a n` tend to `0`, and they differ by the constant `b n / (n a n)`.
  have h1 : TendstoInDistribution (fun n ω ↦ (X 0 ω - b n / n) / a n) atTop (fun _ ↦ (0 : ℝ))
      (fun _ ↦ P) P := by
    refine (tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop)
      aemeasurable_const).2 fun t ↦ ?_
    simpa [hmap, charFun_dirac] using hrows.tendsto_charFun_pow_of_iid tendsto_id
      (j := fun _ ↦ 1) (c := 0) (by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) t
  have hinv := tendsto_inv_of_tendstoInDistribution_sub_div hX0 h1
  have h2 : TendstoInDistribution (fun n ω ↦ (X 0 ω - 0) / a n) atTop (fun _ ↦ (0 : ℝ))
      (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) aemeasurable_const
      (.of_forall fun ω ↦ by simpa [div_eq_mul_inv] using hinv.const_mul (X 0 ω))
  obtain ⟨d, hd, hd'⟩ := h1.exists_tendsto_sub_div_and_map_eq h2
  have hd0 : d = 0 := by simpa [Measure.map_const, dirac_eq_dirac_iff] using hd'.symm
  simpa [div_div, hd0] using hd

/-- **The centering constants are `o(n a n)`.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables converge
in distribution to a law that is not a point mass, then `b n / (n a n) → 0`. The signs of the `a n`
play no role. This can fail when the limit is a point mass: for `X i = 1`, `a n = 1` and
`b n = n` the limit is the point mass at `0`, and `b n / (n a n) = 1` for `n ≥ 1`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0) :=
  hindep.tendsto_centering_div_natCast_mul_norming_of_map hident
    (not_isDegenerate_of_tendsto_norm_charFun_pow hν
      (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)) hconv

/-- **Norming constants are regularly varying**, whatever their sign. If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables converge
in distribution to a stable law with index `α`, then `x ↦ |a ⌈x⌉₊|` is regularly varying with index
`1 / α`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isRegularlyVarying_abs_norming (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    IsRegularlyVarying α⁻¹ (fun x ↦ |a ⌈x⌉₊|) :=
  isRegularlyVarying_abs_of_tendsto_norm_charFun_pow hν
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)

/-- **Positive norming constants are regularly varying.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables, with
`a n > 0` for large `n`, converge in distribution to a stable law with index `α`, then
`x ↦ a ⌈x⌉₊` is regularly varying with index `1 / α`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isRegularlyVarying_norming (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    IsRegularlyVarying α⁻¹ (fun x ↦ a ⌈x⌉₊) :=
  (hindep.isRegularlyVarying_abs_norming hident hν hconv).congr
    ((tendsto_nat_ceil_atTop.eventually ha).mono fun _ ↦ abs_of_pos)

/-- **Ratios of norming constants.** If the normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of
independent identically distributed random variables, with `a n > 0` for large `n`, converge in
distribution to a stable law with index `α`, then `a (m i) / a (n i) → r ^ (1 / α)` whenever
`n i → ∞` and `m i / n i → r`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norming_div (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    {ι : Type*} {l : Filter ι} {m n : ι → ℕ} {r : ℝ}
    (hn : Tendsto n l atTop) (hmn : Tendsto (fun i ↦ (m i : ℝ) / n i) l (𝓝 r)) :
    Tendsto (fun i ↦ a (m i) / a (n i)) l (𝓝 (r ^ α⁻¹)) :=
  (hindep.isRegularlyVarying_norming hident ha hν hconv).tendsto_div_of_natCeil
    (Or.inr (inv_pos.2 hν.index_pos)) hn hmn

/-- **Potter's bounds for norming constants.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables converge
in distribution to a stable law with index `α`, then for every `ε > 0` some constant `C > 0`
satisfies `|a m / a n| ≤ C max ((m / n) ^ (1 / α + ε)) ((m / n) ^ (1 / α - ε))` for all `m, n ≥ 1`.
No sign is assumed for the constants, and finitely many of them may vanish; the ratio is `0` when
`a n = 0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_forall_abs_norming_div_le
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
      |a m / a n| ≤ C * max (((m : ℝ) / n) ^ (α⁻¹ + ε)) (((m : ℝ) / n) ^ (α⁻¹ - ε)) := by
  simpa only [abs_div, abs_abs] using (hindep.isRegularlyVarying_abs_norming hident hν hconv)
    |>.exists_forall_abs_div_le_of_natCeil (a := fun n ↦ |a n|) hε

/-- **Polynomial growth of norming constants.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables converge
in distribution to a stable law with index `α`, then for every `ε > 0`, eventually
`n ^ (1 / α - ε) ≤ |a n| ≤ n ^ (1 / α + ε)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.eventually_rpow_le_and_le_rpow_abs_norming
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (α⁻¹ - ε) ≤ |a n| ∧ |a n| ≤ (n : ℝ) ^ (α⁻¹ + ε) :=
  (hindep.isRegularlyVarying_abs_norming hident hν hconv)
    |>.eventually_rpow_le_and_le_rpow_of_natCeil (a := fun n ↦ |a n|) hε

/-- **The form of the norming constants.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables, with
`a n > 0` for large `n`, converge in distribution to a stable law with index `α`, then
`a n = n ^ (1 / α) L(n)` for every `n ≥ 1`, where `L` is measurable and slowly varying, that is,
regularly varying with index `0`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_isRegularlyVarying_zero_norming
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ L : ℝ → ℝ, Measurable L ∧ IsRegularlyVarying 0 L ∧
      ∀ n : ℕ, 1 ≤ n → a n = (n : ℝ) ^ α⁻¹ * L n := by
  refine ⟨fun x ↦ x ^ (-α⁻¹) * a ⌈x⌉₊, (measurable_id.pow_const _).mul
    (measurable_from_nat.comp Nat.measurable_ceil), ?_, fun n hn ↦ ?_⟩
  · simpa using (isRegularlyVarying_rpow (-α⁻¹)).mul
      (hindep.isRegularlyVarying_norming hident ha hν hconv)
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    beta_reduce
    rw [Nat.ceil_natCast, ← mul_assoc, ← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero, one_mul]

end Sequence

end TauCeti
