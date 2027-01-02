/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.Sum
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Distributions.Stable.LevyMeasure.SpectrallyPositiveStableTriplet
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.ScaledRoot
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails

/-!
# Normalized sums without centering

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
suppose that `S n / a n`, without centering, converges in distribution to a law `ν` that is not a
point mass, where `a n > 0` for large `n`. Then `ν` is strictly stable: if `α` is its index, the sum
of `k` independent draws from `ν` has the law of `k ^ (1 / α) Z`, where `Z` has law `ν`. For
`α = 1` this forces `ν` to be a Cauchy law.

If the `X i` are integrable and their left tail is negligible, for instance if they are bounded
below, then `α` is neither less than `1`, by the law of large numbers, nor equal to `1`, as a Cauchy
law is not spectrally positive. So `1 < α ≤ 2`, and there is `t > 0` such that
`E e^{-l Z} = e^{t l ^ α}` for `l ≥ 0`. The density `g` of `ν` is
`TauCeti.Probability.stableDensity α t`, and `g(0) = t ^ (-1/α) / (α Γ(1 - 1/α))`. If the `X i + 1`
are the offspring numbers of a branching process whose offspring law has span `d`, then the total
number of vertices `|T|` of its tree satisfies `n · a n · P(|T| = n) → d g(0)` as `n → ∞` along
`n ≡ 1 (mod d)`: see
`ProbabilityTheory.iIndepFun.exists_isEquivalent_bgwLaw_vertexCount_of_offspringMean_lt_top`.

Conversely, if `μ` lies in the domain of attraction of a stable law of index `α > 1`, and has a
negligible left tail or `α = 2`, the norming constants can be chosen so that the sums centered at
their means converge to the law with `t = 1`.

## Main results

* `ProbabilityTheory.iIndepFun.iidSumLaw_eq_map_of_tendstoInDistribution`: the limit of `S n / a n`
  is strictly stable.
* `ProbabilityTheory.iIndepFun.exists_eq_cauchyMeasure_of_tendstoInDistribution`: if its index is
  `1`, it is a Cauchy law.
* `ProbabilityTheory.iIndepFun.exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_integrable`: the
  index, the Laplace exponent and the density of the limit of `S n / a n`, for integrable summands
  with a negligible left tail.
* `TauCeti.IsInDomainOfAttraction.exists_tendstoInDistribution_stableScale`: for a law in the domain
  of attraction of a stable law of index `α > 1`, with a negligible left tail if `α ≠ 2`, there are
  norming constants for which the sums centered at their means have a limit with Laplace exponent
  `l ^ α`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1987, the remark on the centering after
  Theorem 8.3.1, p. 347, and §8.9.3, p. 383, for summands bounded below with mean `0`.
* I. Kortchemski, A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees, in *Séminaire de Probabilités XLV*, Lecture Notes in Math. 2078,
  Springer, 2013, pp. 537–558, (6)–(7), p. 546, for the laws with Laplace exponent `l ^ α`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun
private noncomputable def normingTestFunction (r : ℝ) : ℝ := min (1 : ℝ) (max 0 (r - 1))

private theorem normingTestFunction_continuous : Continuous normingTestFunction := by
  unfold normingTestFunction; fun_prop

private theorem normingTestFunction_nonneg (r : ℝ) : 0 ≤ normingTestFunction r :=
  le_min zero_le_one (le_max_left 0 (r - 1))

private theorem normingTestFunction_abs_le_one (r : ℝ) : |normingTestFunction r| ≤ 1 := by
  rw [abs_of_nonneg (normingTestFunction_nonneg r)]; exact min_le_left _ _

private theorem normingTestFunction_eq_zero_of_le_one {r : ℝ} (hr : r ≤ 1) :
    normingTestFunction r = 0 := by
  dsimp only [normingTestFunction]
  rw [max_eq_left (by linarith), min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

private theorem normingTestFunction_eq_zero_of_abs_lt_one (r : ℝ) (hr : |r| < 1) :
  normingTestFunction r = 0 := normingTestFunction_eq_zero_of_le_one (le_of_lt (abs_lt.mp hr).2)

private theorem normingTestFunction_pos_of_one_lt {r : ℝ} (hr : 1 < r) :
    0 < normingTestFunction r := by
  dsimp only [normingTestFunction]
  rw [max_eq_right (by linarith)]
  exact lt_min zero_lt_one (by linarith)

private theorem one_lt_of_normingTestFunction_ne_zero {r : ℝ}
    (hr : normingTestFunction r ≠ 0) : 1 < r := by
  by_contra hle
  exact hr (normingTestFunction_eq_zero_of_le_one (le_of_not_gt hle))

private theorem integral_normingTestFunction_levyMeasure_pos {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < ∫ r, normingTestFunction r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure := by
  let T := spectrallyPositiveStableTriplet α hα
  have hT : HasLevyTriplet (stableMeasure α 1 (stableScale α) (stableLocation α)) T :=
    hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have hmeas_fin : T.levyMeasure (Set.Ioi (1 : ℝ)) < ∞ := T.measure_Ioi_lt_top one_pos
  have hmeas_pos_real : 0 < T.levyMeasure.real (Set.Ioi (1 : ℝ)) := by
    have htail := hT.measureReal_levyMeasure_Ioi_of_stableMeasure (x := (1 : ℝ)) one_pos
    rw [htail]
    have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
    have hC : 0 < stableTailConstant α := stableTailConstant_pos hα0
    have hscale : 0 < (stableScale α : ℝ) := coe_stableScale_pos ⟨hα.1, hα.2.le⟩
    have hpow : 0 < ((stableScale α : ℝ) / 1) ^ α := by
      rw [div_one]; exact Real.rpow_pos_of_pos hscale α
    exact mul_pos (mul_pos hC (by norm_num)) hpow
  have hmeas_pos : 0 < T.levyMeasure (Set.Ioi (1 : ℝ)) :=
    pos_iff_ne_zero.2 ((measureReal_ne_zero_iff hmeas_fin.ne).1 hmeas_pos_real.ne')
  have hf_int : Integrable normingTestFunction T.levyMeasure :=
    T.integrable_of_norm_le normingTestFunction_continuous.aestronglyMeasurable (C := 1)
      (Eventually.of_forall fun r => by
        simpa only [Real.norm_eq_abs] using normingTestFunction_abs_le_one r)
      (by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
        exact normingTestFunction_eq_zero_of_abs_lt_one r (by simpa [Real.dist_eq] using hr))
  have hf_supp : Function.support normingTestFunction = Set.Ioi (1 : ℝ) := by
    ext r; simp only [Function.mem_support, Set.mem_Ioi]; constructor
    · intro hne; exact one_lt_of_normingTestFunction_ne_zero hne
    · intro hr
      exact (normingTestFunction_pos_of_one_lt hr).ne'
  exact (integral_pos_iff_support_of_nonneg normingTestFunction_nonneg hf_int).2
    (by rw [hf_supp]; exact hmeas_pos)

private theorem pos_norming_of_lower_bound_and_integral_pos {Ω : Type*} [MeasurableSpace Ω] {P :
  Measure Ω} {X : ℕ → Ω → ℝ} {m B : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) (hBabs : |m| < |B|)
    (hint : 0 < ∫ ω, normingTestFunction (X 0 ω / B) ∂P) : 0 < B := by
  by_contra hnot
  have hBle : B ≤ 0 := le_of_not_gt hnot
  have hBne : B ≠ 0 := by
    intro hzero
    apply (ne_of_gt hint)
    have hzero_fun : (fun ω : Ω => normingTestFunction (X 0 ω / B)) = fun _ => 0 := by
      funext ω; rw [hzero, div_zero]
      exact normingTestFunction_eq_zero_of_le_one (by norm_num)
    rw [hzero_fun, integral_zero]
  have hBneg : B < 0 := lt_of_le_of_ne hBle hBne
  have hex : ∃ ω, m ≤ X 0 ω ∧ normingTestFunction (X 0 ω / B) ≠ 0 := by
    by_contra hnone
    have hzero_ae : ∀ᵐ ω ∂P, normingTestFunction (X 0 ω / B) = 0 := by
      filter_upwards [hlower] with ω hω
      by_contra hne
      exact hnone ⟨ω, hω, hne⟩
    exact (ne_of_gt hint) (integral_eq_zero_of_ae hzero_ae)
  obtain ⟨ω, hmω, hfne⟩ := hex
  have hratio_gt : 1 < X 0 ω / B := one_lt_of_normingTestFunction_ne_zero hfne
  have hXlt : X 0 ω < B := (one_lt_div_of_neg hBneg).1 hratio_gt
  have hm_lt_B : m < B := lt_of_le_of_lt hmω hXlt; have hmneg : m < 0 := lt_of_lt_of_le hm_lt_B hBle
  have hcontr : |B| < |m| := by
    rw [abs_of_neg hBneg, abs_of_neg hmneg]; linarith
  linarith

/-- For i.i.d. summands bounded below, convergence of uncentered sums divided by `B n` to
`S₀(α, 1, s_α, m_α)` (`1 < α < 2`) forces `B n > 0` eventually. -/
theorem eventually_norming_pos_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure
  Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib
  (X i) (X 0) P P) {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω) {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
  (hconv : (letI : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
        (isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩).isProbabilityMeasure;
      TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
        (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)))) :
    ∀ᶠ n : ℕ in atTop, 0 < B n := by
  -- Stage 1: pass to `TendstoInDistribution`.
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQindex : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQindex.isProbabilityMeasure
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) Q := by simpa only [Q] using hconv
  have hconv0 : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n) atTop id
      (fun _ : ℕ => P) Q := by simpa only [sub_zero] using hconvQ
  let T := spectrallyPositiveStableTriplet α hα
  have hT : HasLevyTriplet Q T := by
    simpa only [Q] using hasLevyTriplet_spectrallyPositiveStableTriplet hα
  -- Stage 2: the test function has positive integral against the Lévy measure.
  have hint_pos : 0 < ∫ r, normingTestFunction r ∂T.levyMeasure := by
    simpa only [T] using integral_normingTestFunction_levyMeasure_pos hα
  -- Stage 3: the scaled-root limit makes the sample integral positive in the limit.
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, normingTestFunction (X 0 ω / B n) ∂P) atTop (𝓝 (∫
    r, normingTestFunction r ∂T.levyMeasure)) := hindep.tendsto_natCast_mul_integral_comp_div hident
    hT hconvQ normingTestFunction_continuous normingTestFunction_abs_le_one one_pos
    normingTestFunction_eq_zero_of_abs_lt_one
  have hposlim : ∀ᶠ n : ℕ in atTop, 0 < ∫ ω, normingTestFunction (X 0 ω / B n) ∂P := by
    filter_upwards [hlim.eventually (Ioi_mem_nhds hint_pos)] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  have habs : Tendsto (fun n : ℕ => |B n|) atTop atTop :=
    TauCeti.tendsto_abs_atTop_of_tendsto_norm_charFun_pow hQindex.not_isDegenerate
      (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv0)
  -- Stage 4: once `|B n| > |m|` and the sample integral is positive, `B n > 0`.
  filter_upwards [habs.eventually_gt_atTop |m|, hposlim] with n hBabs hintpos
  exact pos_norming_of_lower_bound_and_integral_pos hlower hBabs hintpos


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {α : ℝ}

/-- **Limits without centering are strictly stable.** Let `X 0, X 1, …` be independent identically
distributed real random variables, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1)) / a n` converges in distribution to a stable law `ν` with index `α`, then for
every `k` the sum of `k` independent draws from `ν` has the law of `k ^ (1 / α) Z`, where `Z` has
law `ν`. -/
theorem iidSumLaw_eq_map_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id
      (fun _ ↦ P) ν) (k : ℕ) :
    iidSumLaw ν k = ν.map fun x ↦ (k : ℝ) ^ α⁻¹ * x := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [hν.index_pos.ne', Measure.map_const]
  have hconv' : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / a n) atTop id
      (fun _ ↦ P) ν := by simpa only [sub_zero] using hconv
  have hkn : Tendsto (fun n : ℕ ↦ k * n) atTop atTop := tendsto_id.const_mul_atTop' hk
  have hratio : Tendsto (fun n ↦ a (k * n) / a n) atTop (𝓝 ((k : ℝ) ^ α⁻¹)) :=
    hindep.tendsto_norming_div hident ha hν hconv' tendsto_id <| tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [hn]
  suffices h : ∀ t : ℝ, charFun ν t ^ k = charFun ν ((k : ℝ) ^ α⁻¹ * t) by
    simpa using (iidSumLaw_eq_map_mul_add_iff_charFun ν k _ 0).2 (by simpa using h)
  intro t
  -- The characteristic function of `S (k n) / a n` at `t` is computed in two ways.
  have h1 := (hconv'.tendsto_charFun t).pow k
  have h2 := tendsto_charFun_apply_of_tendsto (hconv'.tendsto.comp hkn) (hratio.mul_const t)
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure, Measure.map_id] at h1 h2
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [ha, hkn.eventually ha] with n hn hkn'
  have harg : a (k * n) / a n * t / a (k * n) = t / a n := by field_simp
  rw [hindep.charFun_map_sum_range_sub_div hident, hindep.charFun_map_sum_range_sub_div hident,
    harg, pow_mul']
  simp

/-- **Limits without centering of index one are Cauchy laws.** Let `X 0, X 1, …` be independent
identically distributed real random variables, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1)) / a n` converges in distribution to a stable law `ν` with index `1`, then `ν`
is a Cauchy law. With a centering, the limit can be any stable law of index `1`. -/
theorem exists_eq_cauchyMeasure_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex 1 ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ (m : ℝ) (s : ℝ≥0), 0 < s ∧ ν = cauchyMeasure m s := by
  have hstrict := hindep.iidSumLaw_eq_map_of_tendstoInDistribution hident ha hν hconv 2
  obtain ⟨-, β, hβ, s, hs, m, rfl⟩ := isStableLawWithIndex_iff_exists_eq_stableMeasure.1 hν
  -- The centering constant of the sum of two draws from `ν` is `(4 / π) β s log 2`.
  have hc := (iidSumLaw_stableMeasure_eq_map_mul_iff (by simp) hβ s m 2).1 hstrict
  have hβ0 : β = 0 := (stableCentering_one_eq_zero_iff hs.ne' m one_lt_two).1 hc
  exact ⟨m, s, hs, by rw [hβ0, stableMeasure_one_zero]⟩

/-- **The limit of the sums of integrable summands with a negligible left tail, without centering.**
Let `X 0, X 1, …` be independent identically distributed integrable random variables whose left tail
is negligible, `P(X 0 < -x) = o(P(X 0 > x))` as `x → ∞`, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1)) / a n` converges in distribution to a law `ν` that is not a point mass, then
`ν` is stable with an index `1 < α ≤ 2`, and there is `t > 0` with `log ∫ e^{-l x} dν(x) = t l ^ α`
for `l ≥ 0`, and the continuous density `ν.charFunDensity` of `ν` is `stableDensity α t`. The
constant `t` depends on the norming `a`. The hypotheses imply that the `X i` have mean `0`, by
`Pairwise.tendsto_centering_div_natCast_of_integrable`. -/
theorem exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_integrable (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id
      (fun _ ↦ P) ν)
    (htail : (fun x ↦ P.real {ω | X 0 ω < -x}) =o[atTop] fun x ↦ P.real {ω | x < X 0 ω}) :
    ∃ α ∈ Ioc (1 : ℝ) 2, IsStableLawWithIndex α ν ∧ ∃ t : ℝ, 0 < t ∧
      (∀ l, 0 ≤ l → cgf id ν (-l) = t * l ^ α) ∧ ν.charFunDensity = stableDensity α t := by
  have hconv' : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / a n) atTop id
      (fun _ ↦ P) ν := by simpa only [sub_zero] using hconv
  obtain ⟨α, hα, s, hs, m, hνs⟩ :=
    hindep.exists_eq_stableMeasure_one_skew_of_isLittleO hident ha hν hconv' htail
  have hindex : IsStableLawWithIndex α ν :=
    hνs ▸ isStableLawWithIndex_stableMeasure hα (by simp) hs m
  have hα1 : 1 < α := by
    refine (hindep.one_le_index_of_integrable hident hint hindex hconv').lt_of_ne' ?_
    rintro rfl
    -- A strictly stable law of index `1` has skewness `0`, and not `1`.
    have hc := hindep.iidSumLaw_eq_map_of_tendstoInDistribution hident ha hindex hconv 2
    rw [hνs, iidSumLaw_stableMeasure_eq_map_mul_iff hα (by simp),
      stableCentering_one_eq_zero_iff hs.ne' m one_lt_two] at hc
    exact one_ne_zero hc
  have hX0 : P[X 0] = 0 := Pairwise.integral_eq_zero_of_tendstoInDistribution (fun _ _ hij =>
    hindep.indepFun hij) hident hint hν hconv
  have hmean : ∫ x, x ∂ν = 0 := tendsto_nhds_unique
    (hindep.tendsto_mul_integral_sub_div_of_tendstoInDistribution hident hindex hconv' hα1)
    (by simp [hX0])
  simpa [hmean] using hindep.exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_isLittleO hident
    ha hν hconv' htail (hindex.integrable_id_iff.2 hα1)

end ProbabilityTheory.iIndepFun

namespace TauCeti

/-- **Normalization of the Laplace exponent.** Let `μ` be a law in the domain of attraction of a
stable law with index `α > 1`. For `α ≠ 2`, suppose that its left tail is negligible,
`μ (-∞, -x) = o(μ (x, ∞))` as `x → ∞`. Then there are norming constants `a n > 0` such that
`(S n - n m) / a n` converges in distribution to the law
`stableMeasure α 1 (stableScale α) (stableLocation α)`, which is stable with index `α` and has
Laplace exponent `l ^ α`. Here `S n` is the sum of `n` independent draws from `μ`, and `m` is the
mean of `μ`. For `α = 2` the limit is the normal law with mean `0` and variance `2`. -/
theorem IsInDomainOfAttraction.exists_tendstoInDistribution_stableScale {μ ρ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {α : ℝ} (h : IsInDomainOfAttraction μ ρ)
    (hρ : IsStableLawWithIndex α ρ) (hα : 1 < α)
    (htail : α ≠ 2 → (fun x ↦ μ.real (Iio (-x))) =o[atTop] fun x ↦ μ.real (Ioi x)) :
    ∃ _ : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)),
      IsStableLawWithIndex α (stableMeasure α 1 (stableScale α) (stableLocation α)) ∧
      ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
        TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - n * ∫ y, y ∂μ) / a n) atTop id
          (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
          (stableMeasure α 1 (stableScale α) (stableLocation α)) := by
  have hα' : α ∈ Ioc 1 2 := ⟨hα, hρ.index_le_two⟩
  obtain ⟨s, hs, m, rfl⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ, ρ = stableMeasure α 1 s m := by
    rcases eq_or_ne α 2 with rfl | hα2
    · -- For `α = 2` the skewness plays no role.
      obtain ⟨-, β, hβ, s, hs, m, rfl⟩ := isStableLawWithIndex_iff_exists_eq_stableMeasure.1 hρ
      exact ⟨s, hs, m, by rw [stableMeasure_two hβ, stableMeasure_two (by simp)]⟩
    obtain ⟨a, b, ha, hconv⟩ := isInDomainOfAttraction_iff.1 h
    have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
    have hlaw {A : Set ℝ} (hA : MeasurableSet A) :
        μ.real A = (Measure.infinitePi fun _ : ℕ ↦ μ).real ((fun x ↦ x 0) ⁻¹' A) :=
      ((measurePreserving_eval_infinitePi (fun _ ↦ μ) 0).measureReal_preimage
        hA.nullMeasurableSet).symm
    obtain ⟨α', hα'', s, hs, m, rfl⟩ :=
      hiid.iIndepFun.exists_eq_stableMeasure_one_skew_of_isLittleO
        (fun i ↦ hiid.identDistrib i 0) (.of_forall ha) hρ.not_isDegenerate
        ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv)
        ((htail hα2).congr (fun _ ↦ hlaw measurableSet_Iio) fun _ ↦ hlaw measurableSet_Ioi)
    obtain rfl := hρ.index_unique (isStableLawWithIndex_stableMeasure hα'' (by simp) hs m)
    exact ⟨s, hs, m, rfl⟩
  have hstable := isStableLawWithIndex_stableMeasure ⟨zero_lt_one.trans hα, hα'.2⟩
    (by simp : |(1 : ℝ)| ≤ 1) (stableScale_pos hα') (stableLocation α)
  have hr : (0 : ℝ) < stableScale α / s :=
    div_pos (coe_stableScale_pos hα') (NNReal.coe_pos.2 hs)
  have := hstable.isProbabilityMeasure
  -- Center at the mean, and dilate.
  obtain ⟨a, ha, hconv⟩ := h.exists_tendstoInDistribution_sub_mul_integral hρ hα
  refine ⟨this, hstable, fun n ↦ a n / (stableScale α / s), fun n ↦ div_pos (ha n) hr,
    (hconv.continuous_comp (continuous_const_mul (stableScale α / s : ℝ))).congr_map
      (fun n ↦ by fun_prop) aemeasurable_id (.of_forall fun n ↦ ?_) ?_⟩
  · congr 1 with x
    simp only [Function.comp_apply]
    field_simp
  · rw [Function.comp_id, Measure.map_id, Measure.map_map (by fun_prop) (by fun_prop),
      integral_id_stableMeasure hα' (by simp)]
    exact stableMeasure_one_skew_map_stableScale_div_mul_sub α hs.ne' m

end TauCeti
