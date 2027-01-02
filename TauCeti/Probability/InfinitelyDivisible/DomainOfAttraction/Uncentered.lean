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
import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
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

For i.i.d. summands bounded below whose uncentered sums divided by `B n` converge in distribution
to `S₀(α, 1, s_α, m_α)` with `1 < α < 2`, eventual positivity and divergence of the norming,
integrability of the summands and mean zero are consequences of convergence.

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
* `ProbabilityTheory.iIndepFun.eventually_norming_pos_of_tendstoInDistribution`: for i.i.d.
  summands bounded below with limit `S₀(α, 1, s_α, m_α)`, `B n > 0` eventually.
* `ProbabilityTheory.iIndepFun.eventually_pos_and_tendsto_atTop_and_integrable_and_mean_zero_of_tendstoInDistribution`:
  for the same limit, the norming is eventually positive and tends to infinity, and the summands
  are integrable with mean zero.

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
private theorem map_div_Ioi_eq_zero_of_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {m b : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ Y ω) (hb : b ≤ 0)
    (hmb : |m| < |b|) : P.map (fun ω => Y ω / b) (Set.Ioi (1 : ℝ)) = 0 := by
  have hbne : b ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hmb; exact not_lt_of_ge (abs_nonneg m) hmb
  have hbneg : b < 0 := lt_of_le_of_ne hb hbne
  have hbm : b < m := by
    rw [show b = -|b| by rw [abs_of_neg hbneg]; ring]
    linarith [neg_abs_le m, neg_lt_neg hmb]
  have hmdiv : m / b ≤ 1 := (div_le_one_of_neg hbneg).2 hbm.le
  rw [Measure.map_apply_of_aemeasurable (hY.div_const b) measurableSet_Ioi]
  have hsub : (fun ω : Ω => Y ω / b) ⁻¹' Set.Ioi (1 : ℝ) ⊆ {ω | ¬ m ≤ Y ω} := by
    intro ω hω hmem
    have hratio_le : Y ω / b ≤ m / b := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hmem (inv_nonpos.mpr hbneg.le)
    exact not_lt_of_ge (hratio_le.trans hmdiv) (mem_Ioi.mp hω)
  exact measure_mono_null hsub (ae_iff.1 hlower)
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
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hconvQ : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) Q := by simpa only [Q] using hconv
  have hconv0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) Q := by simpa only [sub_zero] using hconvQ
  let T := spectrallyPositiveStableTriplet α hα
  have hT : HasLevyTriplet Q T :=
    by simpa only [Q] using hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have htail_pos : 0 < T.levyMeasure (Set.Ioi (1 : ℝ)) := by
    simpa only [T] using measure_Ioi_one_pos_spectrallyPositiveStableTriplet hα
  let ρ : ℕ → Measure ℝ := fun n => (P.map (X 0)).map fun x => (x - (0 : ℝ) / n) / B n
  have hρ_eq (n : ℕ) : ρ n = P.map (fun ω : Ω => X 0 ω / B n) := by
    have hg : AEMeasurable (fun x : ℝ => (x - (0 : ℝ) / n) / B n) (P.map (X 0)) := by fun_prop
    simpa only [ρ, Function.comp_def, zero_div, sub_zero] using
      AEMeasurable.map_map_of_aemeasurable hg (hident 0).aemeasurable_fst
  have habs : Tendsto (fun n : ℕ => |B n|) atTop atTop :=
    TauCeti.tendsto_abs_atTop_of_tendsto_norm_charFun_pow hQstable.not_isDegenerate
      (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv0)
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := Q) (a := B)
    (b := fun _ : ℕ => (0 : ℝ))).1 hconv0
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  by_contra hnot
  rw [not_eventually] at hnot
  have hfreq_zero : ∃ᶠ n : ℕ in atTop, ((n : ℝ≥0∞) • ρ n) (Set.Ioi (1 : ℝ)) = 0 := by
    refine (hnot.and_eventually (habs.eventually_gt_atTop |m|)).mono ?_
    rintro n ⟨hBnle, hBabs⟩
    have hρzero := map_div_Ioi_eq_zero_of_lower_bound (hident 0).aemeasurable_fst hlower
      (le_of_not_gt hBnle) hBabs
    rw [hρ_eq n, smul_apply, hρzero, smul_zero]
  -- The Lévy measure charges `(1, ∞)`, but the rows vanish there frequently.
  have htail_zero : T.levyMeasure (Set.Ioi (1 : ℝ) \ {0}) = 0 :=
    hav.measure_sdiff_singleton_eq_zero_of_isOpen
      (fun r hr => (T.measure_abs_ge_lt_top hr).ne) isOpen_Ioi hfreq_zero
  rw [Set.sdiff_singleton_eq_self (by norm_num : (0 : ℝ) ∉ Set.Ioi (1 : ℝ))] at htail_zero
  exact htail_pos.ne' htail_zero
/-- **Norming and moment consequences of stable convergence of uncentered sums.** For i.i.d.
summands bounded below whose sums divided by `B n` converge in distribution to
`S₀(α, 1, s_α, m_α)` (`1 < α < 2`), the norming is eventually positive and tends to infinity, and
the summands are integrable with mean zero. -/
theorem eventually_pos_and_tendsto_atTop_and_integrable_and_mean_zero_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {m : ℝ} (hlower : ∀ᵐ ω ∂P, m ≤ X 0 ω)
    {α : ℝ} (hα : α ∈ Ioo 1 2) {B : ℕ → ℝ}
    (hconv : (letI : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
        (isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩).isProbabilityMeasure;
      TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
        (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)))) :
    (∀ᶠ n : ℕ in atTop, 0 < B n) ∧ Tendsto B atTop atTop ∧ Integrable (X 0) P ∧
      ∫ ω, X 0 ω ∂P = 0 := by
  have hQstable : IsStableLawWithIndex α (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    hQstable.isProbabilityMeasure
  have hB : ∀ᶠ n : ℕ in atTop, 0 < B n :=
    hindep.eventually_norming_pos_of_tendstoInDistribution hident hlower hα hconv
  have hconv0 : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - (0 : ℝ)) / B n)
      atTop id (fun _ : ℕ => P) (stableMeasure α 1 (stableScale α) (stableLocation α)) :=
    by simpa only [sub_zero] using hconv
  have hBtop : Tendsto B atTop atTop := hindep.tendsto_norming_atTop (b := fun _ : ℕ => (0 : ℝ))
    hident hB hQstable.not_isDegenerate hconv0
  have hX0int : Integrable (X 0) P := hindep.integrable_of_tendstoInDistribution (a := B) (b := fun
    _ : ℕ => (0 : ℝ)) hident hQstable hα.1 hconv0 0
  have hmean : ∫ ω, X 0 ω ∂P = 0 := Pairwise.integral_eq_zero_of_tendstoInDistribution (fun _ _ hij
    => hindep.indepFun hij) hident hQstable.not_isDegenerate hconv
  exact ⟨hB, hBtop, hX0int, hmean⟩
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
    hindep.indepFun hij) hident hν hconv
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
