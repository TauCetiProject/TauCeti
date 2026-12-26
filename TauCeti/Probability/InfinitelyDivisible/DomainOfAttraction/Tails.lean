/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
import TauCeti.Probability.Moments.Tail.Basic
import TauCeti.Topology.Order.Monotone.JointContinuity

/-!
# The tails of the summands and the skewness of the limit law

Let `X 0, X 1, …` be independent identically distributed real random variables with sums
`S n = X 0 + ⋯ + X (n - 1)`, and suppose that `(S n - b n) / a n` converges in distribution to the
stable law `S₀(α, β, s, m)`, with scale `s > 0` and with `a n > 0` for large `n`. The tails of the
summands at the scale of the norming are then given by `α`, `β` and `s`: for every `x > 0`,

  `n P(X 0 > x a n) → C (1 + β) (s / x) ^ α` and `n P(X 0 < -x a n) → C (1 - β) (s / x) ^ α`,

where `C = Γ(α) sin(π α / 2) / π` is `TauCeti.Probability.stableTailConstant α`. No tail hypothesis
is made, and the norming and centering are those of the given limit theorem. For `α < 2` the
constant `C` is positive, so the tails determine the skewness `β` and the scale `s` of the limit.
For `α = 2` it is `0`, so both limits are `0`.

The proof writes `(S n - b n) / a n`, for `n ≥ 1`, as the sum of `n` independent random variables
with the law of `(X 0 - b n / n) / a n`. These laws, multiplied by `n`, converge to the Lévy measure
of the limit away from the origin
(`MeasureTheory.TendstoInDistribution.tendstoAwayFromZero_of_iid`). The shift `b n / (n a n)` tends
to `0`, and since the tails are monotone in `x` and their limit is continuous in `x`, it does not
change the limit.

If the left tail of the summands is negligible with respect to the right tail, then `β = 1`. This
is the case for summands bounded below, for instance for the steps of a left-continuous random walk.
If the limit also has a mean, then `1 < α ≤ 2`, and the limit is described by one constant `t > 0`:
its Laplace exponent is `t l ^ α` up to a linear term, and its density is a translate of
`TauCeti.Probability.stableDensity α t`.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming`: `b n / (n a n) → 0` when
  the limit is not a point mass.
* `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_measureReal_mul_norming_lt`,
  `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_measureReal_lt_neg_mul_norming`: the right and
  the left tail of the summands at the scale of the norming.
* `ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_one_right_of_isLittleO`,
  `ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_one_right_of_ae_le`: the limit has skewness
  `1` when the left tail is negligible, in particular when the summands are bounded below.
* `ProbabilityTheory.iIndepFun.exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_isLittleO`:
  the Laplace exponent and the density of such a limit when it has a mean.

## References

* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §35.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7, p. 152.
* I. Kortchemski, A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees, in *Séminaire de Probabilités XLV*, Lecture Notes in Math. 2078,
  Springer, 2013, pp. 537–558, (6)–(7), p. 546.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The centering constants are `o(n a n)`.** If the normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically distributed random variables converge
in distribution to a law that is not a point mass, then `b n / (n a n) → 0`. The signs of the `a n`
play no role. This can fail when the limit is a point mass: for `X i = 1`, `a n = 1` and
`b n = n` the limit is the point mass at `0`, and `b n / (n a n) = 1` for `n ≥ 1`. -/
theorem tendsto_centering_div_natCast_mul_norming (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0) := by
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1 hconv
  have hinv : Tendsto (fun n ↦ (a n)⁻¹) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 <| by
      simpa only [Function.comp_def, abs_inv] using tendsto_inv_atTop_zero.comp
        (tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν
          (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv))
  -- It suffices that the point masses at `-b n / (n a n)` converge weakly to the point mass at `0`.
  have hneg : Tendsto (fun n ↦ -(b n / (n * a n))) atTop (𝓝 0) := by
    refine tendsto_map'_iff.1 ((tendsto_diracProba_iff_tendsto _).1 (tendsto_map'_iff.2 ?_))
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    -- Both the rows and `X 0 / a n` tend to `0`, and their quotient is the point mass.
    have h1 := hrows.tendsto_charFun_pow_of_iid tendsto_id (j := fun _ ↦ 1) (c := 0)
      (by simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) t
    have h2 : Tendsto (fun n ↦ charFun (P.map (X 0)) (t / a n)) atTop (𝓝 1) := by
      have := (TauCeti.continuous_charFun_of_opensMeasurableSpace (μ := P.map (X 0))).tendsto 0
      rw [charFun_zero, probReal_univ, Complex.ofReal_one] at this
      exact this.comp (by simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul t)
    have h3 := h1.div h2 one_ne_zero
    simp only [pow_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, div_one] at h3
    simp only [Function.comp_apply, diracProba, ProbabilityMeasure.coe_mk, charFun_dirac,
      inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    refine h3.congr' ?_
    filter_upwards [h2.eventually_ne one_ne_zero] with n hn
    rw [Pi.div_apply, Measure.charFun_map_sub_div, mul_div_cancel_right₀ _ hn]
    simp [div_div, mul_comm]
  simpa using hneg.neg

variable {α β m : ℝ} {s : ℝ≥0} [IsProbabilityMeasure (stableMeasure α β s m)]

/-- **The right tail of the summands at the scale of the norming.** Let `X 0, X 1, …` be independent
identically distributed real random variables, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to the stable law `S₀(α, β, s, m)`
with `s ≠ 0`, then `n P(X 0 > x a n) → C (1 + β) (s / x) ^ α` for every `x > 0`, where `C` is
`stableTailConstant α`. For `α = 2` the limit is `0`. For `s = 0` the limit law is a point mass, and
the statement can fail, as for the constant summands `X i = 1` with `a n = 1` and `b n = n`. -/
theorem tendsto_natCast_mul_measureReal_mul_norming_lt (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n) (hs : s ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (stableMeasure α β s m)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | x * a n < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (1 + β) * (s / x) ^ α)) := by
  obtain ⟨hα, hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  set ρ : ℕ → Measure ℝ := fun n ↦ (P.map (X 0)).map fun x ↦ (x - b n / n) / a n with hρdef
  have (n : ℕ) : IsProbabilityMeasure (ρ n) := by rw [hρdef]; infer_instance
  obtain ⟨T, hT⟩ := (isStableLawWithIndex_stableMeasure hα hβ (pos_iff_ne_zero.2 hs)
    m).isStableLaw.isInfinitelyDivisible.exists_hasLevyTriplet
  -- The tails of the centred rows converge at every point.
  have hrow : ∀ y > 0, Tendsto (fun n : ℕ ↦ n * (ρ n).real (Ioi y)) atTop
      (𝓝 (stableTailConstant α * (1 + β) * (s / y) ^ α)) := fun y hy ↦ by
    have haway := ((hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1
      hconv).tendstoAwayFromZero_of_iid tendsto_id hT
    have := haway.tendsto_measureReal_of_null_frontier (half_pos hy) (half_lt_self hy)
      (fun n ↦ have := (ρ n).smul_finite (ENNReal.natCast_ne_top n); measure_ne_top _ _)
      (T.measure_abs_ge_lt_top (half_pos hy)).ne measurableSet_Ioi
      (fun z hz ↦ (le_of_lt hz).trans (le_abs_self z)) (by
        rw [frontier_Ioi, hT.levyMeasure_singleton_of_stableMeasure])
    simpa only [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast, id_eq,
      hT.measureReal_levyMeasure_Ioi_of_stableMeasure hy] using this
  -- Moving the point by the centering `b n / (n a n) → 0` does not change the limit.
  have hshift : Tendsto (fun n ↦ x - b n / (n * a n)) atTop (𝓝 x) := by
    simpa using (hindep.tendsto_centering_div_natCast_mul_norming hident
      (not_isDegenerate_stableMeasure (pos_iff_ne_zero.2 hs) m) hconv).const_sub x
  have hG : ContinuousAt (fun y : ℝ ↦ stableTailConstant α * (1 + β) * (s / y) ^ α) x :=
    continuousAt_const.mul ((continuousAt_const.div continuousAt_id hx.ne').rpow_const
      (Or.inr hα.1.le))
  have hlim := (tendsto_uncurry_prod_nhds_of_antitoneOn (f := fun y n ↦ n * (ρ n).real (Ioi y))
    univ_mem (Eventually.of_forall fun n y _ z _ hyz ↦ by dsimp only; gcongr; finiteness) hG
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx)).mono hrow).frequently
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx)).mono hrow).frequently).comp
      (hshift.prodMk tendsto_id)
  refine hlim.congr' ?_
  filter_upwards [ha, eventually_ne_atTop 0] with n han hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hset : (fun z ↦ (z - b n / n) / a n) ⁻¹' Ioi (x - b n / (n * a n)) = Ioi (x * a n) := by
    ext z
    have : (x - b n / (n * a n)) * a n = x * a n - b n / n := by field_simp
    rw [mem_preimage, mem_Ioi, mem_Ioi, lt_div_iff₀ han, this, sub_lt_sub_iff_right]
  simp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, hρdef]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi, hset,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
  simp only [preimage, mem_Ioi]

/-- **The left tail of the summands at the scale of the norming.** Let `X 0, X 1, …` be independent
identically distributed real random variables, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to the stable law `S₀(α, β, s, m)`
with `s ≠ 0`, then `n P(X 0 < -x a n) → C (1 - β) (s / x) ^ α` for every `x > 0`, where `C` is
`stableTailConstant α`. For `α = 2` the limit is `0`. -/
theorem tendsto_natCast_mul_measureReal_lt_neg_mul_norming (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n) (hs : s ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (stableMeasure α β s m)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | X 0 ω < -(x * a n)}) atTop
      (𝓝 (stableTailConstant α * (1 - β) * (s / x) ^ α)) := by
  have hv := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have : IsProbabilityMeasure (stableMeasure α (-β) s (-m)) :=
    isProbabilityMeasure_stableMeasure_iff.2 (by simpa using hv)
  -- The normalized sums of the `-X i`, centred by `-b n`, converge to the reflected law.
  have hneg : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, -X i ω - -b n) / a n) atTop id (fun _ ↦ P)
      (stableMeasure α (-β) s (-m)) := by
    refine (hconv.continuous_comp continuous_neg).congr_map (fun n ↦ ?_) aemeasurable_id
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
      fun_prop
    · congr 1 with ω
      simp only [Function.comp_apply, Finset.sum_neg_distrib]
      ring
    · rw [Function.comp_id, Measure.map_id, ← stableMeasure_map_neg]
  have hindep' : iIndepFun (fun i ω ↦ -X i ω) P := hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
  simpa only [lt_neg, sub_eq_add_neg] using
    hindep'.tendsto_natCast_mul_measureReal_mul_norming_lt
      (fun i ↦ (hident i).comp measurable_neg) ha hs hneg hx

/-- **Spectral positivity of the limit.** Let `X 0, X 1, …` be independent identically distributed
real random variables whose left tail is negligible, `P(X 0 < -x) = o(P(X 0 > x))` as `x → ∞`, and
let `a n > 0` for large `n`. If `(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to a
law `ν` that is not a point mass, then `ν = stableMeasure α 1 s m` for some `0 < α ≤ 2`, `s > 0` and
`m`. For `α = 2` this is a normal law, for which the skewness plays no role. -/
theorem exists_eq_stableMeasure_one_right_of_isLittleO (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (htail : (fun x ↦ P.real {ω | X 0 ω < -x}) =o[atTop] fun x ↦ P.real {ω | x < X 0 ω}) :
    ∃ α ∈ Ioc (0 : ℝ) 2, ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ, ν = stableMeasure α 1 s m := by
  obtain ⟨α, hα, -, β, hβ, s, hs, m, rfl⟩ :=
    hindep.exists_eq_stableMeasure_of_tendstoInDistribution hident ha hν hconv
  refine ⟨α, hα, s, hs, m, ?_⟩
  rcases hα.2.eq_or_lt with rfl | hα2
  · rw [stableMeasure_two hβ, stableMeasure_two (by simp)]
  have hatop := hindep.tendsto_norming_atTop hident ha hν hconv
  have hright := hindep.tendsto_natCast_mul_measureReal_mul_norming_lt hident ha hs.ne' hconv
    one_pos
  have hleft := hindep.tendsto_natCast_mul_measureReal_lt_neg_mul_norming hident ha hs.ne' hconv
    one_pos
  simp only [one_mul] at hright hleft
  -- At the scale of the norming the left tail is negligible, so its constant is `0`.
  have h0 := tendsto_nhds_unique hleft ((isLittleO_one_iff ℝ).1
    (((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO
      (htail.comp_tendsto hatop)).trans_isBigO (hright.isBigO_one ℝ)))
  have hC := stableTailConstant_pos ⟨hα.1, hα2⟩
  have hsα : (0 : ℝ) < (s / 1 : ℝ) ^ α := by positivity
  have hβ0 : 1 - β = 0 := by
    rw [mul_eq_zero, or_iff_left hsα.ne', mul_eq_zero, or_iff_right hC.ne'] at h0
    exact h0
  rw [← sub_eq_zero.1 hβ0]

/-- **Summands bounded below have a spectrally positive limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with `X 0 ≥ c` almost surely, and let `a n > 0` for
large `n`. If `(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to a law `ν` that is not
a point mass, then `ν = stableMeasure α 1 s m` for some `0 < α ≤ 2`, `s > 0` and `m`. For the steps
of a left-continuous random walk, `c = -1`. -/
theorem exists_eq_stableMeasure_one_right_of_ae_le (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) {c : ℝ} (hc : ∀ᵐ ω ∂P, c ≤ X 0 ω) :
    ∃ α ∈ Ioc (0 : ℝ) 2, ∃ s : ℝ≥0, 0 < s ∧ ∃ m : ℝ, ν = stableMeasure α 1 s m :=
  hindep.exists_eq_stableMeasure_one_right_of_isLittleO hident ha hν hconv
    ((measureReal_lt_neg_eventuallyEq_zero hc).trans_isLittleO (isLittleO_zero _ _))

/-- **The Laplace exponent and the density of a spectrally positive limit with a mean.** Let
`X 0, X 1, …` be independent identically distributed real random variables whose left tail is
negligible, `P(X 0 < -x) = o(P(X 0 > x))` as `x → ∞`, and let `a n > 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to a law `ν` that is not a point mass
and has a finite mean `μ`, then `ν` is stable with an index `1 < α ≤ 2`, and there is `t > 0` with
`log ∫ e^{-l x} dν(x) = t l ^ α - l μ` for `l ≥ 0`, and the continuous density
`ν.charFunDensity` of `ν` is `y ↦ stableDensity α t (y - μ)`. The constant `t` depends on the
norming `a`. If `μ = 0`, the density at `0` is `t ^ (-1/α) / (α Γ(1 - 1/α))`, by
`TauCeti.Probability.stableDensity_zero_right`. -/
theorem exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_isLittleO (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (htail : (fun x ↦ P.real {ω | X 0 ω < -x}) =o[atTop] fun x ↦ P.real {ω | x < X 0 ω})
    (hint : Integrable id ν) :
    ∃ α ∈ Ioc (1 : ℝ) 2, IsStableLawWithIndex α ν ∧ ∃ t : ℝ, 0 < t ∧
      (∀ l, 0 ≤ l → cgf id ν (-l) = t * l ^ α - l * ∫ x, x ∂ν) ∧
      ν.charFunDensity = fun y ↦ stableDensity α t (y - ∫ x, x ∂ν) := by
  obtain ⟨α, hα, s, hs, m, rfl⟩ :=
    hindep.exists_eq_stableMeasure_one_right_of_isLittleO hident ha hν hconv htail
  have hα' : α ∈ Ioc 1 2 :=
    ⟨((integrable_id_stableMeasure_iff hα (by simp) s m).1 hint).resolve_left hs.ne', hα.2⟩
  have := coe_stableScale_pos hα'
  rw [integral_id_stableMeasure hα' (by simp)]
  refine ⟨α, hα', isStableLawWithIndex_stableMeasure hα (by simp) hs m,
    (s / stableScale α : ℝ) ^ α, by positivity,
    fun l hl ↦ cgf_id_stableMeasure_one_right hα' s m hl, funext fun y ↦ ?_⟩
  rw [← stablePDFReal_def, stablePDFReal_one_right hα'.1]

end ProbabilityTheory.iIndepFun
