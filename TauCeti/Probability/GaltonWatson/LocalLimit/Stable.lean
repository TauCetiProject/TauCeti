/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction
import TauCeti.Probability.GaltonWatson.LocalLimit.Basic
import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.GeneratingFunction.Complex
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.Stable.SpectrallyPositive
import TauCeti.Probability.Moments.Fractional

/-!
# The size of a critical Bienaymé–Galton–Watson tree with stable offspring

Let `ν` be an offspring law on `ℕ` of span `d` and generating function `f(w) = ∑ ν {k} w ^ k`, and
let `T` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν`. Suppose that, on the unit
circle,

`f(w) = w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1`,

where `α > 1` and `c ≠ 0`. Then `ν` is a critical probability law, `1 < α ≤ 2` and `c > 0`, and

`P(|T| = n) ∼ d c ^ (-1/α) / (α Γ(1 - 1/α)) · n ^ (-1 - 1/α)` as `n → ∞` along `n ≡ 1 (mod d)`.

The hypothesis says that `ν` is in the domain of normal attraction of the spectrally positive
`α`-stable law: if `ξ₁, ξ₂, …` are independent of law `ν`, then `(ξ₁ + ⋯ + ξₙ - n) / n ^ (1 / α)`
converges in distribution to the law with characteristic function `exp (c (-it) ^ α)`, whose density
is `p_c = TauCeti.Probability.stableDensity α c`. By Kemperman's formula `n P(|T| = n)` is the
probability that this sum is `n - 1`, which the lattice local limit theorem compares with
`d n ^ (-1/α) p_c(0)`.

For `α = 2` the hypothesis holds with `c = σ² / 2` when `ν` is critical with variance
`σ² ∈ (0, ∞)`, and the constant is the `d / √(2πσ²)` of
`MeasureTheory.Measure.tendsto_bgwLaw_vertexCount`. For `1 < α < 2` an example is the law with
`f(w) = w + (1 - w) ^ α / α`.

## Main results

* `MeasureTheory.Measure.isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow` and
  `MeasureTheory.Measure.offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow`: the expansion
  forces `ν` to be a critical probability law.
* `MeasureTheory.Measure.le_two_and_pos_of_isLittleO_integral_pow_sub_cpow`: it forces `α ≤ 2` and
  `c > 0`.
* `MeasureTheory.Measure.exists_tendstoInDistribution_of_isLittleO_integral_pow_sub_cpow`: the
  convergence in distribution of `(ξ₁ + ⋯ + ξₙ - n) / n ^ (1 / α)`.
* `MeasureTheory.Measure.isInDomainOfAttraction_map_natCast_of_isLittleO_integral_pow_sub_cpow`: `ν`
  lies in the domain of attraction of a spectrally positive stable law.
* `MeasureTheory.Measure.localLimit_convolutionPower_offspringSpan_of_isLittleO`: the local limit
  theorem for sums of independent offspring numbers.
* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_isLittleO`: the limit of
  `n ^ (1 + 1/α) P(|T| = n)`.
* `MeasureTheory.Measure.isEquivalent_bgwLaw_vertexCount_of_isLittleO`: the same limit as an
  asymptotic equivalence, with the explicit constant.

## References

* I. Kortchemski, *Invariance principles for Galton–Watson trees conditioned on the number of
  leaves*, Stochastic Process. Appl. 122 (2012), 3126–3172, Lemma 1.11, p. 3135.
* I. Kortchemski, A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees, in *Séminaire de Probabilités XLV*, Lecture Notes in Math. 2078,
  Springer, 2013, pp. 537–558, Theorem 1 (ii) and Lemma 1 (i), p. 544.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.StableTrees.Attraction.SizeProbability`: an earlier Lean formalization of the asymptotics of
  `P(|T| = n)` for offspring laws in a stable domain
  (`BGW.StableTrees.Attraction.sizeProb_lattice_asymp`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} {α c : ℝ}

/-! ### The expansion of the generating function -/

/-- If the generating function of a measure `ν` on `ℕ` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as
`w → 1` on the unit circle, with `α ≠ 0`, then `ν` is a probability measure, as one sees at
`w = 1`. -/
theorem isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (hα : α ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    IsProbabilityMeasure ν := by
  have h1 := (hν.def (c := 1) one_pos).self_of_nhdsWithin (by simp)
  have h2 : ((ν.real Set.univ : ℝ) : ℂ) = 1 := by
    simpa [Real.zero_rpow hα, hα, sub_eq_zero] using h1
  exact isProbabilityMeasure_iff_real.2 (by exact_mod_cast h2)

/-- If the generating function of `ν` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit
circle, then the characteristic function of `ξ - 1`, where `ξ` has law `ν`, is
`1 + c (-it) ^ α + o(|t| ^ α)` as `t → 0`. -/
theorem _root_.Asymptotics.IsLittleO.charFun_map_natCast_sub_one_sub_cpow
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    (fun t : ℝ ↦ charFun (ν.map fun k : ℕ ↦ (k - 1 : ℝ)) t - 1 -
      c * (-(t * Complex.I)) ^ (α : ℂ)) =o[𝓝 0] fun t ↦ |t| ^ α := by
  have hexp : Tendsto (fun t : ℝ ↦ Complex.exp (t * Complex.I)) (𝓝 0) (𝓝 1) := by
    have : Continuous fun t : ℝ ↦ Complex.exp (t * Complex.I) := by fun_prop
    simpa using this.tendsto 0
  have hexp' : Tendsto (fun t : ℝ ↦ Complex.exp (-(t * Complex.I))) (𝓝 0) (𝓝 1) := by
    have : Continuous fun t : ℝ ↦ Complex.exp (-(t * Complex.I)) := by fun_prop
    simpa using this.tendsto 0
  have hcircle : Tendsto (fun t : ℝ ↦ Complex.exp (t * Complex.I)) (𝓝 0)
      (𝓝[Metric.sphere 0 1] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨hexp, .of_forall fun t ↦ by simp [Complex.norm_exp]⟩
  have hequiv := isEquivalent_one_sub_exp_ofReal_mul_I.cpow_const (.of_forall fun t ↦ by simp) α
  -- The error of the hypothesis at `w = exp (i t)`.
  have h1 : (fun t : ℝ ↦ ∫ k, Complex.exp (t * Complex.I) ^ k ∂ν - Complex.exp (t * Complex.I) -
      c * (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ)) =o[𝓝 0] fun t ↦ |t| ^ α :=
    (hν.comp_tendsto hcircle).trans_isBigO (hequiv.isBigO.norm_norm.congr
      (fun t ↦ Complex.norm_cpow_real _ _) fun t ↦ Complex.norm_neg_ofReal_mul_I_cpow t α)
  -- The replacement of `exp (-i t) (1 - exp (i t)) ^ α` by `(-i t) ^ α`.
  have h2 : (fun t : ℝ ↦ Complex.exp (-(t * Complex.I)) *
      (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) - (-(t * Complex.I)) ^ (α : ℂ))
      =o[𝓝 0] fun t ↦ |t| ^ α :=
    ((((isEquivalent_const_iff_tendsto one_ne_zero).2 hexp').mul hequiv).isLittleO.congr_left
      fun t ↦ by simp).norm_right.congr_right fun t ↦ by simp
  have hchar (t : ℝ) : charFun (ν.map fun k : ℕ ↦ (k - 1 : ℝ)) t =
      Complex.exp (-(t * Complex.I)) * ∫ k, Complex.exp (t * Complex.I) ^ k ∂ν := by
    rw [AEMeasurable.charFun_map_sub_const (X := fun k : ℕ ↦ (k : ℝ)) .of_discrete,
      charFun_map_natCast]
    simp
  have hbdd : (fun t : ℝ ↦ Complex.exp (-(t * Complex.I))) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    hexp'.isBigO_one ℝ
  refine (((hbdd.mul_isLittleO h1).congr_right fun t ↦ one_mul _).add
    (h2.const_mul_left (c : ℂ))).congr_left fun t ↦ ?_
  have hone : Complex.exp (-(t * Complex.I)) * Complex.exp (t * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hchar]
  linear_combination -hone

/-- An expansion `w + c (1 - w) ^ α + o(|1 - w| ^ α)`, as `w → 1` on the unit circle, of the
generating function of a measure on `ℕ`, with `α > 1` and `c ≠ 0`, forces `α ≤ 2` and `c > 0`. -/
theorem le_two_and_pos_of_isLittleO_integral_pow_sub_cpow (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    α ≤ 2 ∧ 0 < c :=
  le_two_and_pos_of_isLittleO_charFun_sub_cpow hα hc hν.charFun_map_natCast_sub_one_sub_cpow

/-- If the generating function of a measure `ν` on `ℕ` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as
`w → 1` on the unit circle, with `α > 1`, then `ν` is critical. -/
theorem offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow (hα : 1 < α)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    ν.offspringMean = 1 := by
  have := isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (by linarith) hν
  have hO : (fun t : ℝ ↦ charFun (ν.map fun k : ℕ ↦ (k - 1 : ℝ)) t -
      (ν.map fun k : ℕ ↦ (k - 1 : ℝ)).real Set.univ) =O[𝓝 0] fun t ↦ |t| ^ α :=
    (hν.charFun_map_natCast_sub_one_sub_cpow.isBigO.add
      (isBigO_const_mul_neg_ofReal_mul_I_cpow c α _)).congr_left fun t ↦ by simp
  have hint := (integrable_map_measure aestronglyMeasurable_id .of_discrete).1
    (integrable_id_of_isBigO_sub_re_charFun hα hO.sub_re_charFun)
  have hint' : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    (hint.add (integrable_const 1)).congr (.of_forall fun k ↦ sub_add_cancel (k : ℝ) 1)
  have hmean := integral_id_eq_zero_of_isBigO_charFun_sub hα hO
  rw [integral_map .of_discrete (by fun_prop), integral_sub hint' (integrable_const 1),
    integral_natCast_eq_toReal_lintegral, ← offspringMean_def] at hmean
  simpa [sub_eq_zero, ENNReal.toReal_eq_one_iff] using hmean

/-- If the generating function of a measure `ν` on `ℕ` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as
`w → 1` on the unit circle, with `α > 1` and `c ≠ 0`, then `ν` charges `0`. For `c = 0` the measure
`ν = δ₁` is a counterexample. -/
theorem apply_singleton_zero_ne_zero_of_isLittleO_integral_pow_sub_cpow (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    ν {0} ≠ 0 := by
  intro h0
  have := isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (by linarith) hν
  have hdirac := eq_dirac_one_of_offspringMean_le_one
    (offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow hα hν).le h0
  -- For `ν = δ₁` the expansion also holds with `-c`, so that `c` and `-c` are both positive.
  have hν' : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - (-c : ℝ) * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α :=
    hν.neg_left.congr_left fun w ↦ by simp [hdirac]
  linarith [(le_two_and_pos_of_isLittleO_integral_pow_sub_cpow hα hc hν).2,
    (le_two_and_pos_of_isLittleO_integral_pow_sub_cpow hα (neg_ne_zero.2 hc) hν').2]

/-- **The expansion of the generating function and sums of offspring numbers.** Let the generating
function of `ν` be `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit circle, with `α > 1`
and `c ≠ 0`, and let `ξ 0, ξ 1, …` be independent of law `ν`. Then
`(ξ 0 + ⋯ + ξ (n - 1) - n) / n ^ (1 / α)` converges in distribution to the spectrally positive
stable law with Laplace exponent `c l ^ α`. -/
theorem exists_tendstoInDistribution_of_isLittleO_integral_pow_sub_cpow (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℕ}
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) :
    ∃ _ : IsProbabilityMeasure (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
        (c ^ α⁻¹ * stableLocation α)),
      IsStableLawWithIndex α (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
        (c ^ α⁻¹ * stableLocation α)) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n) / (n : ℝ) ^ α⁻¹) atTop id
        (fun _ ↦ P) (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
          (c ^ α⁻¹ * stableLocation α)) := by
  obtain ⟨hα2, hc0⟩ := le_two_and_pos_of_isLittleO_integral_pow_sub_cpow hα hc hν
  have hstable := isStableLawWithIndex_stableMeasure ⟨zero_lt_one.trans hα, hα2⟩
    (by simp : |(1 : ℝ)| ≤ 1) (mul_pos (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hc0 α⁻¹))
      (stableScale_pos ⟨hα, hα2⟩)) (c ^ α⁻¹ * stableLocation α)
  have := hstable.isProbabilityMeasure
  refine ⟨this, hstable, ?_⟩
  -- The limit law has location `0` in the parametrization in which sums need no centering.
  have hcent (n : ℕ) : stableCentering α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
      (c ^ α⁻¹ * stableLocation α) n = 0 := by
    have hS1 := stableS1Location_rpow_inv_mul_stableScale hc0.le α 0
    rw [zero_add] at hS1
    rw [stableCentering_of_ne_one hα.ne', hS1, mul_zero]
  have hstep : Measurable fun k : ℕ ↦ (k - 1 : ℝ) := .of_discrete
  have hconv := (hindep.comp _ fun _ ↦
    hstep).tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      (α := α) (β := 1) (s := Real.toNNReal (c ^ α⁻¹) * stableScale α)
      (m := c ^ α⁻¹ * stableLocation α)
      (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hstep) <| by
        rw [((HasLaw.mk hstep.aemeasurable rfl).comp (hlaw 0)).map_eq]
        simpa using isLittleO_sub_charFun_stableMeasure_stableScale ⟨hα, hα2⟩ hc0.le 0
          (by simpa using hν.charFun_map_natCast_sub_one_sub_cpow)
  simpa [hcent, Finset.sum_sub_distrib] using hconv

/-- **The expansion of the generating function and the domain of attraction.** If the generating
function of `ν` is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit circle, with `α > 1`
and `c ≠ 0`, then `ν`, as a law on `ℝ`, lies in the domain of attraction of the spectrally positive
stable law with Laplace exponent `c l ^ α`. -/
theorem isInDomainOfAttraction_map_natCast_of_isLittleO_integral_pow_sub_cpow
    [IsProbabilityMeasure ν] (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    ∃ _ : IsProbabilityMeasure (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
        (c ^ α⁻¹ * stableLocation α)),
      IsStableLawWithIndex α (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
        (c ^ α⁻¹ * stableLocation α)) ∧
      IsInDomainOfAttraction (ν.map fun k : ℕ ↦ (k : ℝ))
        (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
          (c ^ α⁻¹ * stableLocation α)) := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  obtain ⟨hprob, hstable, hconv⟩ := exists_tendstoInDistribution_of_isLittleO_integral_pow_sub_cpow
    hα hc hν hiid.iIndepFun hiid.hasLaw
  exact ⟨hprob, hstable, (hiid.comp (f := fun k : ℕ ↦ (k : ℝ))
    .of_discrete).iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution
    (hiid.comp .of_discrete).hasLaw ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) hconv⟩

/-! ### Sums of independent offspring numbers -/

/-- **The local limit theorem for sums of offspring numbers, stable case.** Let `ν` be a measure on
`ℕ` of span `d` whose generating function is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the
unit circle, with `α > 1` and `c ≠ 0`. Then `ν` is a probability measure and, uniformly in `k`,
the probability that `n` independent numbers of law `ν` add up to `d k` satisfies
`(n ^ (1 / α) / d) P(ξ₁ + ⋯ + ξₙ = d k) - p_c((d k - n) / n ^ (1 / α)) → 0`, where
`p_c = stableDensity α c`. -/
theorem localLimit_convolutionPower_offspringSpan_of_isLittleO (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |(n : ℝ) ^ α⁻¹ / ν.offspringSpan * (ν.convolutionPower n).real {ν.offspringSpan * k} -
          stableDensity α c ((ν.offspringSpan * k - n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  have := isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (by linarith) hν
  have hcrit := offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow hα hν
  have hd : ν.offspringSpan ≠ 0 :=
    offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 (by simp [hcrit])
  have h0 := apply_singleton_zero_ne_zero_of_isLittleO_integral_pow_sub_cpow hα hc hν
  have hcast := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := (Nat.cast : ℕ → ℤ)) .of_discrete
  have hlaw : ((infinitePi fun _ ↦ ν).map fun ω : ℕ → ℕ ↦ (((ω 0 : ℕ) : ℤ) - (1 : ℝ) : ℝ)) =
      ν.map fun k : ℕ ↦ (k - 1 : ℝ) := by
    have hev := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
    conv_rhs => rw [← hev.map_eq, map_map .of_discrete hev.measurable]
    simp only [Function.comp_def, Function.eval, Int.cast_natCast]
  have hφ := hν.charFun_map_natCast_sub_one_sub_cpow
  rw [← hlaw] at hφ
  refine localLimit_convolutionPower_offspringSpan_of_infinitePi ν fun ε hε ↦ ?_
  filter_upwards [hcast.iIndepFun.localLimit_lattice_of_isLittleO_charFun_sub_cpow
    (fun i ↦ hcast.identDistrib i 0)
    (hasMaximalSpan_map_natCast_eval_infinitePi h0 hd 0) hα hc hφ ε hε]
    with n hn k
  simpa using hn (ν.offspringSpan * k)

/-- **Local probabilities of offspring sums, stable case.** Under the expansion
`f(w) = w + c (1 - w) ^ α + o(|1 - w| ^ α)` of the generating function of `ν`, with `α > 1` and
`c ≠ 0`, the probability that `n` independent offspring numbers add up to `n - 1` satisfies
`n ^ (1 / α) P(ξ₁ + ⋯ + ξₙ = n - 1) → d p_c(0)` as `n = d j + 1 → ∞`, where `d` is the span of `ν`
and `p_c = stableDensity α c`. -/
theorem tendsto_rpow_mul_convolutionPower_offspringSpan_of_isLittleO (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ α⁻¹ *
        (ν.convolutionPower (ν.offspringSpan * j + 1)).real {ν.offspringSpan * j}) atTop
      (𝓝 (ν.offspringSpan * stableDensity α c 0)) := by
  have hcrit := offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow hα hν
  have hd : ν.offspringSpan ≠ 0 :=
    offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 (by simp [hcrit])
  exact tendsto_mul_convolutionPower_offspringSpan_of_localLimit hd (a := fun n ↦ (n : ℝ) ^ α⁻¹)
    ((tendsto_rpow_atTop (inv_pos.2 (by linarith))).comp tendsto_natCast_atTop_atTop)
    (continuous_stableDensity α c).continuousAt
    (localLimit_convolutionPower_offspringSpan_of_isLittleO hα hc hν)

/-! ### The number of vertices of the tree -/

/-- **The size of a critical BGW tree, stable case.** Let `ν` be an offspring law of span `d` whose
generating function is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as `w → 1` on the unit circle, with
`α > 1` and `c ≠ 0`; then `ν` is a critical probability law, `α ≤ 2` and `c > 0`. The number of
vertices `|T|` of the BGW tree satisfies `n ^ (1 + 1 / α) P(|T| = n) → d p_c(0)` as
`n = d j + 1 → ∞`, where `p_c = stableDensity α c`. -/
theorem tendsto_bgwLaw_vertexCount_of_isLittleO (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (1 + α⁻¹) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan * stableDensity α c 0)) := by
  have := isProbabilityMeasure_of_isLittleO_integral_pow_sub_cpow (by linarith) hν
  refine (tendsto_rpow_mul_convolutionPower_offspringSpan_of_isLittleO hα hc hν).congr fun j ↦ ?_
  have hK := natCast_mul_measureReal_bgwLaw_vertexCount ν
    (Nat.le_add_left 1 (ν.offspringSpan * j))
  rw [Nat.add_sub_cancel] at hK
  rw [← hK, ← mul_assoc, add_comm 1 α⁻¹, Real.rpow_add_one (by positivity)]

/-- **The size of a critical BGW tree, stable case**, as an asymptotic equivalence. Let `ν` be an
offspring law of span `d` whose generating function is `w + c (1 - w) ^ α + o(|1 - w| ^ α)` as
`w → 1` on the unit circle, with `α > 1` and `c ≠ 0`. Then
`P(|T| = n) ∼ d c ^ (-1/α) / (α Γ(1 - 1/α)) n ^ (-(1 + 1/α))` as `n = d j + 1 → ∞`. -/
theorem isEquivalent_bgwLaw_vertexCount_of_isLittleO (hα : 1 < α) (hc : c ≠ 0)
    (hν : (fun w : ℂ ↦ ∫ k, w ^ k ∂ν - w - c * (1 - w) ^ (α : ℂ))
      =o[𝓝[Metric.sphere 0 1] 1] fun w ↦ ‖1 - w‖ ^ α) :
    (fun j : ℕ ↦ (bgwLaw ν).real
        {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}) ~[atTop]
      fun j ↦ ν.offspringSpan * (c ^ (-1 / α) / (α * Real.Gamma (1 - 1 / α))) *
        ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(1 + α⁻¹)) := by
  obtain ⟨hα2, hc0⟩ := le_two_and_pos_of_isLittleO_integral_pow_sub_cpow hα hc hν
  have hcrit := offspringMean_eq_one_of_isLittleO_integral_pow_sub_cpow hα hν
  have hd : ν.offspringSpan ≠ 0 :=
    offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 (by simp [hcrit])
  have hconst : ν.offspringSpan * stableDensity α c 0 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hd) (stableDensity_zero_pos ⟨hα, hα2⟩ hc0).ne'
  rw [← stableDensity_zero_right ⟨hα, hα2⟩]
  refine (((isEquivalent_const_iff_tendsto hconst).2
    (tendsto_bgwLaw_vertexCount_of_isLittleO hα hc hν)).mul (.refl (u := fun j : ℕ ↦
      ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(1 + α⁻¹))))).congr_left (.of_forall fun j ↦ ?_)
  rw [Pi.mul_apply, mul_right_comm, ← Real.rpow_add (by positivity)]
  simp

end MeasureTheory.Measure
