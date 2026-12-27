/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Approximation.Poisson.ChenStein
public import TauCeti.Probability.Exchangeability.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.DeFinetti.Theorem
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.Bernoulli.StochasticOrder
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Exchangeability.MixedIID.Implications
import TauCeti.Probability.StochasticOrder.Coupling

/-!
# Poisson approximation for mixtures of independent indicators

Draw a parameter `θ` from a probability measure `π`, and then independent indicators `xᵢ` with
success probabilities `p θ i`. If the functions `p · i` vary together, that is, if they are pairwise
monovarying, then a large value of one indicator suggests a favourable `θ`, and so makes the other
indicators more likely. This file makes that precise: conditioning on `xᵢ = true` moves the joint
law of the indicators upwards, by a coupling in which no indicator decreases. The Chen-Stein bound
for increasing couplings then compares the number of successes with a Poisson law, with an error
which is explicit in the means and covariances of the success probabilities.

The two main cases have a single random success probability `q`: the number of successes in `n`
trials then has a mixed binomial law, and by de Finetti's theorem this covers the first `n` members
of every exchangeable sequence of indicators.

The coupling is obtained from the coupling theorem for the stochastic order, so it is not explicit.
The required inequality `P(U) P(xᵢ = true) ≤ P(U ∩ {xᵢ = true})` for increasing events `U` follows
from its version for fixed `θ` by Chebyshev's association inequality.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`.

## Main statements

* `TauCeti.Probability.exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure`: the increasing
  coupling of a mixture of independent indicators with its law conditioned on `xᵢ = true`.
* `TauCeti.Probability.tvDist_map_occurrences_bind_pi_bernoulliMeasure_le`: the Poisson
  approximation of the number of successes in such a mixture.
* `TauCeti.Probability.tvDist_bind_binomial_le`: the Poisson approximation of mixed binomial laws.
* `TauCeti.Probability.Exchangeable.tvDist_map_occurrences_le`: the Poisson approximation of the
  number of successes among the first `n` members of an exchangeable sequence of indicators.

## References

* A. D. Barbour, L. Holst, S. Janson, *Poisson Approximation*, Oxford University Press, 1992.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), Theorem 4.14, for the
  bound under increasing couplings.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952, Theorem 236, for Chebyshev's association inequality.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace TauCeti.Probability

/-! ### Chebyshev's association inequality -/

/-- **Chebyshev's association inequality.** Under a probability measure, two real functions that
monovary are positively correlated: `(∫ f) * ∫ g ≤ ∫ f * g`. -/
private theorem integral_mul_integral_le_of_monovary {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ} (h : Monovary f g)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ := by
  have hint : Integrable (fun p : α × α ↦ f p.1 * (g p.1 - g p.2)) (μ.prod μ) :=
    ((hfg.comp_fst μ).sub (hf.mul_prod hg)).congr (ae_of_all _ fun p ↦ (mul_sub _ _ _).symm)
  have hswap : Integrable (fun p : α × α ↦ f p.2 * (g p.2 - g p.1)) (μ.prod μ) := hint.swap
  have key := integral_mul_sub_comp_prod_eq_sub hf hg hfg
  have key' : ∫ p : α × α, f p.2 * (g p.2 - g p.1) ∂μ.prod μ =
      ∫ p : α × α, f p.1 * (g p.1 - g p.2) ∂μ.prod μ :=
    integral_prod_swap fun p : α × α ↦ f p.1 * (g p.1 - g p.2)
  -- `(f x - f y) * (g x - g y) ≥ 0` is the sum of `f x * (g x - g y)` and its image under the swap
  have hnonneg : 0 ≤ ∫ p : α × α, (f p.1 * (g p.1 - g p.2) + f p.2 * (g p.2 - g p.1)) ∂μ.prod μ :=
    integral_nonneg fun p ↦ by
      have := h.sub_mul_sub_nonneg p.1 p.2
      dsimp only [Pi.zero_apply]
      linarith
  rw [integral_add hint hswap, key', key] at hnonneg
  linarith

/-! ### Independent indicators -/

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ] {π : Measure Θ} {p : Θ → ι → I}

/-- Fixing the `i`-th indicator to be `true` can only help an increasing event. -/
private theorem measureReal_pi_mul_le (q : ι → I) (i : ι) {U : Set (ι → Bool)}
    (hU : IsUpperSet U) :
    (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U * q i ≤
      (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real (U ∩ {x | x i = true}) := by
  classical
  set P := fun j ↦ bernoulliMeasure true false (q j)
  have hmp := measurePreserving_update_prod_pi P i
  have hq : (P i).real {true} = q i := by simp [P]
  rw [← hq, ← measureReal_prod_prod,
    ← hmp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ⟨x, b⟩ ⟨hx, rfl⟩
  exact ⟨hU (le_update_self_iff.2 (Bool.le_true _)) hx, by simp⟩

/-- The probability of an increasing event is monotone in the success probabilities. -/
private theorem measureReal_pi_mono {U : Set (ι → Bool)} (hU : IsUpperSet U) :
    Monotone fun q : ι → I ↦ (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U :=
  fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top _ _) <|
    (StochasticLE.pi fun j ↦ stochasticLE_bernoulliMeasure Bool.false_lt_true.le (h j)).measure_le
      (Set.toFinite _).measurableSet hU

/-- Two distinct indicators are both `true` with the product of their probabilities. -/
private theorem measureReal_pi_and (q : ι → I) {i j : ι} (hij : i ≠ j) :
    (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real {x | x i = true ∧ x j = true} =
      q i * q j := by
  have h := (iIndepFun_pi (μ := fun j ↦ bernoulliMeasure true false (q j)) (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id).indepFun hij
  have h' := congrArg ENNReal.toReal (indepFun_iff_measure_inter_preimage_eq_mul.1 h {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _))
  rw [ENNReal.toReal_mul] at h'
  simpa only [← measureReal_def, id_eq, Set.preimage, Set.mem_singleton_iff, ← Set.ofPred_and,
    measureReal_pi_bernoulliMeasure_eval_eq_true] using h'

/-! ### Mixtures -/

private theorem aemeasurable_pi_bernoulliMeasure (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) :
    AEMeasurable (fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)) π :=
  (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure
    (fun i (q : ι → I) ↦ (⟨bernoulliMeasure true false (q i), inferInstance⟩ :
      ProbabilityMeasure Bool))
    fun i ↦ (measurable_const.bernoulliMeasure measurable_const
      (measurable_pi_apply i)).subtype_mk).comp_aemeasurable (AEMeasurable.of_eval hp)

/-- The mass of an event under a mixture of independent indicators. -/
private theorem measureReal_bind_pi (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π)
    (s : Set (ι → Bool)) :
    (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real s =
      ∫ θ, (Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real s ∂π :=
  Measure.bind_apply_real (aemeasurable_pi_bernoulliMeasure hp) (Set.toFinite _).measurableSet
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)

variable [IsProbabilityMeasure π]

private theorem isProbabilityMeasure_bind_pi (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) :
    IsProbabilityMeasure
      (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)) :=
  isProbabilityMeasure_bind (aemeasurable_pi_bernoulliMeasure hp)
    (ae_of_all _ fun _ ↦ inferInstance)

omit [Fintype ι] in
private theorem memLp_coe {q : Θ → I} (hq : AEMeasurable q π) {r : ENNReal} :
    MemLp (fun θ ↦ (q θ : ℝ)) r π :=
  .of_bound (measurable_subtypeVal.comp_aemeasurable hq).aestronglyMeasurable 1
    (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (q θ).property.1]
      exact (q θ).property.2)

private theorem integrable_measureReal_pi (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π)
    (s : Set (ι → Bool)) :
    Integrable (fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real s) π :=
  .of_bound ((Measure.measurable_coe (Set.toFinite s).measurableSet).comp_aemeasurable
    (aemeasurable_pi_bernoulliMeasure hp)).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

/-- In a mixture of independent indicators whose success probabilities vary together, each
indicator is positively correlated with every increasing event. -/
private theorem measureReal_mul_le_of_monovary (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π)
    (hmono : ∀ i j, Monovary (fun θ ↦ p θ i) fun θ ↦ p θ j) (i : ι) {U : Set (ι → Bool)}
    (hU : IsUpperSet U) :
    (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real U *
        (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
          {x | x i = true} ≤
      (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real
        (U ∩ {x | x i = true}) := by
  rw [measureReal_bind_pi hp, measureReal_bind_pi hp, measureReal_bind_pi hp]
  simp only [measureReal_pi_bernoulliMeasure_eval_eq_true]
  have hmv : Monovary
      (fun θ ↦ (Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real U)
      fun θ ↦ (p θ i : ℝ) :=
    fun _ _ h ↦ measureReal_pi_mono hU fun j ↦ hmono j i h
  have hU' := integrable_measureReal_pi hp U
  have hi := (memLp_coe (hp i) (r := 1)).integrable le_rfl
  have hUi : Integrable (fun θ ↦
      (Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).real U * (p θ i : ℝ)) π := by
    refine .of_bound (hU'.aestronglyMeasurable.mul hi.aestronglyMeasurable) 1
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg measureReal_nonneg (p θ i).property.1)]
    exact (mul_le_of_le_one_left (p θ i).property.1 measureReal_le_one).trans (p θ i).property.2
  exact (integral_mul_integral_le_of_monovary hmv hU' hi hUi).trans
    (integral_mono hUi (integrable_measureReal_pi hp _) fun θ ↦ measureReal_pi_mul_le (p θ) i hU)

/-- **Mixtures of independent indicators have increasing couplings.** Draw `θ` from `π` and then
independent indicators with success probabilities `p θ i`, where the functions `p · i` vary
together: `p θ i < p θ' i` implies `p θ j ≤ p θ' j`. Then the joint law `ξ` of the indicators and
its conditioned law `ξ[· | xᵢ = true]` have a coupling under which, almost surely, no indicator
decreases. -/
theorem exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π)
    (hmono : ∀ i j, Monovary (fun θ ↦ p θ i) fun θ ↦ p θ j) {i : ι}
    (hi : (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))
      {x | x i = true} ≠ 0) :
    ∃ γ : Measure ((ι → Bool) × (ι → Bool)),
      IsCoupling γ (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))
        ((π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i))[|
          {x | x i = true}]) ∧
      ∀ᵐ z ∂γ, ∀ j, z.1 j ≤ z.2 j := by
  have := isProbabilityMeasure_bind_pi hp
  have := cond_isProbabilityMeasure hi
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  refine (stochasticLE_iff_exists_isCoupling _ _).1 ((stochasticLE_def _ _).2 fun U _ hU ↦ ?_)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, cond_real_apply (Set.toFinite _).measurableSet.nullMeasurableSet,
    Set.inter_comm]
  have hpos := measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).2 hi)
  rw [le_div_iff₀ hpos]
  exact measureReal_mul_le_of_monovary hp hmono i hU

omit [IsProbabilityMeasure π] in
/-- The intensity of a mixture of independent indicators is the sum of the mean success
probabilities. -/
theorem coe_intensity_bind_pi_bernoulliMeasure (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) :
    (intensity (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)) : ℝ) =
      ∑ i, ∫ θ, (p θ i : ℝ) ∂π := by
  rw [coe_intensity]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [measureReal_bind_pi hp, measureReal_pi_bernoulliMeasure_eval_eq_true]

/-- **Poisson approximation of a mixture of independent indicators.** Draw `θ` from `π` and then
independent indicators with success probabilities `p θ i`, where the functions `p · i` vary
together. With `λ = ∑ᵢ E pᵢ` the mean number of indicators that are `true`, the law of that
number is within `2 (1 - e^(-λ)) / λ · (∑_{i ≠ j} Cov(pᵢ, pⱼ) + ∑ᵢ (E pᵢ)²)` of `Po(λ)`. The first
sum measures the dependence between the indicators, and is `0` when `p` does not depend on
`θ`. -/
theorem tvDist_map_occurrences_bind_pi_bernoulliMeasure_le
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π)
    (hmono : ∀ i j, Monovary (fun θ ↦ p θ i) fun θ ↦ p θ j) :
    tvDist ((π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)).map
        occurrences)
      (poissonMeasure
        (intensity (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)))) ≤
      2 * ((1 - Real.exp (-∑ i, ∫ θ, (p θ i : ℝ) ∂π)) / ∑ i, ∫ θ, (p θ i : ℝ) ∂π) *
        (∑ q ∈ Finset.univ.offDiag, cov[fun θ ↦ (p θ q.1 : ℝ), fun θ ↦ (p θ q.2 : ℝ); π] +
          ∑ i, (∫ θ, (p θ i : ℝ) ∂π) ^ 2) := by
  have := isProbabilityMeasure_bind_pi hp
  refine (tvDist_le_of_increasingCoupling _ fun i hi ↦ ?_).trans_eq ?_
  · obtain ⟨γ, hγ, hle⟩ := exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure hp hmono hi
    exact ⟨γ, hγ, hle.mono fun z hz j _ ↦ hz j⟩
  rw [variance_occurrences_sub_intensity_add_eq, coe_intensity_bind_pi_bernoulliMeasure hp]
  have hone (i : ι) : (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false
      (p θ i)).real {x | x i = true} = ∫ θ, (p θ i : ℝ) ∂π := by
    simp only [measureReal_bind_pi hp, measureReal_pi_bernoulliMeasure_eval_eq_true]
  simp only [hone]
  congr 2
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [covariance_eq_sub (memLp_coe (hp _)) (memLp_coe (hp _)), measureReal_bind_pi hp]
  simp only [measureReal_pi_and _ (Finset.mem_offDiag.1 hq).2.2, Pi.mul_apply]

/-! ### A common random success probability -/

omit [IsProbabilityMeasure π] in
private theorem map_occurrences_bind_pi {q : Θ → I} (hq : AEMeasurable q π) (n : ℕ) :
    (π.bind fun θ ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (q θ)).map
      occurrences = π.bind fun θ ↦ binomial n (q θ) := by
  rw [Measure.map_bind (aemeasurable_pi_bernoulliMeasure fun _ ↦ hq)
    (measurable_of_finite _).aemeasurable]
  congr 1
  funext θ
  have h := (hasLaw_card_filter_pi_bernoulliMeasure (ι := Fin n) Bool.false_ne_true.symm
    (measurableSet_singleton _) (q θ)).map_eq
  rwa [Fintype.card_fin, ← funext occurrences_def] at h

/-- **Poisson approximation of mixed binomial laws.** Let `q` be a random success probability with
mean `m`. The number of successes in `n` trials which, given `q`, are independent with success
probability `q`, has a law within `2 (1 - e^(-nm)) ((n - 1) Var(q) / m + m)` of `Po(nm)`. For
`m = 0` or `n = 0` both sides are `0`. -/
theorem tvDist_bind_binomial_le {q : Θ → I} (hq : AEMeasurable q π) {m : ℝ≥0}
    (hm : ∫ θ, (q θ : ℝ) ∂π = m) (n : ℕ) :
    tvDist (π.bind fun θ ↦ binomial n (q θ)) (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m))) * ((n - 1) * Var[fun θ ↦ (q θ : ℝ); π] / m + m) := by
  have hp (_ : Fin n) : AEMeasurable (fun θ ↦ q θ) π := hq
  have h := tvDist_map_occurrences_bind_pi_bernoulliMeasure_le hp fun _ _ ↦ monovary_self q
  have hint : intensity (π.bind fun θ ↦ Measure.pi fun _ : Fin n ↦
      bernoulliMeasure true false (q θ)) = n * m := by
    ext
    simp [coe_intensity_bind_pi_bernoulliMeasure hp, hm]
  rw [hint, map_occurrences_bind_pi hq] at h
  refine h.trans_eq ?_
  have hcard : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self n)]
    push_cast
    ring
  simp only [hm, covariance_self (memLp_coe hq (r := 2)).aemeasurable, Finset.sum_const,
    nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
  rcases eq_or_ne (m : ℝ) 0 with hm0 | hm0
  · simp [hm0]
  rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
  · simp [hn0]
  field_simp

/-! ### Exchangeable sequences -/

omit [Fintype ι] in
/-- The first `n` members of an exchangeable sequence of indicators are, for a random success
probability `q` which does not depend on `n`, conditionally independent with probability `q`. -/
private theorem Exchangeable.exists_map_eq_bind_pi {X : ℕ → Θ → Bool} (hX : Exchangeable π X)
    (hXm : ∀ n, AEMeasurable (X n) π) :
    ∃ q : Θ → I, AEMeasurable q π ∧ ∀ n : ℕ, (π.map fun ω (i : Fin n) ↦ X i ω) =
      π.bind fun ω ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (q ω) := by
  obtain ⟨ν, hν⟩ := (mixedIID_of_conditionallyIID
      (conditionallyIID_of_exchangeable hX hXm)).exists_mixingRepresentative
  refine ⟨fun ω ↦ ⟨(ν ω : Measure Bool).real {true}, measureReal_nonneg, measureReal_le_one⟩,
    ?_, fun n ↦ ?_⟩
  · exact (((Measure.measurable_coe (measurableSet_singleton true)).comp
      (measurable_subtypeVal.comp hν.measurable_mixingRepresentative)).ennreal_toReal.subtype_mk
        ).aemeasurable
  · have h := hν.prefixLaw_eq_mixture n
    rw [prefixLaw_def, blockLaw_def] at h
    rw [h]
    congr 1
    funext ω
    rw [ProbabilityMeasure.toMeasure_pi]
    congr 1
    funext _
    refine ext_iff_measureReal_singleton.2 fun b ↦ ?_
    cases b
    · rw [measureReal_singleton_false, measureReal_singleton_false, probReal_univ, probReal_univ]
      simp
    · simp

/-- **Poisson approximation for exchangeable indicators.** Let `X₀, X₁, …` be an exchangeable
sequence of indicators, `m = P(X₀ = true)` and `c = P(X₀ = X₁ = true) - m²` the covariance of two
of them. The number of `X₀, …, Xₙ₋₁` that are `true` has a law within
`2 (1 - e^(-nm)) ((n - 1) c / m + m)` of `Po(nm)`. For independent indicators `c = 0`. -/
theorem Exchangeable.tvDist_map_occurrences_le {X : ℕ → Θ → Bool} (hX : Exchangeable π X)
    (hXm : ∀ n, AEMeasurable (X n) π) {m : ℝ≥0} (hm : π.real {ω | X 0 ω = true} = m) (n : ℕ) :
    tvDist (π.map fun ω ↦ occurrences fun i : Fin n ↦ X i ω) (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m))) *
        ((n - 1) * (π.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2) / m + m) := by
  obtain ⟨q, hq, hlaw⟩ := hX.exists_map_eq_bind_pi hXm
  have hF (n : ℕ) : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) π := .of_eval fun i ↦ hXm i
  -- the probabilities of one and of two indicators are the first two moments of `q`
  have hq1 : ∫ ω, (q ω : ℝ) ∂π = m := by
    have h := map_measureReal_apply_of_aemeasurable (hF 1)
      (Set.toFinite {x : Fin 1 → Bool | x 0 = true}).measurableSet
    rw [hlaw, measureReal_bind_pi fun _ ↦ hq] at h
    simp only [measureReal_pi_bernoulliMeasure_eval_eq_true] at h
    rw [h, ← hm]
    rfl
  have hq2 : ∫ ω, (q ω : ℝ) * q ω ∂π = π.real {ω | X 0 ω = true ∧ X 1 ω = true} := by
    have h := map_measureReal_apply_of_aemeasurable (hF 2)
      (Set.toFinite {x : Fin 2 → Bool | x 0 = true ∧ x 1 = true}).measurableSet
    rw [hlaw, measureReal_bind_pi fun _ ↦ hq] at h
    simp only [measureReal_pi_and _ (zero_ne_one : (0 : Fin 2) ≠ 1)] at h
    rw [h]
    rfl
  have hcount : (π.map fun ω ↦ occurrences fun i : Fin n ↦ X i ω) =
      π.bind fun ω ↦ binomial n (q ω) := by
    rw [← map_occurrences_bind_pi hq, ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (measurable_of_finite _).aemeasurable (hF n)]
    rfl
  have hvar : Var[fun ω ↦ (q ω : ℝ); π] =
      π.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2 := by
    rw [variance_eq_sub (memLp_coe hq), hq1, ← hq2]
    simp only [Pi.pow_apply, sq]
  rw [hcount, ← hvar]
  exact tvDist_bind_binomial_le hq hq1 n

end TauCeti.Probability
