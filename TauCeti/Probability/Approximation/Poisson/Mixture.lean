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
import TauCeti.MeasureTheory.Function.LpSeminorm.UnitInterval
import TauCeti.Probability.Approximation.Poisson.IncreasingCoupling
import TauCeti.Probability.DeFinetti.Bool
import TauCeti.Probability.Distributions.Bernoulli.Measurability
import TauCeti.Probability.Distributions.Bernoulli.Mixture

/-!
# Poisson approximation for mixtures of independent indicators

Draw a parameter `θ` from a probability measure `π`, and then independent indicators `xᵢ` with
success probabilities `p θ i`. If the functions `p · i` vary together, that is, if they are pairwise
monovarying, then a large value of one indicator suggests a favourable `θ`, and so makes the other
indicators more likely: if `xᵢ = true` has positive probability, conditioning on it moves the joint
law of the indicators upwards, by a coupling in which no indicator decreases
(`TauCeti.Probability.exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure`). The Chen-Stein bound
for increasing couplings then compares the number of successes with a Poisson law, with an error
which is explicit in the means and covariances of the success probabilities.

The two main cases have a single random success probability `q`: the number of successes in `n`
trials then has a mixed binomial law, and by de Finetti's theorem this covers the first `n` members
of every exchangeable sequence of indicators.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`.

## Main statements

* `TauCeti.Probability.tvDist_map_occurrences_bind_pi_bernoulliMeasure_le`: the Poisson
  approximation of the number of successes in such a mixture.
* `TauCeti.Probability.tvDist_bind_binomial_le`: the Poisson approximation of mixed binomial laws.
* `TauCeti.Probability.Exchangeable.tvDist_map_occurrences_le`: the Poisson approximation of the
  number of successes among the first `n` members of an exchangeable sequence of indicators.

## References

* A. D. Barbour, L. Holst, S. Janson, *Poisson Approximation*, Oxford University Press, 1992.
* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), Theorem 4.14, for the
  bound under increasing couplings.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

namespace TauCeti.Probability

variable {ι Θ : Type*} [Fintype ι] [MeasurableSpace Θ] {π : Measure Θ} {p : Θ → ι → I}

/-- The intensity of a mixture of laws of independent indicators over a measure `π` is the sum of
the integrals over `π` of the success probabilities. If `π` is a probability measure, these
integrals are the mean success probabilities. -/
theorem coe_intensity_bind_pi_bernoulliMeasure (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) :
    (intensity (π.bind fun θ ↦ Measure.pi fun i ↦ bernoulliMeasure true false (p θ i)) : ℝ) =
      ∑ i, ∫ θ, (p θ i : ℝ) ∂π := by
  rw [coe_intensity]
  exact Finset.sum_congr rfl fun i _ ↦ measureReal_bind_pi_bernoulliMeasure_eval_eq_true hp i

variable [IsProbabilityMeasure π]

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
  have := isProbabilityMeasure_bind (aemeasurable_pi_bernoulliMeasure
    (x := fun _ _ ↦ true) (y := fun _ _ ↦ false) (fun _ ↦ aemeasurable_const)
    (fun _ ↦ aemeasurable_const) hp) (ae_of_all _ fun _ ↦ inferInstance)
  refine (tvDist_le_of_increasingCoupling _ fun i hi ↦ ?_).trans_eq ?_
  · obtain ⟨γ, hγ, hle⟩ := exists_isCoupling_cond_ae_le_bind_pi_bernoulliMeasure hp
      (fun j ↦ hmono j i) hi
    exact ⟨γ, hγ, hle.mono fun z hz j _ ↦ hz j⟩
  rw [variance_occurrences_sub_intensity_add_eq, coe_intensity_bind_pi_bernoulliMeasure hp]
  simp only [measureReal_bind_pi_bernoulliMeasure_eval_eq_true hp]
  congr 2
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [covariance_eq_sub (hp _).memLp_coe_unitInterval (hp _).memLp_coe_unitInterval,
    measureReal_bind_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true hp
      (Finset.mem_offDiag.1 hq).2.2]
  simp only [Pi.mul_apply]

/-! ### A common random success probability -/

omit [Fintype ι] [IsProbabilityMeasure π] in
/-- Under the mixture over a measure `π` of the laws of `n` independent indicators with common
success probability `q θ`, the number of successes is distributed as the mixture over `π` of the
binomial laws with success probability `q θ`. -/
theorem map_occurrences_bind_pi_bernoulliMeasure {q : Θ → I} (hq : AEMeasurable q π) (n : ℕ) :
    (π.bind fun θ ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (q θ)).map
      occurrences = π.bind fun θ ↦ binomial n (q θ) := by
  have h := (hasLaw_card_filter_bind_pi_bernoulliMeasure (ι := Fin n) Bool.false_ne_true.symm
    (measurableSet_singleton _) hq).map_eq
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
  rw [hint, map_occurrences_bind_pi_bernoulliMeasure hq] at h
  refine h.trans_eq ?_
  have hcard : ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self n)]
    push_cast
    ring
  simp only [hm, covariance_self (hq.memLp_coe_unitInterval (p := 2)).aemeasurable,
    Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
  rcases eq_or_ne (m : ℝ) 0 with hm0 | hm0
  · simp [hm0]
  rcases eq_or_ne (n : ℝ) 0 with hn0 | hn0
  · simp [hn0]
  field_simp

/-! ### Exchangeable sequences -/

/-- **Poisson approximation for exchangeable indicators.** Let `X₀, X₁, …` be an exchangeable
sequence of indicators, `m = P(X₀ = true)` and `c = P(X₀ = X₁ = true) - m²` the covariance of two
of them. The number of `X₀, …, Xₙ₋₁` that are `true` has a law within
`2 (1 - e^(-nm)) ((n - 1) c / m + m)` of `Po(nm)`. For independent indicators `c = 0`. -/
theorem Exchangeable.tvDist_map_occurrences_le {X : ℕ → Θ → Bool} (hX : Exchangeable π X)
    (hXm : ∀ n, AEMeasurable (X n) π) {m : ℝ≥0} (hm : π.real {ω | X 0 ω = true} = m) (n : ℕ) :
    tvDist (π.map fun ω ↦ occurrences fun i : Fin n ↦ X i ω) (poissonMeasure (n * m)) ≤
      2 * (1 - Real.exp (-(n * m))) *
        ((n - 1) * (π.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2) / m + m) := by
  obtain ⟨q, hqm, hq⟩ := hX.exists_map_eq_bind_pi_bernoulliMeasure hXm
  have hlaw (n : ℕ) := hq n (fun i ↦ i) Fin.val_injective
  have hF (n : ℕ) : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) π := .of_eval fun i ↦ hXm i
  -- the probabilities of one and of two indicators are the first two moments of `q`
  have hq1 : ∫ ω, (q ω : ℝ) ∂π = m := by
    have h := map_measureReal_apply_of_aemeasurable (hF 1)
      (Set.toFinite {x : Fin 1 → Bool | x 0 = true}).measurableSet
    rw [hlaw, measureReal_bind_pi_bernoulliMeasure_eval_eq_true fun _ ↦ hqm.aemeasurable] at h
    rw [h, ← hm]
    rfl
  have hq2 : ∫ ω, (q ω : ℝ) * q ω ∂π = π.real {ω | X 0 ω = true ∧ X 1 ω = true} := by
    have h := map_measureReal_apply_of_aemeasurable (hF 2)
      (Set.toFinite {x : Fin 2 → Bool | x 0 = true ∧ x 1 = true}).measurableSet
    rw [hlaw, measureReal_bind_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true
      (fun _ ↦ hqm.aemeasurable) zero_ne_one] at h
    rw [h]
    rfl
  have hcount : (π.map fun ω ↦ occurrences fun i : Fin n ↦ X i ω) =
      π.bind fun ω ↦ binomial n (q ω) := by
    rw [← map_occurrences_bind_pi_bernoulliMeasure hqm.aemeasurable, ← hlaw,
      AEMeasurable.map_map_of_aemeasurable (measurable_of_finite _).aemeasurable (hF n)]
    rfl
  have hvar : Var[fun ω ↦ (q ω : ℝ); π] =
      π.real {ω | X 0 ω = true ∧ X 1 ω = true} - m ^ 2 := by
    rw [variance_eq_sub hqm.aemeasurable.memLp_coe_unitInterval, hq1, ← hq2]
    simp only [Pi.pow_apply, sq]
  rw [hcount, ← hvar]
  exact tvDist_bind_binomial_le hqm.aemeasurable hq1 n

end TauCeti.Probability
