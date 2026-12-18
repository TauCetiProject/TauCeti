/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The central limit theorem for Poisson-binomial laws

A Poisson-binomial law is the law of a sum of independent Bernoulli variables whose success
probabilities `p i` need not agree. Its mean is `∑ i, p i` and its variance is
`∑ i, p i (1 - p i)`. This file proves that, along any sequence of Poisson-binomial laws whose
variance tends to infinity, the standardized counts converge in distribution to the standard
Gaussian law. No assumption on the individual success probabilities is needed: some of them may
be `0` or `1`, and their number may grow arbitrarily.

The proof realizes each law as the sum of independent Bernoulli coordinates of a product space,
where the centred summands are bounded by `1`, applies the central limit theorem for bounded
summands with diverging variance
(`ProbabilityTheory.HasLaw.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le`, a consequence of
the Lindeberg–Feller theorem), and transfers the convergence to an arbitrary
random variable with the same law.

## Main results

* `ProbabilityTheory.HasLaw.tendstoInDistribution_poissonBinomialMeasure`: counts `X n` with the
  Poisson-binomial laws of `p n`, and `∑ i, p n i (1 - p n i) → ∞`, satisfy
  `(X n - ∑ i, p n i) / √(∑ i, p n i (1 - p n i)) → N(0, 1)` in distribution.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 4.2.25 and its proof.
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley, 1995, Section 27, Example 27.4.
-/

public section

noncomputable section

open MeasureTheory Filter TauCeti.Probability
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : Ω' → ℝ}

/-- **The central limit theorem for Poisson-binomial laws.** Let `X n` have the Poisson-binomial
law with success probabilities `p n i`, `i : ι n`, that is, the law of a sum of independent
Bernoulli variables of parameters `p n i`, the `n`th count living on its own probability space.
If the variance `∑ i, p n i (1 - p n i)` tends to infinity, then the standardized counts
`(X n - ∑ i, p n i) / √(∑ i, p n i (1 - p n i))` converge in distribution to any random variable
`Y` with the standard Gaussian law. -/
theorem HasLaw.tendstoInDistribution_poissonBinomialMeasure
    (hY : HasLaw Y (gaussianReal 0 1) P') {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {p : (n : ℕ) → ι n → I} {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℕ}
    (hX : ∀ n, HasLaw (X n) (poissonBinomialMeasure (p n)) (P n))
    (hvar : Tendsto (fun n ↦ ∑ i, (p n i : ℝ) * (1 - p n i)) atTop atTop) :
    TendstoInDistribution
      (fun n ω ↦ ((X n ω : ℝ) - ∑ i, (p n i : ℝ)) / √(∑ i, (p n i : ℝ) * (1 - p n i)))
      atTop Y P P' := by
  -- the independent Bernoulli coordinates of the product spaces
  set Q : (n : ℕ) → Measure (ι n → ℕ) := fun n ↦ Measure.pi fun i ↦ Ber((1 : ℕ), 0, p n i)
  have hZ n i : HasLaw (fun x : ι n → ℕ ↦ (x i : ℝ)) Ber((1 : ℝ), 0, p n i) (Q n) :=
    hasLaw_cast_eval_bernoulliMeasure (p n) i
  have hmean n i : (Q n)[fun x ↦ (x i : ℝ)] = (p n i : ℝ) :=
    integral_of_hasLaw_bernoulliMeasure (hZ n i)
  have hindep n : iIndepFun (fun (i : ι n) (x : ι n → ℕ) ↦ (x i : ℝ)) (Q n) :=
    iIndepFun_pi (X := fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_from_nat.aemeasurable
  have hbound n i : ∀ᵐ x ∂(Q n), |(x i : ℝ) - (Q n)[fun x ↦ (x i : ℝ)]| ≤ 1 := by
    rw [hmean]
    have h0 := unitInterval.nonneg (p n i)
    have h1 := unitInterval.le_one (p n i)
    have h01 : ∀ᵐ y ∂Ber((1 : ℝ), 0, p n i), |y - (p n i : ℝ)| ≤ 1 := by
      rw [ae_iff, bernoulliMeasure_apply_of_notMem_of_notMem]
      · exact (measurableSet_le (f := fun y : ℝ ↦ |y - (p n i : ℝ)|) (by fun_prop)
          measurable_const).compl
      all_goals simp only [Set.mem_ofPred_eq, not_not, abs_le]; constructor <;> linarith
    exact ae_of_ae_map (hZ n i).aemeasurable ((hZ n i).map_eq ▸ h01)
  have hvarZ n : ∑ i, Var[fun x : ι n → ℕ ↦ (x i : ℝ); Q n] = ∑ i, (p n i : ℝ) * (1 - p n i) :=
    Finset.sum_congr rfl fun i _ ↦ variance_of_hasLaw_bernoulliMeasure (hZ n i)
  have h := hY.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le hindep
    (fun n i ↦ (hZ n i).aemeasurable) hbound (hvar.congr fun n ↦ (hvarZ n).symm)
  simp only [hmean, hvarZ, Finset.sum_sub_distrib] at h
  -- transfer from the product spaces to the given counts: on both sides, the standardized count
  -- is the standardization `g n` applied to a variable with the real cast of the
  -- Poisson-binomial law, so both have the law of `g n` under that law
  set g : (n : ℕ) → ℝ → ℝ := fun n s ↦
    (s - ∑ i, (p n i : ℝ)) / √(∑ i, (p n i : ℝ) * (1 - p n i))
  have hg n : HasLaw (g n) (((poissonBinomialMeasure (p n)).map Nat.cast).map (g n))
      ((poissonBinomialMeasure (p n)).map Nat.cast) :=
    hasLaw_map (by fun_prop)
  have hsum n : HasLaw (fun x : ι n → ℕ ↦ ∑ i, (x i : ℝ))
      ((poissonBinomialMeasure (p n)).map Nat.cast) (Q n) :=
    ⟨Finset.aemeasurable_fun_sum _ fun i _ ↦ (hZ n i).aemeasurable,
      map_sum_natCast_pi_bernoulliMeasure (p n)⟩
  have hcast n : HasLaw (fun ω ↦ (X n ω : ℝ)) ((poissonBinomialMeasure (p n)).map Nat.cast)
      (P n) :=
    (hasLaw_map measurable_from_nat.aemeasurable).fun_comp (hX n)
  exact h.congr_map (fun n ↦ ((hg n).fun_comp (hcast n)).aemeasurable) hY.aemeasurable
    (Eventually.of_forall fun n ↦
      ((hg n).fun_comp (hsum n)).map_eq.trans ((hg n).fun_comp (hcast n)).map_eq.symm) rfl

end ProbabilityTheory
