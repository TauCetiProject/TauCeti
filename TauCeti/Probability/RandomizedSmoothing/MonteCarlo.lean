/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.CertifiedRadius
public import TauCeti.Probability.RandomizedSmoothing.ClopperPearson
public import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Monte Carlo certificates for randomized smoothing

For a fixed class, `hitCount` counts its occurrences in independent Gaussian noisy inputs.
Its binomial law transports exact Clopper–Pearson coverage to the sampling space. Combining
coverage with the one-sided Gaussian certified radius bounds the probability of returning a
false certificate by the confidence level `α`.

The event `certifyFailure` includes the acceptance test that the lower confidence bound exceeds
`1/2`. It records failure of the actual smoothed-classifier certificate, rather than merely
failure of the confidence bound. The former event is contained in the latter.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, CERTIFY and Proposition 2, with its proof in
  the appendix.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability.RandomizedSmoothing

section HitCount

variable {E : Type*} [Add E] [SMul ℝ E] {ι : Type*}

/-- The number of noisy inputs in the sample `ω` on which `C` returns the class `A`. -/
def hitCount {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => C (x + σ • ω i) = A).card

/-- The hit count is the sum of the indicators of the class decision region. -/
theorem hitCount_eq_sum {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ C x A ω =
      ∑ i, {z : E | C (x + σ • z) = A}.indicator (1 : E → ℕ) (ω i) := by
  classical
  simp [hitCount, Set.indicator, Finset.sum_boole]

/-- A sample of size `N` contains at most `N` hits. -/
theorem hitCount_le {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ C x A ω ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- An empty sample contains no hits. -/
@[simp]
theorem hitCount_zero (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin 0 → E) :
    hitCount σ C x A ω = 0 := by
  simp [hitCount_eq_sum]

/-- Every sample is a hit for the class of a constant classifier. -/
@[simp]
theorem hitCount_const_self {N : ℕ} (σ : ℝ) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ (fun _ => A) x A ω = N := by
  simp [hitCount_eq_sum]

/-- A constant classifier has no hits for a different class. -/
@[simp]
theorem hitCount_const_of_ne {N : ℕ} (σ : ℝ) (x : E) {a A : ι} (h : a ≠ A)
    (ω : Fin N → E) : hitCount σ (fun _ => a) x A ω = 0 := by
  simp [hitCount_eq_sum, h]

variable [MeasurableSpace E] [MeasurableAdd E] [MeasurableConstSMul ℝ E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The hit count of a measurable classifier is measurable. -/
@[fun_prop]
theorem measurable_hitCount {σ : ℝ} {C : E → ι} {x : E} {A : ι} {N : ℕ}
    (hC : Measurable C) : Measurable (hitCount (N := N) σ C x A) := by
  have hs : MeasurableSet {z : E | C (x + σ • z) = A} :=
    (hC.comp (by fun_prop)) (measurableSet_singleton A)
  simp_rw [funext (hitCount_eq_sum σ C x A)]
  exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator hs).comp (by fun_prop)

end HitCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {ι : Type*}

/-- The procedure accepts a lower confidence bound greater than `1/2`, but its proposed
radius fails to certify the class. -/
def certifyFailure (α σ : ℝ) (C : E → ι) (x : E) (A : ι) (N : ℕ) : Set (Fin N → E) :=
  {ω | 1 / 2 < cpLower α N (hitCount σ C x A ω) ∧
    ¬ SmoothCertified σ C x A
      (σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω)))}

/-- Membership in the event of a false Monte Carlo certificate. -/
@[simp]
theorem mem_certifyFailure {α σ : ℝ} {C : E → ι} {x : E} {A : ι} {N : ℕ}
    {ω : Fin N → E} :
    ω ∈ certifyFailure α σ C x A N ↔
      1 / 2 < cpLower α N (hitCount σ C x A ω) ∧
        ¬ SmoothCertified σ C x A
          (σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω))) := Iff.rfl

/-- No certificate is returned from an empty sample at a level below one. -/
@[simp]
theorem certifyFailure_zero {α : ℝ} (hα : α < 1) (σ : ℝ) (C : E → ι) (x : E) (A : ι) :
    certifyFailure α σ C x A 0 = ∅ := by
  ext ω
  simp [hα]

/-- At level zero no sample passes the acceptance test. -/
@[simp]
theorem certifyFailure_level_zero (σ : ℝ) (C : E → ι) (x : E) (A : ι) (N : ℕ) :
    certifyFailure 0 σ C x A N = ∅ := by
  ext ω
  simp [cpLower_eq_zero_of_nonpos le_rfl (hitCount_le σ C x A ω)]

/-- A certificate for the class of a constant classifier is always true. -/
@[simp]
theorem certifyFailure_const (α σ : ℝ) (x : E) (A : ι) (N : ℕ) :
    certifyFailure α σ (fun _ => A) x A N = ∅ := by
  ext ω
  simp [smoothCertified_const]

variable [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {σ α : ℝ} {C : E → ι} {x : E} {A : ι} {N : ℕ}

/-- Independent Gaussian samples give a binomial hit count, with success probability equal
to the smoothed class probability. -/
theorem hasLaw_hitCount (hC : Measurable C) :
    HasLaw (hitCount (N := N) σ C x A)
      Bin(N, ⟨classProb σ C A x, classProb_nonneg .., classProb_le_one ..⟩)
      (Measure.pi fun _ : Fin N => stdGaussian E) := by
  classical
  have hs : MeasurableSet {z : E | C (x + σ • z) = A} :=
    (hC.comp (by fun_prop)) (measurableSet_singleton A)
  have h : HasLaw (hitCount (N := N) σ C x A)
      (poissonBinomialMeasure fun _ : Fin N =>
        ⟨classProb σ C A x, classProb_nonneg .., classProb_le_one ..⟩)
      (Measure.pi fun _ : Fin N => stdGaussian E) := by
    simp_rw [classProb_def]
    exact hasLaw_card_filter_mem_pi (fun _ : Fin N => stdGaussian E) (fun _ => hs)
  simpa only [poissonBinomialMeasure_const, Fintype.card_fin] using h

/-- The event of returning a false certificate is measurable. -/
theorem measurableSet_certifyFailure (hC : Measurable C) :
    MeasurableSet (certifyFailure α σ C x A N) := by
  exact (measurable_hitCount hC)
    (t := {k : ℕ | 1 / 2 < cpLower α N k ∧
      ¬ SmoothCertified σ C x A (σ * (gaussianReal 0 1).quantile (cpLower α N k))}) .of_discrete

/-- A false accepted certificate requires the Clopper–Pearson bound to overestimate the true
class probability. -/
theorem certifyFailure_subset_lt_cpLower (hσ : 0 ≤ σ) (hC : Measurable C) (hα : α < 1) :
    certifyFailure α σ C x A N ⊆
      {ω | classProb σ C A x < cpLower α N (hitCount σ C x A ω)} := by
  intro ω hω
  by_contra h
  exact hω.2 (smoothCertified_of_lower_bound hσ hC
    ⟨by linarith [hω.1], cpLower_lt_one hα (hitCount_le σ C x A ω)⟩ (not_lt.1 h))

/-- **Soundness of Monte Carlo certification.** For a fixed class and independent Gaussian
samples, the probability of returning a false certificate is at most `α`. -/
theorem certify_failure_le (hσ : 0 ≤ σ) (hC : Measurable C) (hα : α ∈ Ico 0 1)
    (x : E) (A : ι) (N : ℕ) :
    (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure α σ C x A N) ≤ α := by
  refine (measureReal_mono (certifyFailure_subset_lt_cpLower hσ hC hα.2)).trans ?_
  rw [(hasLaw_hitCount (σ := σ) (x := x) (A := A) (N := N) hC).measureReal_eq
    (p := fun k => classProb σ C A x < cpLower α N k) .of_discrete]
  exact binomial_real_lt_cpLower_le hα.1 N _

end TauCeti.Probability.RandomizedSmoothing
