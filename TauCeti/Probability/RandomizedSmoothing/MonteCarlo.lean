/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.PoissonBinomial.Count
public import TauCeti.Probability.RandomizedSmoothing.CertifiedRadius
public import TauCeti.Probability.RandomizedSmoothing.ClopperPearson

/-!
# Monte Carlo certification of a smoothed classifier

The class probabilities `P_c(x) = classProb σ C c x` of a Gaussian-smoothed classifier cannot be
computed exactly; the certification procedure of Cohen, Rosenfeld and Kolter estimates them by
sampling. Given a class `A`, it draws `N` independent standard Gaussian vectors
`ω : Fin N → E`, counts the *hits* `K(ω) = hitCount σ C x A ω`, the samples on which the base
classifier returns `A` at the noisy input `x + σ • ω i`, and computes the Clopper–Pearson lower
bound `q(ω) = cpLower α N (K ω)`. If `q(ω) > 1 / 2` it returns the certificate "the smoothed
classifier predicts `A` on the ball of radius `σ Φ⁻¹ q(ω)` about `x`".

This file proves the guarantee of that procedure. The hit count has law `Bin(N, P_A(x))`
(`hasLaw_hitCount`). A false certificate, the event `certifyFailure σ C x A α N`, forces
`P_A(x) < q(ω)` by the one-sided certified radius, and that event has probability at most `α` by
the coverage of the Clopper–Pearson bound. Hence the procedure returns a false certificate with
probability at most `α` (`measureReal_certifyFailure_le`). The same bound holds when `A` is
selected from a second, independent sample (`measureReal_prod_certifyFailure_le`), by Fubini's
theorem. The independence is needed: if no class is strictly the most probable at `x` and the
class is read off the single estimation sample itself, the procedure at a level `α ∈ (1 / 2, 1)`
returns a false certificate with probability one (`measureReal_certifyFailure_self_eq_one`).
Finally, for `σ ≥ 0` and `α ∈ [0, 1)` every returned radius is at most
`σ Φ⁻¹ (α ^ (1 / N))`, the radius after `N` hits in `N` samples
(`mul_quantile_cpLower_hitCount_le`). Some radius is returned for some classifier and samples
exactly when `N ≥ 1` and `α ^ (1 / N) > 1 / 2` (`exists_half_lt_cpLower_hitCount_iff`), so none is
ever returned when `α ^ (1 / N) ≤ 1 / 2`; when some radius is returned, this bound is the greatest
returned radius (`isGreatest_mul_quantile_cpLower_hitCount`).

## Main definitions

* `TauCeti.Probability.RandomizedSmoothing.hitCount`: the number of samples classified as `A`.
* `TauCeti.Probability.RandomizedSmoothing.certifyFailure`: the samples on which the procedure
  returns a false certificate.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.hasLaw_hitCount`: the hit count is binomial.
* `TauCeti.Probability.RandomizedSmoothing.measureReal_certifyFailure_le`: a false certificate
  has probability at most `α`.
* `TauCeti.Probability.RandomizedSmoothing.measureReal_prod_certifyFailure_le`: the same, with
  the class selected from an independent sample.
* `TauCeti.Probability.RandomizedSmoothing.measureReal_certifyFailure_self_eq_one`: without that
  independence, a false certificate can have probability one.
* `TauCeti.Probability.RandomizedSmoothing.isGreatest_mul_quantile_cpLower_hitCount`: for
  `σ ≥ 0`, `α ∈ [0, 1)`, `N ≥ 1` and `α ^ (1 / N) > 1 / 2`, the greatest radius the procedure
  returns with `N` samples is `σ Φ⁻¹ (α ^ (1 / N))`.
* `TauCeti.Probability.RandomizedSmoothing.exists_half_lt_cpLower_hitCount_iff`: for
  `α ∈ [0, 1)`, some radius is returned exactly when `N ≥ 1` and `α ^ (1 / N) > 1 / 2`.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, the CERTIFY procedure and Proposition 2 in Section 3.2,
  with the proof in the Appendix; the limit on the returned radius is discussed in Section 3.2.2.
* A prior formalization of the law of the hit count and of the Monte Carlo guarantee is in
  lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Certificates/Smoothing/MC.lean` and `Smoothing/CP.lean`, BSD-3 licensed).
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

/-- The filtered-cardinality formula for the hit count. -/
theorem hitCount_def [DecidableEq ι] {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ C x A ω = (Finset.univ.filter fun i => C (x + σ • ω i) = A).card := by
  unfold hitCount
  congr 1
  ext i
  simp

/-- The hit count is the sum of the indicators of the class decision region. -/
theorem hitCount_eq_sum_indicator {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ C x A ω =
      ∑ i, {z : E | C (x + σ • z) = A}.indicator (1 : E → ℕ) (ω i) := by
  classical
  rw [hitCount_def, Finset.card_filter]
  simp [indicator_apply]

/-- A sample of size `N` contains at most `N` hits. -/
theorem hitCount_le {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin N → E) :
    hitCount σ C x A ω ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)

/-- The class that the base classifier returns on the sample `ω i` has at least one hit. -/
theorem hitCount_self_pos {N : ℕ} (σ : ℝ) (C : E → ι) (x : E) (ω : Fin N → E) (i : Fin N) :
    0 < hitCount σ C x (C (x + σ • ω i)) ω := by
  classical
  rw [hitCount_def]
  exact Finset.card_pos.2 ⟨i, by simp⟩

/-- An empty sample contains no hits. -/
@[simp]
theorem hitCount_zero (σ : ℝ) (C : E → ι) (x : E) (A : ι) (ω : Fin 0 → E) :
    hitCount σ C x A ω = 0 := by
  simp [hitCount_eq_sum_indicator]

/-- Every sample is a hit for the class of a constant classifier. -/
@[simp]
theorem hitCount_const_self {N : ℕ} (σ : ℝ) (A : ι) (x : E) (ω : Fin N → E) :
    hitCount σ (fun _ => A) x A ω = N := by
  simp [hitCount_eq_sum_indicator]

/-- A constant classifier has no hits for a different class. -/
@[simp]
theorem hitCount_const_of_ne {N : ℕ} (σ : ℝ) (x : E) {a A : ι} (h : a ≠ A)
    (ω : Fin N → E) : hitCount σ (fun _ => a) x A ω = 0 := by
  simp [hitCount_eq_sum_indicator, h]

variable [MeasurableSpace E] [MeasurableAdd E] [MeasurableConstSMul ℝ E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable {C : E → ι}

private theorem measurableSet_hit (hC : Measurable C) (σ : ℝ) (x : E) (A : ι) :
    MeasurableSet {z : E | C (x + σ • z) = A} :=
  (hC.comp (by fun_prop)) (measurableSet_singleton A)

/-- The hit count of a measurable classifier is measurable. -/
@[fun_prop]
theorem measurable_hitCount {σ : ℝ} {C : E → ι} {x : E} {A : ι} {N : ℕ}
    (hC : Measurable C) : Measurable (hitCount (N := N) σ C x A) := by
  simp_rw [funext (hitCount_eq_sum_indicator σ C x A)]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator (measurableSet_hit hC σ x A)).comp (measurable_pi_apply i)

end HitCount

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  {σ : ℝ} {C : E → ι} {x : E} {A : ι} {N : ℕ} {α : ℝ}

/-! ### Limits of the procedure

The procedure returns the radius `σ Φ⁻¹ q(ω)` exactly when `q(ω) = cpLower α N (hitCount σ C x A ω)`
exceeds `1 / 2`. Since the hit count is at most `N`, the bound `q(ω)` is at most `α ^ (1 / N)`,
its value after `N` hits in `N` samples. -/

/-- **A bound on the returned radius.** For `σ ≥ 0` and `α ∈ [0, 1)`, every radius
`σ Φ⁻¹ (cpLower α N K)` computed from a hit count `K` with positive Clopper–Pearson bound is at
most `σ Φ⁻¹ (α ^ (1 / N))`, whatever the classifier and the samples. -/
theorem mul_quantile_cpLower_hitCount_le (hσ : 0 ≤ σ) (hα : α ∈ Ico 0 1) (ω : Fin N → E)
    (h : 0 < cpLower α N (hitCount σ C x A ω)) :
    σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω)) ≤
      σ * (gaussianReal 0 1).quantile (α ^ ((1 : ℝ) / N)) :=
  mul_le_mul_of_nonneg_left
    (quantile_cpLower_le_quantile_rpow _ hα (hitCount_le σ C x A ω) h) hσ

/-- **When a radius can be returned.** For `α ∈ [0, 1)`, the procedure with `N` samples returns
a radius for some classifier and some samples, that is, the Clopper–Pearson bound of the hit
count exceeds `1 / 2`, exactly when `N ≥ 1` and `α ^ (1 / N) > 1 / 2`. In particular no radius
is ever returned when `α ^ (1 / N) ≤ 1 / 2`. -/
theorem exists_half_lt_cpLower_hitCount_iff (hα : α ∈ Ico 0 1) (σ : ℝ) (x : E) (A : ι) :
    (∃ (C : E → ι) (ω : Fin N → E), 1 / 2 < cpLower α N (hitCount σ C x A ω)) ↔
      1 ≤ N ∧ 1 / 2 < α ^ ((1 : ℝ) / N) := by
  constructor
  · rintro ⟨C, ω, h⟩
    refine ⟨Nat.one_le_iff_ne_zero.2 fun hN => ?_,
      h.trans_le (cpLower_le_rpow hα.1 (hitCount_le σ C x A ω))⟩
    subst hN
    -- With no samples the hit count is `0`, and so is its bound.
    rw [Nat.le_zero.1 (hitCount_le σ C x A ω), cpLower_zero hα.2] at h
    norm_num at h
  · -- A constant classifier hits on every sample, so its bound is `α ^ (1 / N)`.
    rintro ⟨hN, h⟩
    exact ⟨fun _ => A, 0, by rwa [hitCount_const_self, cpLower_self hα.1 hα.2.le hN]⟩

/-- **The largest returned radius is attained.** For `σ ≥ 0`, `α ∈ [0, 1)`, `N ≥ 1` and
`α ^ (1 / N) > 1 / 2`, the greatest radius that the procedure with `N` samples returns, over all
classifiers and samples, is `σ Φ⁻¹ (α ^ (1 / N))`, which a constant classifier returns. -/
theorem isGreatest_mul_quantile_cpLower_hitCount (hσ : 0 ≤ σ) (hα : α ∈ Ico 0 1) (hN : 1 ≤ N)
    (h : 1 / 2 < α ^ ((1 : ℝ) / N)) (x : E) (A : ι) :
    IsGreatest {r | ∃ (C : E → ι) (ω : Fin N → E), 1 / 2 < cpLower α N (hitCount σ C x A ω) ∧
        σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω)) = r}
      (σ * (gaussianReal 0 1).quantile (α ^ ((1 : ℝ) / N))) := by
  have hconst : ∀ ω : Fin N → E, cpLower α N (hitCount σ (fun _ => A) x A ω) = α ^ ((1 : ℝ) / N) :=
    fun ω => by rw [hitCount_const_self, cpLower_self hα.1 hα.2.le hN]
  refine ⟨⟨fun _ => A, 0, by rwa [hconst], by rw [hconst]⟩, ?_⟩
  rintro _ ⟨C, ω, hω, rfl⟩
  exact mul_quantile_cpLower_hitCount_le hσ hα ω (by linarith)

/-! ### The failure event -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The *failure event* of the Monte Carlo certification with `N` samples at level `α`: the
samples `ω` whose Clopper–Pearson lower bound `q = cpLower α N (hitCount σ C x A ω)` exceeds
`1 / 2`, so that the procedure returns the radius `σ Φ⁻¹ q`, while the smoothed classifier is
not certified at `x` with class `A` and that radius. -/
def certifyFailure (σ : ℝ) (C : E → ι) (x : E) (A : ι) (α : ℝ) (N : ℕ) : Set (Fin N → E) :=
  {ω | 1 / 2 < cpLower α N (hitCount σ C x A ω) ∧
    ¬ SmoothCertified σ C x A (σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω)))}

/-- Membership in the failure event. -/
@[simp]
theorem mem_certifyFailure_iff {ω : Fin N → E} :
    ω ∈ certifyFailure σ C x A α N ↔ 1 / 2 < cpLower α N (hitCount σ C x A ω) ∧
      ¬ SmoothCertified σ C x A
        (σ * (gaussianReal 0 1).quantile (cpLower α N (hitCount σ C x A ω))) :=
  Iff.rfl

/-- No certificate is returned from an empty sample at a level below one. -/
@[simp]
theorem certifyFailure_zero {α : ℝ} (hα : α < 1) (σ : ℝ) (C : E → ι) (x : E) (A : ι) :
    certifyFailure σ C x A α 0 = ∅ := by
  ext ω
  simp [hα]

/-- At level zero no sample passes the acceptance test. -/
@[simp]
theorem certifyFailure_level_zero (σ : ℝ) (C : E → ι) (x : E) (A : ι) (N : ℕ) :
    certifyFailure σ C x A 0 N = ∅ := by
  ext ω
  simp [cpLower_eq_zero_of_nonpos le_rfl (hitCount_le σ C x A ω)]

/-- A certificate for the class of a constant classifier is always true. -/
@[simp]
theorem certifyFailure_const (α σ : ℝ) (x : E) (A : ι) (N : ℕ) :
    certifyFailure σ (fun _ => A) x A α N = ∅ := by
  ext ω
  simp [smoothCertified_const]

variable [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The failure event is measurable: it depends on the samples only through the hit count. -/
theorem measurableSet_certifyFailure (hC : Measurable C) (σ : ℝ) (x : E) (A : ι) (α : ℝ)
    (N : ℕ) : MeasurableSet (certifyFailure σ C x A α N) :=
  -- `certifyFailure` is by definition the preimage of a set of counts under the hit count.
  measurable_hitCount hC (.of_discrete (s := {k | 1 / 2 < cpLower α N k ∧
    ¬ SmoothCertified σ C x A (σ * (gaussianReal 0 1).quantile (cpLower α N k))}))

/-- **The law of the hit count.** Under `N` independent standard Gaussian samples, the number of
hits for the class `A` has the binomial law `Bin(N, P_A(x))`. -/
theorem hasLaw_hitCount (hC : Measurable C) (σ : ℝ) (x : E) (A : ι) (N : ℕ) :
    HasLaw (fun ω : Fin N → E => hitCount σ C x A ω)
      Bin(N, ⟨classProb σ C A x, classProb_nonneg σ C A x, classProb_le_one σ C A x⟩)
      (Measure.pi fun _ : Fin N => stdGaussian E) := by
  classical
  -- Count the coordinates in the event of a hit, which has probability `P_A(x)` for each sample.
  have h := hasLaw_card_filter_mem_pi (fun _ : Fin N => stdGaussian E)
    (s := fun _ => {z : E | C (x + σ • z) = A})
    fun _ => (measurableSet_hit hC σ x A).nullMeasurableSet
  simp only [mem_ofPred_eq, ← classProb_def] at h
  -- `h` counts the hits by the definition of `hitCount`, and the two proofs that the success
  -- probability lies in `[0, 1]` agree by proof irrelevance.
  have h' : HasLaw (fun ω : Fin N → E => hitCount σ C x A ω)
      (poissonBinomialMeasure fun _ : Fin N =>
        ⟨classProb σ C A x, classProb_nonneg σ C A x, classProb_le_one σ C A x⟩)
      (Measure.pi fun _ : Fin N => stdGaussian E) := h
  rwa [poissonBinomialMeasure_const, Fintype.card_fin] at h'

/-! ### The certification guarantee -/

/-- A false certificate is only returned when the Clopper–Pearson bound overshoots the true
class probability: if `q ≤ P_A(x)`, the one-sided certified radius `σ Φ⁻¹ q` is valid. -/
theorem certifyFailure_subset (hC : Measurable C) (hα : α < 1) :
    certifyFailure σ C x A α N ⊆ {ω | classProb σ C A x < cpLower α N (hitCount σ C x A ω)} := by
  intro ω ⟨hhalf, hnot⟩
  by_contra hle
  set p := cpLower α N (hitCount σ C x A ω)
  have hp : p ∈ Ioo 0 1 := ⟨by linarith, cpLower_lt_one hα (hitCount_le σ C x A ω)⟩
  apply hnot
  rcases le_or_gt 0 σ with hσ | hσ
  · exact smoothCertified_of_lower_bound hσ hC hp (not_lt.1 hle)
  -- For `σ < 0` the radius is nonpositive, since `Φ⁻¹ p > 0` for `p > 1 / 2`.
  refine smoothCertified_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hσ.le ?_)
  refine ((Measure.lt_quantile_iff _ hp.1 hp.2).2 ?_).le
  rwa [cdf_gaussianReal_self 0 one_ne_zero]

/-- **The Monte Carlo certification guarantee.** For every level `α ≥ 0`, the procedure with
`N` independent standard Gaussian samples returns a false certificate with probability at most
`α`. -/
theorem measureReal_certifyFailure_le (hC : Measurable C) (σ : ℝ) (x : E) (A : ι) (N : ℕ)
    (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin N => stdGaussian E).real (certifyFailure σ C x A α N) ≤ α := by
  rcases le_or_gt 1 α with hα₁ | hα₁
  · exact measureReal_le_one.trans hα₁
  have hlaw := hasLaw_hitCount hC σ x A N
  calc _ ≤ (Measure.pi fun _ : Fin N => stdGaussian E).real
        {ω | classProb σ C A x < cpLower α N (hitCount σ C x A ω)} :=
        measureReal_mono (certifyFailure_subset hC hα₁)
    _ = Bin(N, ⟨classProb σ C A x, classProb_nonneg σ C A x, classProb_le_one σ C A x⟩).real
        {k | classProb σ C A x < cpLower α N k} := by
        rw [← hlaw.map_eq, map_measureReal_apply (measurable_hitCount hC) .of_discrete,
          preimage_ofPred_eq]
    _ ≤ α := binomial_real_lt_cpLower_le hα N _

/-- **The guarantee with a selection stage.** Let the class `A = s ω₀` be selected by a
measurable rule `s` from a first sample `ω₀` of size `N₀`, and certified from a second,
independent sample `ω` of size `N`. For every level `α ≥ 0`, the procedure returns a false
certificate with probability at most `α`. -/
theorem measureReal_prod_certifyFailure_le [Countable ι] (hC : Measurable C) (σ : ℝ) (x : E)
    {N₀ : ℕ} {s : (Fin N₀ → E) → ι} (hs : Measurable s) (N : ℕ) (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Fin N₀ => stdGaussian E).prod
        (Measure.pi fun _ : Fin N => stdGaussian E)).real
      {ω | ω.2 ∈ certifyFailure σ C x (s ω.1) α N} ≤ α := by
  set μ₀ := Measure.pi fun _ : Fin N₀ => stdGaussian E
  set μ := Measure.pi fun _ : Fin N => stdGaussian E
  set F := {ω : (Fin N₀ → E) × (Fin N → E) | ω.2 ∈ certifyFailure σ C x (s ω.1) α N}
  -- The event is the union over the selected class `a` of `{s = a} × certifyFailure a`.
  have hF : MeasurableSet F := by
    have : F = ⋃ a, (s ⁻¹' {a}) ×ˢ certifyFailure σ C x a α N := by
      ext ω
      simp [F]
    rw [this]
    exact .iUnion fun a =>
      (hs (measurableSet_singleton a)).prod (measurableSet_certifyFailure hC σ x a α N)
  -- Conditionally on `ω₀`, the bound for the fixed class `s ω₀` applies.
  have hle : ∀ a, μ (certifyFailure σ C x a α N) ≤ ENNReal.ofReal α := fun a =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hα).2
      (measureReal_certifyFailure_le hC σ x a N hα)
  refine ENNReal.toReal_le_of_le_ofReal hα ?_
  rw [Measure.prod_apply hF]
  calc ∫⁻ ω₀, μ (Prod.mk ω₀ ⁻¹' F) ∂μ₀ ≤ ∫⁻ _, ENNReal.ofReal α ∂μ₀ :=
        lintegral_mono fun ω₀ => hle (s ω₀)
    _ = ENNReal.ofReal α := by simp

/-! ### The selection sample must be independent -/

omit [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **Selecting the class from the estimation sample breaks the guarantee.** Suppose no class
is strictly the most probable at `x`. Read the class `A = C (x + σ • ω 0)` off the single
estimation sample `ω` itself. Then that sample is a hit, the Clopper–Pearson bound is `α`, and
for `α ∈ (1 / 2, 1)` the procedure returns the positive radius `σ Φ⁻¹ α`. No class is certified
at a positive radius, so every sample lies in the failure event. -/
theorem mem_certifyFailure_self (hσ : 0 < σ) (hα : α ∈ Ioo (1 / 2) 1)
    (hC : ∀ c, ∃ d ≠ c, classProb σ C c x ≤ classProb σ C d x) (ω : Fin 1 → E) :
    ω ∈ certifyFailure σ C x (C (x + σ • ω 0)) α 1 := by
  have hq : cpLower α 1 (hitCount σ C x (C (x + σ • ω 0)) ω) = α := by
    rw [le_antisymm (hitCount_le ..) (hitCount_self_pos σ C x ω 0),
      cpLower_self (by linarith [hα.1]) hα.2.le le_rfl]
    simp
  rw [mem_certifyFailure_iff, hq]
  refine ⟨hα.1, fun hcert => ?_⟩
  -- The radius `σ Φ⁻¹ α` is positive since `Φ 0 = 1 / 2 < α`.
  have hR : 0 < σ * (gaussianReal 0 1).quantile α := by
    refine mul_pos hσ ((Measure.lt_quantile_iff _ (by linarith [hα.1]) hα.2).2 ?_)
    rw [cdf_gaussianReal_self 0 one_ne_zero]
    exact hα.1
  obtain ⟨d, hd, hle⟩ := hC (C (x + σ • ω 0))
  exact (hcert.classProb_lt hR hd).not_ge hle

omit [BorelSpace E] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- **Selecting the class from the estimation sample breaks the guarantee.** If no class is
strictly the most probable at `x` and the class is read off the single estimation sample, the
procedure at a level `α ∈ (1 / 2, 1)` returns a false certificate with probability one, which
exceeds `α`. Compare `measureReal_prod_certifyFailure_le`, where the class is selected from an
independent sample. -/
theorem measureReal_certifyFailure_self_eq_one (hσ : 0 < σ) (hα : α ∈ Ioo (1 / 2) 1)
    (hC : ∀ c, ∃ d ≠ c, classProb σ C c x ≤ classProb σ C d x) :
    (Measure.pi fun _ : Fin 1 => stdGaussian E).real
      {ω | ω ∈ certifyFailure σ C x (C (x + σ • ω 0)) α 1} = 1 := by
  have h : {ω : Fin 1 → E | ω ∈ certifyFailure σ C x (C (x + σ • ω 0)) α 1} = univ :=
    eq_univ_of_forall (mem_certifyFailure_self hσ hα hC)
  rw [h, probReal_univ]

end TauCeti.Probability.RandomizedSmoothing
