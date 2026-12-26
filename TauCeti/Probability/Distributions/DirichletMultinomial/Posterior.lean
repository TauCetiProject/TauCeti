/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic
import TauCeti.Probability.Kernel.Posterior

/-!
# The Dirichlet–multinomial conjugate update

With a Dirichlet prior `dirichletMeasure a` (`∀ i, 0 < a i`) on the standard simplex in
`EuclideanSpace ℝ ι` and a multinomial observation kernel `κ` of `n` trials whose cell weights
agree almost surely with the coordinates of the parameter vector, the posterior after observing
a count vector `k : ι → ℕ` with `∑ i, k i = n` is `dirichletMeasure (fun i ↦ a i + k i)`.

By `TauCeti.Probability.withDensity_multinomialMeasure_singleton_dirichletMeasure`, reweighting
`dirichletMeasure a` by the multinomial likelihood `x ↦ multinomialMeasure n (p x) {k}` yields
`dirichletMultinomialMeasure n a {k} • dirichletMeasure (fun i ↦ a i + k i)`. Every count vector
of total `n` has positive Dirichlet–multinomial mass
(`TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff`), so Bayes' formula at
an observation atom (`ProbabilityTheory.posterior_apply_eq_of_withDensity_eq_smul`) identifies
Mathlib's posterior kernel `κ†π` pointwise at every such `k`, rather than only almost everywhere.

Choices of the simplex-weight extension `p` and of the kernel `κ` away from the simplex have zero
prior mass and do not affect the marginal law, the posterior, or the posterior predictive law.
Combined with `TauCeti.Probability.dirichletMultinomialMeasure_eq_bind`, the update identifies
the posterior predictive law of a further `m` multinomial trials as
`dirichletMultinomialMeasure m (fun i ↦ a i + k i)` and yields sequential consistency, posterior
mixed moments, and the posterior coordinate mean `(a i + k i) / ((∑ j, a j) + n)`.

## Main results

* `TauCeti.Probability.comp_multinomial_dirichletMeasure`: the marginal law `κ ∘ₘ π` is
  `dirichletMultinomialMeasure n a`.
* `TauCeti.Probability.posterior_multinomial_dirichletMeasure`: pointwise Dirichlet–multinomial
  conjugacy `(κ†π) k = dirichletMeasure (fun i ↦ a i + k i)` for every `k` with `∑ i, k i = n`,
  valid for any almost-surely agreeing simplex map `p` and kernel `κ`.
* `TauCeti.Probability.posterior_multinomial_extendWeights_dirichletMeasure`: specialization to
  the simplex-weight extension `p₀.extendWeights fun i ↦ (x i).toNNReal`.
* `TauCeti.Probability.posterior_multinomial_dirichletMeasure_ae`: the corresponding almost-sure
  identity under the marginal law `κ ∘ₘ π`.
* `TauCeti.Probability.bind_posterior_multinomial_dirichletMeasure` and
  `TauCeti.Probability.comp_posterior_multinomial_dirichletMeasure`: the posterior predictive law
  of `m` further multinomial trials is `dirichletMultinomialMeasure m (fun i ↦ a i + k i)`.
* `TauCeti.Probability.posterior_multinomial_sequential_dirichletMeasure`: sequential updating
  by two count batches agrees with a single update by their sum.
* `TauCeti.Probability.integral_prod_pow_posterior_multinomial_dirichletMeasure` and
  `TauCeti.Probability.integral_eval_posterior_multinomial_dirichletMeasure`: posterior mixed
  moments and posterior coordinate means.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin,
  *Bayesian Data Analysis*, 3rd ed., CRC Press, 2013, Section 3.4, p. 69.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

section

variable {ι : Type*} [Fintype ι]

/-- Shifting positive Dirichlet concentrations by natural counts produces an absolutely continuous
Dirichlet law. -/
private theorem dirichletMeasure_add_absolutelyContinuous [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    dirichletMeasure (fun i ↦ a i + k i) ≪ dirichletMeasure a := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
  have hAk : 0 < (∑ i, a i) + ∑ i, (k i : ℝ) := by positivity
  have hprod : 0 < ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i) :=
    Finset.prod_pos fun i _ ↦ div_pos
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)))
      (Real.Gamma_pos_of_pos (ha i))
  set c : ℝ≥0∞ := ENNReal.ofReal
    (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + ∑ i, (k i : ℝ)) *
      ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i))
  have hc₀ : c ≠ 0 := by
    have := Real.Gamma_pos_of_pos hA
    have := Real.Gamma_pos_of_pos hAk
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have heq : dirichletMeasure (fun i ↦ a i + k i) =
      c⁻¹ • (dirichletMeasure a).withDensity (fun x ↦ ENNReal.ofReal (∏ i, x i ^ k i)) := by
    rw [withDensity_prod_pow_dirichletMeasure ha k, smul_smul,
      ENNReal.inv_mul_cancel hc₀ ENNReal.ofReal_ne_top, one_smul]
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [heq, smul_apply, withDensity_absolutelyContinuous _ _ hs, smul_zero]

/-- Coordinate mean of a valid Dirichlet law, evaluated from `integral_prod_pow_dirichletMeasure`
at the unit multi-index `Pi.single i 1`. -/
private theorem integral_eval_dirichletMeasure_of_pos {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (i : ι) :
    ∫ x, x i ∂dirichletMeasure a = a i / ∑ j, a j := by
  classical
  let _ : Nonempty ι := ⟨i⟩
  let e : ι → ℕ := Pi.single i 1
  have hA : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha j) Finset.univ_nonempty
  have hprod (x : EuclideanSpace ℝ ι) : ∏ j, x j ^ e j = x i := by
    rw [Finset.prod_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · simp
  have hsum : ∑ j, (e j : ℝ) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · simp
  have hGammaProd :
      ∏ j, Real.Gamma (a j + e j) / Real.Gamma (a j) = a i := by
    rw [Finset.prod_eq_single i]
    · simp [e, Real.Gamma_add_one (ha i).ne', (Real.Gamma_pos_of_pos (ha i)).ne']
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji, (Real.Gamma_pos_of_pos (ha j)).ne']
    · simp
  simpa only [hprod, hsum, hGammaProd, Real.Gamma_add_one hA.ne',
    div_mul_cancel_right₀ (Real.Gamma_pos_of_pos hA).ne', one_div, inv_mul_eq_div] using
    integral_prod_pow_dirichletMeasure ha e

/-- **Marginal law of a multinomial kernel under a Dirichlet prior.** Composing a kernel that
agrees almost surely with `x ↦ multinomialMeasure n (p x)` against `dirichletMeasure a`, where
the weights of `p x` agree almost surely with the coordinates of `x`, yields
`dirichletMultinomialMeasure n a`. For nonpositive concentrations both sides are zero. -/
theorem comp_multinomial_dirichletMeasure [Nonempty ι] {a : ι → ℝ} {n : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)}
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x)) :
    κ ∘ₘ π = dirichletMultinomialMeasure n a := by
  subst hπ
  rw [dirichletMultinomialMeasure_eq_bind n p hp]
  exact Measure.bind_congr_right hκ

/-- **Dirichlet–multinomial conjugacy.** Under the Dirichlet prior `dirichletMeasure a` with
positive concentrations `a` and a multinomial observation kernel `κ` of `n` trials whose cell
probabilities `p x` agree almost surely with the coordinates of `x`, the posterior after
observing counts `k` with `∑ i, k i = n` is `dirichletMeasure (fun i ↦ a i + k i)`.

The identity holds pointwise at every count vector of total `n`, since every such vector has
positive marginal mass. Choices of `p` and `κ` off the simplex do not affect the posterior. For
counts with `∑ i, k i ≠ n` the marginal mass is `0` and the posterior is not determined by the
joint law. -/
theorem posterior_multinomial_dirichletMeasure
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x))
    {k : ι → ℕ} (hk : ∑ i, k i = n) :
    (κ†π) k = dirichletMeasure (fun i ↦ a i + k i) := by
  let _ : Nonempty ι := (p 0).nonempty
  subst hπ
  have hak : ∀ i, 0 < a i + k i := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have _ : IsProbabilityMeasure (dirichletMeasure (fun i ↦ a i + k i)) :=
    isProbabilityMeasure_dirichletMeasure hak
  have hc : dirichletMultinomialMeasure n a {k} ≠ 0 :=
    (dirichletMultinomialMeasure_singleton_ne_zero_iff ha n k).2 hk
  refine posterior_apply_eq_of_withDensity_eq_smul hc ?_
  have hlik : (fun x ↦ κ x {k}) =ᵐ[dirichletMeasure a]
      fun x ↦ multinomialMeasure n (p x) {k} := by
    filter_upwards [hκ] with x hx
    rw [hx]
  rw [withDensity_congr_ae hlik]
  exact withDensity_multinomialMeasure_singleton_dirichletMeasure n p hp k

/-- **Dirichlet–multinomial conjugacy for the simplex-weight extension.** Specializes
`posterior_multinomial_dirichletMeasure` to a multinomial kernel reading `x : EuclideanSpace ℝ ι`
through `p₀.extendWeights fun i ↦ (x i).toNNReal`, for any fallback simplex point `p₀`. -/
theorem posterior_multinomial_extendWeights_dirichletMeasure
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ} {p₀ : StdSimplex ℝ≥0 ι}
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ x, κ x = multinomialMeasure n (p₀.extendWeights fun i ↦ (x i).toNNReal))
    {k : ι → ℕ} (hk : ∑ i, k i = n) :
    (κ†π) k = dirichletMeasure (fun i ↦ a i + k i) :=
  posterior_multinomial_dirichletMeasure ha (ae_extendWeights_dirichletMeasure p₀) hπ
    (.of_forall hκ) hk

/-- **Almost-sure Dirichlet–multinomial conjugacy.** For `(κ ∘ₘ π)`-almost every count vector `k`,
the total count is `n` and the posterior is `dirichletMeasure (fun i ↦ a i + k i)`. -/
theorem posterior_multinomial_dirichletMeasure_ae
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x)) :
    ∀ᵐ k ∂(κ ∘ₘ π), (κ†π) k = dirichletMeasure (fun i ↦ a i + k i) := by
  classical
  let _ : Nonempty ι := (p 0).nonempty
  have hsum : ∀ᵐ k ∂dirichletMultinomialMeasure n a, ∑ i, k i = n := by
    rw [ae_iff, dirichletMultinomialMeasure_eq_sum_dirac ha n]
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : ∑ i, k i = n := (Finset.mem_piAntidiag.mp hk).left
    simp [hk']
  rw [comp_multinomial_dirichletMeasure hp hπ hκ]
  filter_upwards [hsum] with k hk
  exact posterior_multinomial_dirichletMeasure ha hp hπ hκ hk

/-- **Dirichlet–multinomial posterior predictive law (`Measure.bind` form).** After observing
multinomial counts `k` of total `n` under a `dirichletMeasure a` prior, drawing `m` further
multinomial trials with cell probabilities from the posterior `(κ†π) k` yields
`dirichletMultinomialMeasure m (fun i ↦ a i + k i)`. -/
theorem bind_posterior_multinomial_dirichletMeasure [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ} (m : ℕ)
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x))
    {k : ι → ℕ} (hk : ∑ i, k i = n) :
    ((κ†π) k).bind (fun x ↦ multinomialMeasure m (p x)) =
      dirichletMultinomialMeasure m (fun i ↦ a i + k i) := by
  rw [posterior_multinomial_dirichletMeasure ha hp hπ hκ hk]
  exact (dirichletMultinomialMeasure_eq_bind m p
    ((dirichletMeasure_add_absolutelyContinuous ha k).ae_le hp)).symm

/-- **Dirichlet–multinomial posterior predictive law (kernel composition form).** Composing a
further `m`-trial multinomial kernel `κ'` with the posterior `(κ†π) k` yields
`dirichletMultinomialMeasure m (fun i ↦ a i + k i)`. -/
theorem comp_posterior_multinomial_dirichletMeasure [Nonempty ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n m : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ κ' : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x))
    (hκ' : ∀ᵐ x ∂π, κ' x = multinomialMeasure m (p x))
    {k : ι → ℕ} (hk : ∑ i, k i = n) :
    κ' ∘ₘ (κ†π) k = dirichletMultinomialMeasure m (fun i ↦ a i + k i) := by
  have hac : dirichletMeasure (fun i ↦ a i + k i) ≪ dirichletMeasure a :=
    dirichletMeasure_add_absolutelyContinuous ha k
  exact comp_multinomial_dirichletMeasure (hac.ae_le hp)
    (posterior_multinomial_dirichletMeasure ha hp hπ hκ hk)
    (by rw [posterior_multinomial_dirichletMeasure ha hp hπ hκ hk]; exact hac.ae_le (hπ ▸ hκ'))

/-- **Sequential Dirichlet–multinomial updating.** Updating `dirichletMeasure a` by counts `k₁`
of total `n₁` and then updating the resulting posterior by further counts `k₂` of total `n₂`
produces `dirichletMeasure (fun i ↦ a i + (k₁ i + k₂ i))`, matching a single update by the
combined counts `k₁ + k₂`. -/
theorem posterior_multinomial_sequential_dirichletMeasure
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n₁ n₂ : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ₁ κ₂ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ₁] [IsFiniteKernel κ₂]
    (hκ₁ : ∀ᵐ x ∂π, κ₁ x = multinomialMeasure n₁ (p x))
    (hκ₂ : ∀ᵐ x ∂π, κ₂ x = multinomialMeasure n₂ (p x))
    {k₁ k₂ : ι → ℕ} (hk₁ : ∑ i, k₁ i = n₁) (hk₂ : ∑ i, k₂ i = n₂) :
    (κ₂†((κ₁†π) k₁)) k₂ = dirichletMeasure (fun i ↦ a i + ((k₁ i + k₂ i : ℕ) : ℝ)) := by
  let _ : Nonempty ι := (p 0).nonempty
  have hpost₁ : (κ₁†π) k₁ = dirichletMeasure (fun i ↦ a i + k₁ i) :=
    posterior_multinomial_dirichletMeasure ha hp hπ hκ₁ hk₁
  have ha₁ : ∀ i, 0 < a i + k₁ i := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have hac : dirichletMeasure (fun i ↦ a i + k₁ i) ≪ dirichletMeasure a :=
    dirichletMeasure_add_absolutelyContinuous ha k₁
  have hκ₂' : ∀ᵐ x ∂(κ₁†π) k₁, κ₂ x = multinomialMeasure n₂ (p x) := by
    rw [hpost₁]
    exact hac.ae_le (hπ ▸ hκ₂)
  rw [posterior_multinomial_dirichletMeasure ha₁ (hac.ae_le hp) hpost₁ hκ₂' hk₂]
  congr 1
  ext i
  push_cast
  ring

/-- **Posterior mixed moments.** Under the Dirichlet–multinomial posterior after counts `k` of
total `n`, the mixed moment `∫ x, ∏ i, x i ^ j i ∂(κ†π) k` equals the Gamma-ratio mixed moment
of `dirichletMeasure (fun i ↦ a i + k i)`. -/
theorem integral_prod_pow_posterior_multinomial_dirichletMeasure
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x))
    {k : ι → ℕ} (hk : ∑ i, k i = n) (j : ι → ℕ) :
    ∫ x, (∏ i, x i ^ j i) ∂(κ†π) k =
      Real.Gamma ((∑ i, a i) + n) / Real.Gamma ((∑ i, a i) + n + ∑ i, (j i : ℝ)) *
        ∏ i, Real.Gamma (a i + k i + j i) / Real.Gamma (a i + k i) := by
  have hak : ∀ i, 0 < a i + k i := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have hsum : ∑ i, (a i + k i) = (∑ i, a i) + n := by
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, hk]
  rw [posterior_multinomial_dirichletMeasure ha hp hπ hκ hk,
    integral_prod_pow_dirichletMeasure hak j, hsum]

/-- **Posterior coordinate mean.** Under the Dirichlet–multinomial posterior after counts `k` of
total `n`, the posterior expectation of cell probability `x i` is
`(a i + k i) / ((∑ j, a j) + n)`. -/
theorem integral_eval_posterior_multinomial_dirichletMeasure
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {n : ℕ}
    {p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι}
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i)
    {π : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure π] (hπ : π = dirichletMeasure a)
    {κ : Kernel (EuclideanSpace ℝ ι) (ι → ℕ)} [IsFiniteKernel κ]
    (hκ : ∀ᵐ x ∂π, κ x = multinomialMeasure n (p x))
    {k : ι → ℕ} (hk : ∑ i, k i = n) (i : ι) :
    ∫ x, x i ∂(κ†π) k = (a i + k i) / ((∑ j, a j) + n) := by
  classical
  have hak : ∀ j, 0 < a j + k j := fun j ↦ add_pos_of_pos_of_nonneg (ha j) (Nat.cast_nonneg _)
  have hsum : ∑ j, (a j + k j) = (∑ j, a j) + n := by
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, hk]
  rw [posterior_multinomial_dirichletMeasure ha hp hπ hκ hk,
    integral_eval_dirichletMeasure_of_pos hak i, hsum]

end

/-! ### Sharpness examples -/

/-- Necessity of positivity `∀ i, 0 < a i`: with `a = ![0, 1]` and `k = ![0, 1]`, the prior
`dirichletMeasure a` and the putative posterior `dirichletMeasure (fun i ↦ a i + k i)` are both
zero, whereas `(κ†π) k` is a probability measure. -/
example :
    let a : Fin 2 → ℝ := ![0, 1]
    let p : EuclideanSpace ℝ (Fin 2) → StdSimplex ℝ≥0 (Fin 2) := fun x ↦
      (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ≥0 (Fin 2)).extendWeights
        (fun i ↦ (x i).toNNReal)
    let κ : Kernel (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℕ) :=
      ⟨fun x ↦ multinomialMeasure 1 (p x),
        measurable_multinomialMeasure.comp
          (measurable_const.prodMk ((StdSimplex.measurable_extendWeights _).comp (by fun_prop)))⟩
    have _ : IsMarkovKernel κ := ⟨fun x ↦ isProbabilityMeasure_multinomialMeasure 1 (p x)⟩
    let k : Fin 2 → ℕ := ![0, 1]
    (∑ i, k i = 1) ∧ (κ†(dirichletMeasure a)) k ≠ dirichletMeasure (fun i ↦ a i + k i) := by
  intro a p κ _ k
  refine ⟨by decide, fun h ↦ ?_⟩
  have hzero : dirichletMeasure (fun i ↦ a i + k i) = 0 := by
    refine dirichletMeasure_eq_zero_of_invalid fun hpos ↦ ?_
    have h0 := hpos.right 0
    simp [a, k] at h0
  have huniv := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ) h
  simp [hzero] at huniv

/-- Necessity of the total-count condition `∑ i, k i = n`: at `n = 0` and `k = ![1, 0]` the
marginal mass is `0`, so the disintegration equation `(κ ∘ₘ π) ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap`
admits a Markov kernel `η` with `η k = Measure.dirac 0 ≠ dirichletMeasure (fun i ↦ a i + k i)`. -/
example :
    let a : Fin 2 → ℝ := ![1, 1]
    let p : EuclideanSpace ℝ (Fin 2) → StdSimplex ℝ≥0 (Fin 2) := fun x ↦
      (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ≥0 (Fin 2)).extendWeights
        (fun i ↦ (x i).toNNReal)
    let κ : Kernel (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℕ) := Kernel.const _ (Measure.dirac 0)
    let η : Kernel (Fin 2 → ℕ) (EuclideanSpace ℝ (Fin 2)) :=
      ⟨fun j ↦ if j = 0 then dirichletMeasure a else Measure.dirac 0, .of_discrete⟩
    let k : Fin 2 → ℕ := ![1, 0]
    (∀ x, κ x = multinomialMeasure 0 (p x)) ∧ (κ ∘ₘ dirichletMeasure a) {k} = 0 ∧
      (κ ∘ₘ dirichletMeasure a) ⊗ₘ η = (dirichletMeasure a ⊗ₘ κ).map Prod.swap ∧
      η k ≠ dirichletMeasure (fun i ↦ a i + k i) := by
  intro a p κ η k
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  have _ : IsMarkovKernel η := ⟨fun j ↦ by
    dsimp [η]; split_ifs
    · exact isProbabilityMeasure_dirichletMeasure ha
    · infer_instance⟩
  have hcomp : κ ∘ₘ dirichletMeasure a = Measure.dirac 0 := by simp [κ]
  have hk0 : k ≠ 0 := fun h ↦ by simpa [k] using congrFun h 0
  refine ⟨fun x ↦ (multinomialMeasure_zero (p x)).symm,
    by rw [hcomp, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [hk0], ?_, ?_⟩
  · rw [hcomp, Measure.compProd_const, Measure.prod_swap]
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_dirac, Measure.prod_apply hs, lintegral_dirac]
    simp [η]
  · intro heq
    have hdirac : η k {0} = 1 := by simp [η, hk0]
    have hne : ∀ᵐ x ∂dirichletMeasure (fun i ↦ a i + k i), x ≠ 0 := by
      filter_upwards [ae_pos_dirichletMeasure (a := fun i ↦ a i + k i)] with x hx h0
      have h0' := hx 0
      simp [h0] at h0'
    rw [heq, show dirichletMeasure (fun i ↦ a i + k i) {0} = 0 by simpa [ae_iff] using hne]
      at hdirac
    exact zero_ne_one hdirac

/-- Necessity of almost-sure weight agreement `hp`: taking a constant simplex map
`p _ = StdSimplex.single 0` yields a constant multinomial kernel whose posterior at `k = ![1, 0]`
remains the prior `dirichletMeasure ![1, 1]` rather than `dirichletMeasure ![2, 1]`. -/
example :
    let a : Fin 2 → ℝ := ![1, 1]
    let κ : Kernel (EuclideanSpace ℝ (Fin 2)) (Fin 2 → ℕ) :=
      Kernel.const _ (multinomialMeasure 1 (StdSimplex.single (0 : Fin 2)))
    let k : Fin 2 → ℕ := ![1, 0]
    (∑ i, k i = 1) ∧ (κ†(dirichletMeasure a)) k ≠ dirichletMeasure (fun i ↦ a i + k i) := by
  intro a κ k
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hak : ∀ i, 0 < a i + k i := fun i ↦ add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)
  have _ : IsProbabilityMeasure (dirichletMeasure a) := isProbabilityMeasure_dirichletMeasure ha
  have hκk : ∀ x, κ x {k} = 1 := by
    intro x
    have _ : IsProbabilityMeasure (multinomialMeasure 1 (StdSimplex.single (0 : Fin 2))) :=
      isProbabilityMeasure_multinomialMeasure 1 _
    rw [← ofReal_measureReal]
    simp [κ, k, multinomialMeasure_real_singleton, Fin.sum_univ_two, Fin.prod_univ_two]
  have hpost : (κ†(dirichletMeasure a)) k = dirichletMeasure a := by
    refine posterior_apply_eq_of_withDensity_eq_smul (c := 1) one_ne_zero ?_
    simp [hκk]
  refine ⟨by decide, fun h ↦ ?_⟩
  rw [hpost] at h
  have hint := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∫ x, x 0 ∂μ) h
  rw [integral_eval_dirichletMeasure_of_pos ha 0,
    integral_eval_dirichletMeasure_of_pos hak 0] at hint
  simp [a, k, Fin.sum_univ_two] at hint
  norm_num at hint

end TauCeti.Probability
