/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
public import TauCeti.Probability.Distributions.Multinomial.Measurability
public import TauCeti.Probability.Distributions.Dirichlet.Measurability
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Dirichlet-multinomial distribution

The Dirichlet-multinomial law mixes multinomial cell probabilities against a Dirichlet law.
It describes count vectors whose probabilities share a random simplex parameter. The mixing
parameter is read through a measurable extension of the inverse simplex-weight embedding;
the resulting law is independent of the extension away from the simplex.

This file gives the construction, normalization, Gamma-ratio singleton masses and their form in
rising factorials, exact support,
zero-trial boundary, finite weighted Dirac sum, integration, and parameter measurability. It also
shows that the Dirichlet law weighted by the multinomial likelihood of a count vector `k` is the
Dirichlet law with concentrations `a i + k i`, scaled by the Dirichlet-multinomial mass of `{k}`
(`TauCeti.Probability.withDensity_multinomialMeasure_singleton_dirichletMeasure`). This is the
conjugacy of the Dirichlet prior to multinomial counts, in the unnormalized form of Bayes'
formula.
The construction and iterated integration follow the existing `betaBinomialMeasure` API.
The mass computation uses `integral_prod_pow_dirichletMeasure`.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Discrete Multivariate Distributions*, Wiley,
  1997, Chapter 40.
* A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data
  Analysis*, 3rd ed., CRC Press, 2013, §3.4, p. 69.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Dirichlet mixture of multinomial count laws with `n` trials and concentration vector `a`.
Nonpositive concentration parameters give zero measure. -/
def dirichletMultinomialMeasure (n : ℕ) (a : ι → ℝ) : Measure (ι → ℕ) :=
  (dirichletMeasure a).bind fun x ↦ multinomialMeasure n
    ((StdSimplex.single (Classical.arbitrary ι) : StdSimplex ℝ≥0 ι).extendWeights
      (fun i ↦ (x i).toNNReal))

private theorem measurable_dirichletMultinomialComponent (n : ℕ) :
    Measurable fun x : EuclideanSpace ℝ ι ↦ multinomialMeasure n
      ((StdSimplex.single (Classical.arbitrary ι) : StdSimplex ℝ≥0 ι).extendWeights
        (fun i ↦ (x i).toNNReal)) := by
  exact measurable_multinomialMeasure.comp (measurable_const.prodMk
    ((StdSimplex.measurable_extendWeights _).comp (by fun_prop)))

/-- A simplex parameter map whose weights agree almost surely with the Dirichlet vector gives almost
surely the same multinomial law as the canonical extension of the Dirichlet vector. -/
private theorem ae_dirichletMultinomialComponent_eq {a : ι → ℝ} (n : ℕ)
    (p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι)
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i) :
    ∀ᵐ x ∂dirichletMeasure a, multinomialMeasure n
      ((StdSimplex.single (Classical.arbitrary ι) : StdSimplex ℝ≥0 ι).extendWeights
        (fun i ↦ (x i).toNNReal)) = multinomialMeasure n (p x) := by
  filter_upwards [ae_extendWeights_dirichletMeasure (a := a)
    (StdSimplex.single (Classical.arbitrary ι)), hp] with x hx hpx
  congr 1
  apply StdSimplex.ext
  ext i
  exact (hx i).trans (hpx i).symm

/-- Any simplex parameter map whose weights agree almost surely with the Dirichlet
vector gives the same mixture. Thus choices away from the simplex do not affect the law. -/
theorem dirichletMultinomialMeasure_eq_bind {a : ι → ℝ} (n : ℕ)
    (p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι)
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i) :
    dirichletMultinomialMeasure n a =
      (dirichletMeasure a).bind (fun x ↦ multinomialMeasure n (p x)) := by
  rw [dirichletMultinomialMeasure]
  by_cases ha : ∀ i, 0 < a i
  · exact Measure.bind_congr_right (ae_dirichletMultinomialComponent_eq n p hp)
  · rw [dirichletMeasure_eq_zero_of_invalid (by simpa using ha)]
    simp

/-- Invalid concentration parameters give the zero Dirichlet-multinomial measure. -/
@[simp]
theorem dirichletMultinomialMeasure_eq_zero_of_invalid {a : ι → ℝ}
    (ha : ¬ ∀ i, 0 < a i) (n : ℕ) : dirichletMultinomialMeasure n a = 0 := by
  rw [dirichletMultinomialMeasure, dirichletMeasure_eq_zero_of_invalid (by simpa using ha)]
  simp

/-- Positive concentrations normalize the Dirichlet-multinomial law to a probability measure. -/
theorem isProbabilityMeasure_dirichletMultinomialMeasure {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) : IsProbabilityMeasure (dirichletMultinomialMeasure n a) := by
  let _ := isProbabilityMeasure_dirichletMeasure ha
  exact isProbabilityMeasure_bind (measurable_dirichletMultinomialComponent n).aemeasurable
    (.of_forall fun _ ↦ isProbabilityMeasure_multinomialMeasure n _)

/-- The classical Dirichlet-multinomial mass: a factorial coefficient times a ratio of
Dirichlet normalizers, and zero outside the count antidiagonal. -/
@[simp]
theorem dirichletMultinomialMeasure_real_singleton {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) (k : ι → ℕ) :
    (dirichletMultinomialMeasure n a).real {k} =
      if ∑ i, k i = n then
        ((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + n) *
            ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i))
      else 0 := by
  classical
  let p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι := fun x ↦
    (StdSimplex.single (Classical.arbitrary ι) : StdSimplex ℝ≥0 ι).extendWeights
      (fun i ↦ (x i).toNNReal)
  have hp := ae_extendWeights_dirichletMeasure (a := a)
    (StdSimplex.single (Classical.arbitrary ι))
  rw [dirichletMultinomialMeasure_eq_bind n p hp, measureReal_def,
    Measure.bind_apply (measurableSet_singleton k)
      (measurable_dirichletMultinomialComponent n).aemeasurable]
  have hm : AEMeasurable (fun x ↦ multinomialMeasure n (p x) {k}) (dirichletMeasure a) :=
    ((Measure.measurable_coe (measurableSet_singleton k)).comp
      (measurable_dirichletMultinomialComponent n)).aemeasurable
  have hfinite : ∀ᵐ x ∂dirichletMeasure a, multinomialMeasure n (p x) {k} < ∞ := by
    filter_upwards with x
    have := isProbabilityMeasure_multinomialMeasure n (p x)
    exact measure_lt_top _ _
  rw [← integral_toReal hm hfinite]
  simp_rw [← measureReal_def, multinomialMeasure_real_singleton]
  split_ifs with hk
  · have heq : (fun x ↦ ((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        ∏ i, ((p x).weights i : ℝ) ^ k i) =ᵐ[dirichletMeasure a]
        fun x ↦ ((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) * ∏ i, x i ^ k i := by
      filter_upwards [hp] with x hx
      simp only [p, hx]
    rw [integral_congr_ae heq, integral_const_mul,
      integral_prod_pow_dirichletMeasure ha]
    simp only [← Nat.cast_sum, hk]
  · simp

/-- The extended nonnegative singleton masses of a valid Dirichlet-multinomial law. -/
@[simp]
theorem dirichletMultinomialMeasure_singleton {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) (k : ι → ℕ) :
    dirichletMultinomialMeasure n a {k} =
      if ∑ i, k i = n then
        ENNReal.ofReal (((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + n) *
            ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)))
      else 0 := by
  let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  rw [← ofReal_measureReal (s := {k}), dirichletMultinomialMeasure_real_singleton ha]
  split_ifs <;> simp

/-- The Dirichlet-multinomial mass in rising factorials: on the count antidiagonal it is the
multinomial coefficient times `∏ i, (a i)⁽ᵏⁱ⁾ / (∑ i, a i)⁽ⁿ⁾`, with
`x⁽ᵐ⁾ = x (x + 1) ⋯ (x + m - 1)` (`ascPochhammer`), and it is `0` off it. -/
theorem dirichletMultinomialMeasure_real_singleton_eq_ascPochhammer {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) (k : ι → ℕ) :
    (dirichletMultinomialMeasure n a).real {k} =
      if ∑ i, k i = n then
        (Nat.multinomial Finset.univ k : ℝ) *
          ((∏ i, (ascPochhammer ℝ (k i)).eval (a i)) / (ascPochhammer ℝ n).eval (∑ i, a i))
      else 0 := by
  rw [dirichletMultinomialMeasure_real_singleton ha]
  split_ifs with hk
  · have hne {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -m := by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
    have hmult :
        (n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ) = Nat.multinomial Finset.univ k := by
      rw [div_eq_iff (by positivity), ← hk]
      exact_mod_cast (Nat.multinomial_spec Finset.univ k).symm.trans (mul_comm _ _)
    rw [hmult, ← inv_div, Real.Gamma_add_nat_div_Gamma_eq _ (hne hA),
      Fintype.prod_congr _ _ fun i ↦ Real.Gamma_add_nat_div_Gamma_eq _ (hne (ha i)), inv_mul_eq_div]
  · rfl

/-- A count vector has positive mass precisely when its total is the number of trials.
Positive Dirichlet concentrations make every count vector on this antidiagonal possible. -/
theorem dirichletMultinomialMeasure_singleton_ne_zero_iff {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) (k : ι → ℕ) :
    dirichletMultinomialMeasure n a {k} ≠ 0 ↔ ∑ i, k i = n := by
  classical
  rw [dirichletMultinomialMeasure_singleton ha]
  split_ifs with hk
  · have hsum : 0 < ∑ i, a i := Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty
    have hGammaProd : 0 < ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i) :=
      Finset.prod_pos fun i _ ↦ div_pos
        (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg _)))
        (Real.Gamma_pos_of_pos (ha i))
    have hpos : 0 < ((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
        (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + n) *
          ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i)) := by positivity
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, hk, iff_true]
    exact hpos
  · simp [hk]

/-- **Dirichlet prior times multinomial likelihood.** Weighting the Dirichlet law with
concentrations `a` by the multinomial likelihood `x ↦ multinomialMeasure n (p x) {k}` of a count
vector `k`, where the cell weights of `p x` agree almost surely with the coordinates of `x`, gives
the Dirichlet law with concentrations `a i + k i`, scaled by the Dirichlet-multinomial mass of
`{k}`. Off the count antidiagonal, and for nonpositive concentrations, both sides are zero. -/
theorem withDensity_multinomialMeasure_singleton_dirichletMeasure {a : ι → ℝ} (n : ℕ)
    (p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι)
    (hp : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i) (k : ι → ℕ) :
    (dirichletMeasure a).withDensity (fun x ↦ multinomialMeasure n (p x) {k}) =
      dirichletMultinomialMeasure n a {k} • dirichletMeasure (fun i ↦ a i + k i) := by
  by_cases ha : ∀ i, 0 < a i
  swap
  · rw [dirichletMeasure_eq_zero_of_invalid (by simpa using ha),
      dirichletMultinomialMeasure_eq_zero_of_invalid ha]
    simp
  rw [dirichletMultinomialMeasure_singleton ha]
  split_ifs with hk
  · have hcoeff : 0 ≤ (n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ) := by positivity
    have heq : (fun x ↦ multinomialMeasure n (p x) {k}) =ᵐ[dirichletMeasure a]
        ENNReal.ofReal ((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) •
          fun x ↦ ENNReal.ofReal (∏ i, x i ^ k i) := by
      filter_upwards [hp] with x hx
      have := isProbabilityMeasure_multinomialMeasure n (p x)
      rw [← ofReal_measureReal, multinomialMeasure_real_singleton, ite_eq_left hk,
        ENNReal.ofReal_mul hcoeff]
      simp only [hx, Pi.smul_apply, smul_eq_mul]
    rw [withDensity_congr_ae heq, withDensity_smul _ (by fun_prop),
      withDensity_prod_pow_dirichletMeasure ha, smul_smul, ← ENNReal.ofReal_mul hcoeff,
      ← Nat.cast_sum, hk]
  · simp [hk]

open Classical in
/-- A Dirichlet-multinomial law is a finite weighted sum of Dirac measures on the count
antidiagonal, with the classical Gamma-ratio weights. -/
theorem dirichletMultinomialMeasure_eq_sum_dirac {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) :
    dirichletMultinomialMeasure n a =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        ENNReal.ofReal (((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + n) *
            ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i))) • Measure.dirac k := by
  classical
  apply Measure.ext_of_singleton
  intro k
  simp [dirichletMultinomialMeasure_singleton ha, _root_.sum_apply,
    Pi.single_apply, mul_ite, Finset.mem_piAntidiag]

/-- With no trials, a valid Dirichlet-multinomial law is concentrated at the zero count vector. -/
@[simp]
theorem dirichletMultinomialMeasure_zero_trials {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletMultinomialMeasure 0 a = Measure.dirac 0 := by
  let _ := isProbabilityMeasure_dirichletMeasure ha
  rw [dirichletMultinomialMeasure]
  simp only [multinomialMeasure_zero]
  simp

/-- With one category, all trials fall in that category. -/
@[simp]
theorem dirichletMultinomialMeasure_eq_dirac_of_subsingleton [Subsingleton ι] {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (n : ℕ) :
    dirichletMultinomialMeasure n a = Measure.dirac (fun _ ↦ n) := by
  let i : ι := Classical.arbitrary ι
  apply Measure.ext_of_singleton
  intro k
  rw [dirichletMultinomialMeasure_singleton ha]
  simp only [Fintype.sum_subsingleton _ i, Fintype.prod_subsingleton _ i]
  by_cases hk : k i = n
  · have hkn : k = fun _ ↦ n := funext fun j ↦ (congrArg k (Subsingleton.elim j i)).trans hk
    subst k
    have hGamma := (Real.Gamma_pos_of_pos (ha i)).ne'
    have hGammaN := (Real.Gamma_pos_of_pos
      (add_pos_of_pos_of_nonneg (ha i) (Nat.cast_nonneg n))).ne'
    simp [hGamma, hGammaN, mul_div, Nat.factorial_ne_zero]
  · have hkn : k ≠ fun _ ↦ n := fun h ↦ hk (congrFun h i)
    simp [hk, Ne.symm hkn]

/-- Every observable of the native count vector is integrable: its law has finite support.
This includes invalid concentrations, where the law is zero. -/
theorem integrable_dirichletMultinomialMeasure {E : Type*} [SeminormedAddGroup E]
    (f : (ι → ℕ) → E) (n : ℕ) (a : ι → ℝ) :
    Integrable f (dirichletMultinomialMeasure n a) := by
  by_cases ha : ∀ i, 0 < a i
  · rw [dirichletMultinomialMeasure_eq_sum_dirac ha]
    exact integrable_finsetSum_measure.mpr fun k _ ↦
      (integrable_dirac (by simp)).smul_measure (by simp)
  · simp [dirichletMultinomialMeasure_eq_zero_of_invalid ha]

/-- Every observable of the Euclidean count vector is integrable, including at invalid
concentrations, where the measure is zero. -/
theorem integrable_map_multinomialToEuclidean_dirichletMultinomialMeasure
    {E : Type*} [SeminormedAddGroup E] (f : EuclideanSpace ℝ ι → E)
    (n : ℕ) (a : ι → ℝ) :
    Integrable f ((dirichletMultinomialMeasure n a).map multinomialToEuclidean) := by
  rw [measurableEmbedding_multinomialToEuclidean.integrable_map_iff]
  exact integrable_dirichletMultinomialMeasure _ n a

open Classical in
/-- Integrate a count observable by a finite sum of its values against the singleton masses.
For valid concentrations, the masses simplify to the Gamma-ratio formula; otherwise both
sides vanish. -/
theorem integral_dirichletMultinomialMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : (ι → ℕ) → E) {a : ι → ℝ}
    (n : ℕ) :
    ∫ k, f k ∂dirichletMultinomialMeasure n a =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (dirichletMultinomialMeasure n a).real {k} • f k := by
  classical
  by_cases ha : ∀ i, 0 < a i
  · conv_lhs => rw [dirichletMultinomialMeasure_eq_sum_dirac ha]
    rw [integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro k hk
      have hsum : ∑ i, k i = n := (Finset.mem_piAntidiag.mp hk).1
      simp only [integral_smul_measure, integral_dirac, measureReal_def,
        dirichletMultinomialMeasure_singleton ha, ite_eq_left hsum]
    · intro k _
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  · simp [dirichletMultinomialMeasure_eq_zero_of_invalid ha]

open Classical in
/-- Integrate any Euclidean count observable by a finite sum with Gamma-ratio weights. -/
theorem integral_map_multinomialToEuclidean_dirichletMultinomialMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) (g : EuclideanSpace ℝ ι → E) :
    ∫ x, g x ∂(dirichletMultinomialMeasure n a).map multinomialToEuclidean =
      ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (((n.factorial : ℝ) / ∏ i, ((k i).factorial : ℝ)) *
          (Real.Gamma (∑ i, a i) / Real.Gamma ((∑ i, a i) + n) *
            ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i))) •
          g (multinomialToEuclidean k) := by
  classical
  rw [measurableEmbedding_multinomialToEuclidean.integral_map,
    integral_dirichletMultinomialMeasure]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [dirichletMultinomialMeasure_real_singleton ha,
    ite_eq_left (Finset.mem_piAntidiag.mp hk).1]

/-- Integrate a count observable by first taking its multinomial expectation, then its
Dirichlet expectation. Any choice of simplex parameters with the correct
almost-sure weights may be used. -/
theorem integral_dirichletMultinomialMeasure_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ι → ℕ) → E) {a : ι → ℝ} (n : ℕ)
    (p : EuclideanSpace ℝ ι → StdSimplex ℝ≥0 ι)
    (hweights : ∀ᵐ x ∂dirichletMeasure a, ∀ i, ((p x).weights i : ℝ) = x i) :
    ∫ k, f k ∂dirichletMultinomialMeasure n a =
      ∫ x, ∫ k, f k ∂multinomialMeasure n (p x) ∂dirichletMeasure a := by
  have hf := integrable_dirichletMultinomialMeasure f n a
  rw [dirichletMultinomialMeasure_eq_bind n p hweights] at hf ⊢
  exact Measure.integral_bind
    ((measurable_dirichletMultinomialComponent n).aemeasurable.congr
      (ae_dirichletMultinomialComponent_eq n p hweights)) hf

/-- The Dirichlet-multinomial family is jointly measurable in the trial count and every
concentration coordinate, including invalid parameters. -/
@[fun_prop]
theorem measurable_dirichletMultinomialMeasure :
    Measurable fun q : ℕ × (ι → ℝ) ↦ dirichletMultinomialMeasure q.1 q.2 := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  simp only [dirichletMultinomialMeasure]
  exact (Measure.measurable_bind' (measurable_dirichletMultinomialComponent n)).comp
    measurable_dirichletMeasure

end TauCeti.Probability
