/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.CenteredBound
import TauCeti.InformationTheory.Hellinger.Pi
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The Hellinger affinity of Gaussian laws

For means `a, b ∈ ℝ` and variances `v, w ≥ 0`, not both `0`, the Hellinger affinity (the
Bhattacharyya coefficient) of `N(a, v)` and `N(b, w)` is
`√(2√(vw)/(v + w)) · exp(-(a - b)²/(4(v + w)))`. For equal means it is `√(2√(vw)/(v + w))`, which
depends only on the ratio `w/v`; for equal variances `v = w ≠ 0` it is `exp(-(a - b)²/(8v))`.

When both variances are positive, the affinity is `∫ √(φ_{a,v} φ_{b,w}) dx` for the Lebesgue
densities, and the integrand is a multiple of a Gaussian density
(`TauCeti.Probability.sqrt_gaussianPDFReal_mul_gaussianPDFReal`). When exactly one variance is
`0`, one law is a Dirac mass and the other has no atoms, so the laws are mutually singular and
the affinity and the formula both vanish. When both variances are `0` the formula fails at equal
means: the affinity of a Dirac mass with itself is `1`.

Through `TauCeti.sqHellinger`, these values give the squared Hellinger distances between the
factors of two product laws of independent Gaussian coordinates, whose summability decides, by
Kakutani's dichotomy, whether the product laws are equivalent or mutually singular.

The Gaussian sequence laws `⊗ⱼ N(θⱼ, v)` and `⊗ⱼ N(θ'ⱼ, v)` with `θ - θ'` finitely supported
have the same factors off the support, so their affinity is the finite product of the coordinate
affinities over the support (`TauCeti.hellingerAffinity_infinitePi`), which is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8v))`.

## Main results

* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal`: the Hellinger affinity of `N(a, v)` and
  `N(b, w)`.
* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal_same_mean`,
  `TauCeti.hellingerAffinity_gaussianReal_gaussianReal_le_sqrt`: its value for equal means, which is
  an upper bound for all means.
* `TauCeti.hellingerAffinity_gaussianReal`, `TauCeti.sqHellinger_gaussianReal`: the affinity and
  the squared Hellinger distance of two normal laws of a common nonzero variance.
* `TauCeti.variance_le_mul_of_le_hellingerAffinity_gaussianReal`,
  `TauCeti.sq_sub_le_mul_of_le_hellingerAffinity_gaussianReal`: a positive lower bound for the
  affinity of `N(a, v)` and `N(b, w)` bounds `v` by a multiple of `w`, and `(a - b)²` by a multiple
  of `v + w`.
* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal_le_exp`,
  `TauCeti.sqHellinger_gaussianReal_gaussianReal_le`: comparison of `N(a, v)` with `N(b, w)`, by the
  deviation of the variances and of the means from each other.
* `TauCeti.summable_sqHellinger_gaussianReal_gaussianReal`: the squared Hellinger distances of
  `N(aᵢ, vᵢ)` and `N(bᵢ, wᵢ)` are summable when `∑ (aᵢ - bᵢ)² / vᵢ` and `∑ (wᵢ / vᵢ - 1)²` converge.
* `TauCeti.hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero`,
  `TauCeti.hellingerAffinity_infinitePi_gaussianReal`: the affinity of two Gaussian sequence
  laws whose means differ in finitely many coordinates.

## References

* T. Kailath, *The divergence and Bhattacharyya distance measures in signal selection*, IEEE
  Transactions on Communication Technology 15 (1967), 52–60.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Definition 2.3,
  p. 83 (the Hellinger distance).

The equal-variance computation is adapted from B. Braams, `lean-MSBT`
(<https://github.com/bjbraams/lean-MSBT>), file
`MSBT/DecisionEstimationCoefficient/Divergence.lean` (`gaussianPDFReal_sqrt_mul`,
`hellingerAffinity_gaussianReal`, `sqHellinger_gaussianReal`, there for unit variance).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- The **Hellinger affinity of two Gaussian laws** on `ℝ`: for variances `v` and `w`, not both
`0`, the affinity of `N(a, v)` and `N(b, w)` is `√(2√(vw)/(v + w)) · exp(-(a - b)²/(4(v + w)))`.
For `v = w = 0` and `a = b` the affinity is `1` and the formula gives `0`. -/
theorem hellingerAffinity_gaussianReal_gaussianReal (a b : ℝ) {v w : ℝ≥0} (h : v ≠ 0 ∨ w ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b w) =
      √(2 * √((v : ℝ) * w) / (v + w)) * Real.exp (-(a - b) ^ 2 / (4 * (v + w))) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have := nullSingletonClass_gaussianReal (μ := b) (h.resolve_left (not_not.2 rfl))
    rw [gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2 (mutuallySingular_dirac _ _)]
    simp
  rcases eq_or_ne w 0 with rfl | hw
  · have := nullSingletonClass_gaussianReal (μ := a) hv
    rw [gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2
      (mutuallySingular_dirac _ _).symm]
    simp
  rw [hellingerAffinity_eq_integral (gaussianReal_absolutelyContinuous a hv)
      (gaussianReal_absolutelyContinuous b hw),
    integral_congr_ae (g := fun x ↦ √(2 * √((v : ℝ) * w) / (v + w)) *
      Real.exp (-(a - b) ^ 2 / (4 * (v + w))) *
        gaussianPDFReal ((w * a + v * b) / (v + w)) (2 * v * w / (v + w)) x),
    integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]
  filter_upwards [rnDeriv_gaussianReal a v, rnDeriv_gaussianReal b w] with x ha hb
  rw [ha, hb, toReal_gaussianPDF, toReal_gaussianPDF,
    Probability.sqrt_gaussianPDFReal_mul_gaussianPDFReal]

/-- The Hellinger affinity of two Gaussian laws on `ℝ` with a common mean and variances `v` and
`w`, not both `0`, is `√(2√(vw)/(v + w))`. -/
theorem hellingerAffinity_gaussianReal_gaussianReal_same_mean (a : ℝ) {v w : ℝ≥0}
    (h : v ≠ 0 ∨ w ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal a w) = √(2 * √((v : ℝ) * w) / (v + w)) := by
  simp [hellingerAffinity_gaussianReal_gaussianReal a a h]

/-- The Hellinger affinity of `N(a, v)` and `N(b, w)`, with `v` and `w` not both `0`, is at most
its value `√(2√(vw)/(v + w))` for equal means. -/
theorem hellingerAffinity_gaussianReal_gaussianReal_le_sqrt (a b : ℝ) {v w : ℝ≥0}
    (h : v ≠ 0 ∨ w ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b w) ≤ √(2 * √((v : ℝ) * w) / (v + w)) := by
  rw [hellingerAffinity_gaussianReal_gaussianReal a b h]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

/-- The Hellinger affinity of the normal laws `N(a, v)` and `N(b, v)` with `v ≠ 0` is
`exp (-(a - b)² / (8v))`. (For `v = 0` and `a ≠ b` the laws are distinct Dirac masses, of
affinity `0`.) -/
theorem hellingerAffinity_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b v) =
      Real.exp (-(a - b) ^ 2 / (8 * v)) := by
  rw [hellingerAffinity_gaussianReal_gaussianReal a b (Or.inl hv),
    Real.sqrt_mul_self v.coe_nonneg, ← two_mul, div_self (by positivity), Real.sqrt_one,
    one_mul]
  ring_nf

/-- The squared Hellinger distance of the normal laws `N(a, v)` and `N(b, v)` with `v ≠ 0` is
`2 (1 - exp (-(a - b)² / (8v)))`. -/
theorem sqHellinger_gaussianReal (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    sqHellinger (gaussianReal a v) (gaussianReal b v) =
      2 * (1 - Real.exp (-(a - b) ^ 2 / (8 * v))) := by
  rw [sqHellinger_def, hellingerAffinity_gaussianReal a b hv]

/-- A positive lower bound `α` for the Hellinger affinity of `N(a, v)` and `N(b, w)` bounds the
variance `v` by a multiple of the variance `w`: `v ≤ (4 / α⁴) w`. -/
theorem variance_le_mul_of_le_hellingerAffinity_gaussianReal {α : ℝ} (hα : 0 < α) {a b : ℝ}
    {v w : ℝ≥0} (h : α ≤ hellingerAffinity (gaussianReal a v) (gaussianReal b w)) :
    (v : ℝ) ≤ 4 / α ^ 4 * w := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [NNReal.coe_zero]
    positivity
  have hv' : 0 < (v : ℝ) := by positivity
  have h1 := (Real.le_sqrt' hα).1
    (h.trans (hellingerAffinity_gaussianReal_gaussianReal_le_sqrt a b (.inl hv)))
  rw [le_div_iff₀ (by positivity)] at h1
  -- Squaring `α² (v + w) ≤ 2 √(v w)` gives `α⁴ v² ≤ 4 v w`.
  have h2 : (α ^ 2 * v) ^ 2 ≤ 4 * ((v : ℝ) * w) := by
    calc (α ^ 2 * (v : ℝ)) ^ 2 ≤ (2 * √((v : ℝ) * w)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h1) 2
          gcongr
          exact le_add_of_nonneg_right w.coe_nonneg
      _ = 4 * ((v : ℝ) * w) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hv'
  linarith [show (v : ℝ) * (v * α ^ 4) = (α ^ 2 * v) ^ 2 by ring]

/-- A positive lower bound `α` for the Hellinger affinity of `N(a, v)` and `N(b, w)` bounds the
squared difference of the means by a multiple of the sum of the variances:
`(a - b)² ≤ -4 log α (v + w)`. -/
theorem sq_sub_le_mul_of_le_hellingerAffinity_gaussianReal {α : ℝ} (hα : 0 < α) {a b : ℝ}
    {v w : ℝ≥0} (h : α ≤ hellingerAffinity (gaussianReal a v) (gaussianReal b w)) :
    (a - b) ^ 2 ≤ -Real.log α * (4 * (v + w)) := by
  by_cases hvw : v ≠ 0 ∨ w ≠ 0
  · have hpos : 0 < (v : ℝ) + w := by
      rcases hvw with hv | hw <;> positivity
    -- The variance factor is the affinity of `N(a, v)` and `N(a, w)`, so it is at most `1`.
    rw [hellingerAffinity_gaussianReal_gaussianReal a b hvw,
      ← hellingerAffinity_gaussianReal_gaussianReal_same_mean a hvw] at h
    have h1 := (Real.log_le_iff_le_exp hα).2
      (h.trans (mul_le_of_le_one_left (Real.exp_pos _).le (hellingerAffinity_le_one _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ w = 0 := by simpa [not_or] using hvw
    -- Two point masses with positive affinity are equal.
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [gaussianReal_zero_var, gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2] at h
      · exact absurd h hα.not_ge
      · rw [mutuallySingular_dirac_iff, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa using hab.symm)]

/-- The Hellinger affinity of `N(a, v)` and `N(b, w)` is at most
`exp (-(w - v)² / (4 (v + w)²))`, whatever the means. -/
theorem hellingerAffinity_gaussianReal_gaussianReal_le_exp (a b : ℝ) (v w : ℝ≥0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b w) ≤
      Real.exp (-((w : ℝ) - v) ^ 2 / (4 * (v + w) ^ 2)) := by
  by_cases hvw : v ≠ 0 ∨ w ≠ 0
  swap
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ w = 0 := by simpa [not_or] using hvw
    simpa using hellingerAffinity_le_one (gaussianReal a 0) (gaussianReal b 0)
  refine (hellingerAffinity_gaussianReal_gaussianReal_le_sqrt a b hvw).trans ?_
  have hpos : 0 < (v : ℝ) + w := by
    rcases hvw with hv | hw <;> positivity
  -- The variance factor is `√(2 √(ε (1 - ε)))` for `ε = v / (v + w)`.
  have h : 2 * √((v : ℝ) * w) / (v + w) = 2 * √(v / (v + w) * (1 - v / (v + w))) := by
    rw [show (v : ℝ) / (v + w) * (1 - v / (v + w)) = v * w / (v + w) ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hpos.le, mul_div_assoc]
  rw [h, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine (Real.two_mul_sqrt_mul_one_sub_le_exp _).trans_eq (congrArg Real.exp ?_)
  push_cast
  field_simp
  ring

/-- The squared Hellinger distance of `N(a, v)` and `N(b, w)` is at most
`2 (w / v - 1)² + (a - b)² / (2 v)`. (For `v = 0` the right side is `2` by the convention
`x / 0 = 0`, which bounds every squared Hellinger distance.) -/
theorem sqHellinger_gaussianReal_gaussianReal_le (a b : ℝ) (v w : ℝ≥0) :
    sqHellinger (gaussianReal a v) (gaussianReal b w) ≤
      2 * ((w : ℝ) / v - 1) ^ 2 + (a - b) ^ 2 / (2 * v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using sqHellinger_le_two (gaussianReal a 0) (gaussianReal b w)
  have hv' : 0 < (v : ℝ) := by positivity
  rw [sqHellinger_def, hellingerAffinity_gaussianReal_gaussianReal a b (.inl hv)]
  -- Write `w = s² v`, so that the variance factor is `√(2 s / (1 + s²))`.
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = w / v :=
    ⟨√(w / v), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hw : (w : ℝ) = s ^ 2 * v := by rw [hsw, div_mul_cancel₀ _ hv'.ne']
  have h : 0 < 1 + s ^ 2 := by positivity
  have hfac : 2 * √((v : ℝ) * w) / (v + w) = 2 * s / (1 + s ^ 2) := by
    rw [hw, show (v : ℝ) * (s ^ 2 * v) = (s * v) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  rw [← hsw, hfac]
  -- Both factors lie in `[0, 1]`, and each is at least `1` minus its contribution to the bound.
  set u := 2 * s / (1 + s ^ 2)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h).2 (by nlinarith [sq_nonneg (s - 1)])
  have hu : 1 - (s ^ 2 - 1) ^ 2 ≤ u := by
    rw [le_div_iff₀ h]
    have h1 : 1 ≤ (s + 1) ^ 2 * (1 + s ^ 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by nlinarith)
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) (sub_nonneg.2 h1)]
  have hsu : u ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsu1 : √u ≤ 1 := Real.sqrt_le_one.2 hu1
  have he : 1 - (a - b) ^ 2 / (4 * v) ≤ Real.exp (-(a - b) ^ 2 / (4 * (v + w))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : (a - b) ^ 2 / (4 * ((v : ℝ) + w)) ≤ (a - b) ^ 2 / (4 * v) := by
      gcongr
      exact le_add_of_nonneg_right w.coe_nonneg
    rw [neg_div]
    linarith
  have he1 : Real.exp (-(a - b) ^ 2 / (4 * (v + w))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (by positivity)
  have hab : (a - b) ^ 2 / (2 * v) = 2 * ((a - b) ^ 2 / (4 * v)) := by ring
  rw [hab]
  nlinarith [mul_nonneg (sub_nonneg.2 hsu1) (sub_nonneg.2 he1)]

/-- If `∑ (aᵢ - bᵢ)² / vᵢ` and `∑ (wᵢ / vᵢ - 1)²` converge, then the squared Hellinger distances of
`N(aᵢ, vᵢ)` and `N(bᵢ, wᵢ)` are summable. -/
theorem summable_sqHellinger_gaussianReal_gaussianReal {ι : Type*} {a b : ι → ℝ} {v w : ι → ℝ≥0}
    (hab : Summable fun i ↦ (a i - b i) ^ 2 / v i)
    (hw : Summable fun i ↦ ((w i : ℝ) / v i - 1) ^ 2) :
    Summable fun i ↦ sqHellinger (gaussianReal (a i) (v i)) (gaussianReal (b i) (w i)) :=
  .of_nonneg_of_le (fun _ ↦ sqHellinger_nonneg _ _)
    (fun i ↦ (sqHellinger_gaussianReal_gaussianReal_le (a i) (b i) (v i) (w i)).trans_eq
      (by rw [mul_comm 2 (v i : ℝ), ← div_div]))
    ((hw.mul_left 2).add (hab.div_const 2))

/-- For a nonzero variance `v`, the Hellinger affinity of two Gaussian sequence laws
`⊗ⱼ N(θⱼ, v)` and `⊗ⱼ N(θ'ⱼ, v)` whose means differ in finitely many coordinates is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8v))`. -/
theorem hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero {ι : Type*} (θ θ' : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (hθ : (Function.support (θ - θ')).Finite) :
    hellingerAffinity (Measure.infinitePi fun j ↦ gaussianReal (θ j) v)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) v) =
      Real.exp (-(∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (8 * v)) := by
  rw [hellingerAffinity_infinitePi _ _ hθ.toFinset fun j hj ↦ ?_]
  · simp_rw [hellingerAffinity_gaussianReal _ _ hv]
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, Pi.sub_apply, ne_eq,
      not_not, sub_eq_zero] at hj
    rw [hj]

/-- For `ε ≠ 0`, the Hellinger affinity of two Gaussian sequence laws `⊗ⱼ N(θⱼ, ε²)` and
`⊗ⱼ N(θ'ⱼ, ε²)` whose means differ in finitely many coordinates is
`exp (-∑ⱼ (θⱼ - θ'ⱼ)² / (8 ε²))`. (For `ε = 0` and `θ ≠ θ'` the laws are mutually singular and
the affinity is `0`.) -/
theorem hellingerAffinity_infinitePi_gaussianReal {ι : Type*} (θ θ' : ι → ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (hθ : (Function.support (θ - θ')).Finite) :
    hellingerAffinity (Measure.infinitePi fun j ↦ gaussianReal (θ j) (ε ^ 2).toNNReal)
        (Measure.infinitePi fun j ↦ gaussianReal (θ' j) (ε ^ 2).toNNReal) =
      Real.exp (-(∑ j ∈ hθ.toFinset, (θ j - θ' j) ^ 2) / (8 * ε ^ 2)) := by
  rw [hellingerAffinity_infinitePi_gaussianReal_of_variance_ne_zero θ θ' (by simp [hε]) hθ,
    Real.coe_toNNReal _ (sq_nonneg ε)]

end TauCeti
