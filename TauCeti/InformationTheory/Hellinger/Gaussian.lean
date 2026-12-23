/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.Hellinger.Basic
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
* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal_same_mean`: its value for equal means.
* `TauCeti.hellingerAffinity_gaussianReal`, `TauCeti.sqHellinger_gaussianReal`: the affinity and
  the squared Hellinger distance of two normal laws of a common nonzero variance.
* `TauCeti.hellingerAffinity_gaussianReal_one_le_exp`,
  `TauCeti.sqHellinger_gaussianReal_zero_one_le`: comparison of `N(b, w)` with a law
  of unit variance, by the deviation of `w` from `1` and of the means from each other.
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

/-- The variance factor `√(2√w/(1 + w))` of the affinity of a law of unit variance and a law of
variance `w` is at most `exp (-(w - 1)² / (4 (1 + w)²))`. -/
private theorem sqrt_two_mul_sqrt_div_le_exp {w : ℝ} (hw : 0 ≤ w) :
    √(2 * √w / (1 + w)) ≤ Real.exp (-(w - 1) ^ 2 / (4 * (1 + w) ^ 2)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = w := ⟨√w, Real.sqrt_nonneg w, Real.sq_sqrt hw⟩
  rw [Real.sqrt_sq hs, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have h : 0 < 1 + s ^ 2 := by positivity
  rw [Nat.cast_ofNat, show 2 * (-(s ^ 2 - 1) ^ 2 / (4 * (1 + s ^ 2) ^ 2)) + 1 =
    (2 * (1 + s ^ 2) ^ 2 - (s ^ 2 - 1) ^ 2) / (2 * (1 + s ^ 2) ^ 2) by field_simp; ring,
    div_le_div_iff₀ h (by positivity)]
  nlinarith [mul_nonneg h.le (mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg (s - 1)))]

/-- The Hellinger affinity of `N(a, 1)` and `N(b, w)` is at most
`exp (-(w - 1)² / (4 (1 + w)²))`, whatever the means. -/
theorem hellingerAffinity_gaussianReal_one_le_exp (a b : ℝ) (w : ℝ≥0) :
    hellingerAffinity (gaussianReal a 1) (gaussianReal b w) ≤
      Real.exp (-((w : ℝ) - 1) ^ 2 / (4 * (1 + w) ^ 2)) := by
  rw [hellingerAffinity_gaussianReal_gaussianReal a b (.inl one_ne_zero), NNReal.coe_one, one_mul]
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans
    (sqrt_two_mul_sqrt_div_le_exp w.coe_nonneg)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

/-- The squared Hellinger distance of `N(0, 1)` and `N(b, w)` is at most
`2 (w - 1)² + b² / 2`. -/
theorem sqHellinger_gaussianReal_zero_one_le (b : ℝ) (w : ℝ≥0) :
    sqHellinger (gaussianReal 0 1) (gaussianReal b w) ≤ 2 * ((w : ℝ) - 1) ^ 2 + b ^ 2 / 2 := by
  rw [sqHellinger_def, hellingerAffinity_gaussianReal_gaussianReal 0 b (.inl one_ne_zero),
    NNReal.coe_one, one_mul, zero_sub, neg_sq]
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = w :=
    ⟨√w, Real.sqrt_nonneg _, Real.sq_sqrt w.coe_nonneg⟩
  rw [← hsw, Real.sqrt_sq hs]
  have h : 0 < 1 + s ^ 2 := by positivity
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
  have he : 1 - b ^ 2 / 4 ≤ Real.exp (-b ^ 2 / (4 * (1 + s ^ 2))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : b ^ 2 / (4 * (1 + s ^ 2)) ≤ b ^ 2 / 4 := by
      gcongr
      nlinarith [sq_nonneg s]
    rw [neg_div]
    linarith
  have he1 : Real.exp (-b ^ 2 / (4 * (1 + s ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.2 (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hsu1) (sub_nonneg.2 he1)]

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
