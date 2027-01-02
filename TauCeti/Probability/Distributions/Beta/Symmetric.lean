/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Beta.Square
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Affine
import TauCeti.MeasureTheory.Integral.OddSymmetric
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weighted moments of centered symmetric Beta laws

For positive shape `a`, centering a `Beta(a, a)` variable by `x ↦ -1 + 2 * x` gives a symmetric
variable `Z` in `(-1, 1)`. Its square has law `Beta(1 / 2, a)`, so the mixed absolute-power moment
`E[|Z| ^ q * (1 - Z ^ 2) ^ r]` is a beta quotient, finite exactly when `-1 < q` and
`0 < a + r`. Signed natural powers have the same value at even orders and vanish at odd
orders. The endpoint thresholds include divergence at equality.

The finite-product results evaluate the factors arising when polynomials in correlation
matrix entries are expanded in independent partial correlations. They allow arbitrary real
weights on the residual factors `1 - Z ^ 2`, including the half-integer powers in Cholesky
coordinates and the negative powers needed for determinant moments. Empty products are
included.

The proofs reuse `betaMeasure_map_centered_sq` and the mixed real-power moments of the
ordinary Beta law.

## References

* D. Lewandowski, D. Kurowicka, H. Joe, *Generating random correlation matrices based on vines
  and extended onion method*, J. Multivariate Anal. 100 (2009), 1989–2001.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Nat

namespace TauCeti.Probability

variable {a q r : ℝ}

variable (a) in
/-- A centered symmetric Beta variable of shape `a` has density
`ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / B(1 / 2, a))` on `(-1, 1)`, that is, the positive part of
the real expression `(1 - z ^ 2) ^ (a - 1) / B(1 / 2, a)`. For `0 < a` that expression is
nonnegative and is the probability density; for a negative shape it can be negative (for
instance `B(1 / 2, a) < 0` at `a = -1 / 4`), and only its positive part enters. -/
theorem betaMeasure_map_centered_eq_withDensity :
    (betaMeasure a a).map (fun x ↦ -1 + 2 * x) =
      volume.withDensity ((Set.Ioo (-1) 1).indicator fun z ↦
        ENNReal.ofReal ((1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a)) := by
  rw [betaMeasure, map_affine_withDensity_volume _ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  funext z
  rw [affineDensity_apply, betaPDF, sub_neg_eq_add]
  by_cases hz : z ∈ Set.Ioo (-1) 1
  · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (by norm_num),
      betaPDFReal_self_add_one_div_two a hz, abs_two, inv_mul_cancel_left₀ two_ne_zero]
  · have hx : ¬ (0 < (z + 1) / 2 ∧ (z + 1) / 2 < 1) := fun h ↦
      hz ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem hz, betaPDFReal, ite_eq_right hx, ENNReal.ofReal_zero, mul_zero]

/-- Centering a Beta variable gives a value strictly between −1 and 1 almost surely. -/
theorem ae_mem_Ioo_map_centered_betaMeasure (a b : ℝ) :
    ∀ᵐ u ∂((betaMeasure a b).map fun x ↦ -1 + 2 * x), u ∈ Set.Ioo (-1 : ℝ) 1 := by
  apply (ae_map_iff (by fun_prop) measurableSet_Ioo).2
  filter_upwards [ae_mem_Ioo_betaMeasure a b] with x hx
  constructor <;> linarith [hx.1, hx.2]

/-- Integration against a centered symmetric Beta law in terms of its real density. -/
theorem integral_map_centered_betaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : 0 < a) (g : ℝ → E) :
    ∫ u, g u ∂((betaMeasure a a).map fun x ↦ -1 + 2 * x) =
      ∫ u in Set.Ioo (-1) 1, ((1 - u ^ 2) ^ (a - 1) / beta (1 / 2) a) • g u := by
  have hβ : 0 < beta (1 / 2) a := beta_pos (by norm_num) ha
  rw [betaMeasure_map_centered_eq_withDensity, withDensity_indicator measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h1 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg h1 _) hβ.le)]

/-- The sharp integrability criterion for mixed absolute and residual powers of a centered
symmetric Beta variable. Both endpoint equalities belong to the divergent side. -/
@[simp]
theorem integrable_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff (ha : 0 < a) :
    Integrable (fun z : ℝ ↦ |z| ^ q * (1 - z ^ 2) ^ r)
      ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) ↔ -1 < q ∧ 0 < a + r := by
  have h := integrable_rpow_mul_one_sub_rpow_betaMeasure_iff
    (q := q / 2) (s := r) (by norm_num : (0 : ℝ) < 1 / 2) ha
  have hmap : ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)).map (fun z ↦ z ^ 2) =
      betaMeasure (1 / 2) a := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact betaMeasure_map_centered_sq a
  rw [← hmap,
    integrable_map_measure (by fun_prop) (by fun_prop)] at h
  simp only [Function.comp_def, rpow_div_two_eq_sqrt q (sq_nonneg _), sqrt_sq_eq_abs] at h
  exact h.trans (and_congr_left fun _ ↦ by constructor <;> intro hq <;> linarith)

/-- A mixed absolute-power moment of a centered symmetric Beta variable is a quotient of
beta values. The strict inequalities guarantee absolute integrability. -/
theorem integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure (ha : 0 < a)
    (hq : -1 < q) (hr : 0 < a + r) :
    ∫ z, |z| ^ q * (1 - z ^ 2) ^ r
      ∂((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) =
      beta ((q + 1) / 2) (a + r) / beta (1 / 2) a := by
  have h := integral_rpow_mul_one_sub_rpow_betaMeasure
    (q := q / 2) (s := r) (by norm_num : (0 : ℝ) < 1 / 2) ha (by linarith) hr
  have hmap : ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)).map (fun z ↦ z ^ 2) =
      betaMeasure (1 / 2) a := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact betaMeasure_map_centered_sq a
  rw [← hmap,
    integral_map (by fun_prop) (by fun_prop)] at h
  simp only [rpow_div_two_eq_sqrt q (sq_nonneg _), sqrt_sq_eq_abs] at h
  have he : (1 / 2 : ℝ) + q / 2 = (q + 1) / 2 := by ring
  simpa only [he] using h

/-- Multiplication by a natural power does not change the residual-power threshold for a
centered symmetric Beta law. In particular, an odd integrand still requires this condition
for its expectation to be an absolutely convergent integral. -/
@[simp]
theorem integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff (ha : 0 < a) (n : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ n * (1 - z ^ 2) ^ r)
      ((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) ↔ 0 < a + r := by
  rw [← integrable_norm_iff (by fun_prop)]
  have hnorm : (fun z : ℝ ↦ ‖z ^ n * (1 - z ^ 2) ^ r‖) =ᵐ[
      (betaMeasure a a).map (fun x ↦ -1 + 2 * x)]
      (fun z : ℝ ↦ |z| ^ (n : ℝ) * (1 - z ^ 2) ^ r) := by
    apply (ae_map_iff (by fun_prop) (by measurability)).2
    filter_upwards [ae_mem_Ioo_betaMeasure a a] with x hx
    have hx' : 0 ≤ 1 - (-1 + 2 * x) ^ 2 := by nlinarith [hx.1, hx.2]
    rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
      abs_of_nonneg (rpow_nonneg hx' r), rpow_natCast]
  rw [integrable_congr hnorm]
  rw [integrable_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff ha,
    and_iff_right (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (-1 : ℝ) < (n : ℝ))]

/-- Weighted natural moments of a centered symmetric Beta variable. Even orders are beta
quotients; odd orders vanish by symmetry. The hypothesis excludes totalized divergent
integrals, including at odd orders. -/
theorem integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure (ha : 0 < a) (hr : 0 < a + r)
    (n : ℕ) :
    ∫ z, z ^ n * (1 - z ^ 2) ^ r
      ∂((betaMeasure a a).map (fun x ↦ -1 + 2 * x)) =
      if Even n then beta (((n : ℝ) + 1) / 2) (a + r) / beta (1 / 2) a else 0 := by
  split_ifs with hn
  · simpa only [rpow_natCast, hn.pow_abs] using
      integral_abs_rpow_mul_one_sub_sq_rpow_map_centered_betaMeasure ha
        (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (-1 : ℝ) < (n : ℝ)) hr
  · exact integral_eq_zero_of_odd (Filter.Eventually.of_forall fun z ↦ by
      simp [(Nat.not_even_iff_odd.1 hn).neg_pow, neg_mul])

/-- Even moments of a centered symmetric Beta variable in factorial form. -/
theorem integral_pow_two_mul_map_centered_betaMeasure (ha : 0 < a) (i : ℕ) :
    ∫ u, u ^ (2 * i) ∂((betaMeasure a a).map fun x ↦ -1 + 2 * x) =
      ((2 * i)! : ℝ) / (4 ^ i * i ! * (ascPochhammer ℝ i).eval (a + 1 / 2)) := by
  have h := integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure (r := 0) ha
    (by simpa) (2 * i)
  simp only [Real.rpow_zero, mul_one, even_two_mul, ↓reduceIte, add_zero] at h
  have := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by positivity)
  have := Real.Gamma_pos_of_pos ha
  have := ascPochhammer_pos i (a + 1 / 2) (by positivity)
  have hg := Real.Gamma_add_natCast_eq_ascPochhammer_eval_mul (x := a + 1 / 2)
    (fun m h ↦ by linarith [m.cast_nonneg (α := ℝ)]) i
  have hi : (((2 * i : ℕ) : ℝ) + 1) / 2 = i + 1 / 2 := by push_cast; ring
  rw [h, hi]
  simp only [beta, show (i : ℝ) + 1 / 2 + a = a + 1 / 2 + i by ring,
    add_comm (1 / 2 : ℝ) a, hg, Real.Gamma_nat_add_half_eq_factorial, Real.Gamma_one_half_eq]
  field_simp

/-- Affine moments of a centered symmetric Beta variable, summed over even indices. -/
theorem integral_add_mul_pow_map_centered_betaMeasure (ha : 0 < a) (P Q : ℝ) (k : ℕ) :
    ∫ u, (P + Q * u) ^ k ∂((betaMeasure a a).map fun x ↦ -1 + 2 * x) =
      ∑ i ∈ Finset.range (k / 2 + 1), Q ^ (2 * i) * P ^ (k - 2 * i) * k.choose (2 * i) *
        ((2 * i)! / (4 ^ i * i ! * (ascPochhammer ℝ i).eval (a + 1 / 2))) := by
  let μ := (betaMeasure a a).map fun x ↦ -1 + 2 * x
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 (isProbabilityMeasureBeta ha ha)
  have hint : Integrable (fun u ↦ |u| ^ k) μ := by
    have h := (integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff
      (r := 0) ha k).2 (by simpa)
    simpa only [Real.rpow_zero, mul_one, ← abs_pow] using h.abs
  have h := moment_id_map_affine (a := P) (b := Q) hint
  simp only [moment_def, Pi.pow_apply, id_eq] at h
  rw [integral_map (f := fun x ↦ x ^ k) (by fun_prop) (by fun_prop)] at h
  rw [h, Finset.sum_range_succ_eq_sum_two_mul fun m _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_pow_two_mul_map_centered_betaMeasure ha]
    ring
  · have hodd := integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure
      (r := 0) ha (by simpa) (2 * m + 1)
    simp only [Real.rpow_zero, mul_one, ite_eq_right (Nat.not_even_two_mul_add_one m)] at hodd
    rw [hodd, mul_zero]

/-- Products of weighted natural powers of independent centered symmetric Beta variables
are integrable when every residual exponent is above its endpoint threshold. -/
theorem integrable_prod_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure {ι : Type*} [Fintype ι]
    (a r : ι → ℝ) (n : ι → ℕ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < a i + r i) :
    Integrable (fun z : ι → ℝ ↦ ∏ i, z i ^ n i * (1 - z i ^ 2) ^ r i)
      (Measure.pi fun i ↦ (betaMeasure (a i) (a i)).map (fun x ↦ -1 + 2 * x)) := by
  let (i : ι) : IsProbabilityMeasure (betaMeasure (a i) (a i)) :=
    isProbabilityMeasureBeta (ha i) (ha i)
  exact Integrable.fintype_prod (μ := fun i ↦
    (betaMeasure (a i) (a i)).map (fun x ↦ -1 + 2 * x)) fun i ↦
    (integrable_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure_iff (ha i) (n i)).2 (hr i)

/-- Finite mixed moments of independent centered symmetric Beta variables factor into beta
quotients. Any odd coordinate power makes the moment zero. The formula includes empty
index types and arbitrary real residual exponents in the exact integrability range. -/
theorem integral_prod_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure {ι : Type*} [Fintype ι]
    (a r : ι → ℝ) (n : ι → ℕ) (ha : ∀ i, 0 < a i) (hr : ∀ i, 0 < a i + r i) :
    ∫ z : ι → ℝ, (∏ i, z i ^ n i * (1 - z i ^ 2) ^ r i)
      ∂(Measure.pi fun i ↦ (betaMeasure (a i) (a i)).map (fun x ↦ -1 + 2 * x)) =
      ∏ i, if Even (n i) then
        beta (((n i : ℝ) + 1) / 2) (a i + r i) / beta (1 / 2) (a i) else 0 := by
  let (i : ι) : IsProbabilityMeasure (betaMeasure (a i) (a i)) :=
    isProbabilityMeasureBeta (ha i) (ha i)
  rw [integral_fintype_prod_eq_prod (fun i (z : ℝ) ↦ z ^ n i * (1 - z ^ 2) ^ r i)]
  exact Finset.prod_congr rfl fun i _ ↦
    integral_pow_mul_one_sub_sq_rpow_map_centered_betaMeasure (ha i) (hr i) (n i)

/-- Independent centered Beta variables lie in the open unit cube almost surely. The shapes are
arbitrary and need not be equal: for all real shapes the uncentered Beta density vanishes outside
`(0, 1)`, so each centered law is concentrated on `(-1, 1)`. -/
theorem ae_abs_lt_one_pi_centered_betaMeasure {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} :
    ∀ᵐ z ∂(Measure.pi fun ij ↦
      (betaMeasure (a ij) (b ij)).map (fun x ↦ -1 + 2 * x)), ∀ ij, |z ij| < 1 := by
  refine Measure.ae_pi_of_ae (p := fun _ x ↦ |x| < 1) fun ij ↦ ?_
  filter_upwards [ae_mem_Ioo_map_centered_betaMeasure (a ij) (b ij)] with x hx
  exact abs_lt.mpr hx

end TauCeti.Probability
