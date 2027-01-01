/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.Kac.Formula
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Algebra.Ring.GeomSum.Scaling
import TauCeti.Probability.RandomPolynomial.Kostlan.Formula

/-!
# Random polynomials of small degree: Kac against Kostlan

We evaluate Kac's formula `ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_eq` in small degrees,
to four decimals. A polynomial with independent standard normal coefficients has on average

* `1.2970…` real zeros in degree `2`,
* `1.4927…` real zeros in degree `3`,
* `1.6404…` real zeros in degree `4`,
* `1.7595…` real zeros in degree `5`.

In degree `1` the mean is `1` (`ProbabilityTheory.HasLaw.lintegral_encard_zeros_pow_one`). Kostlan's
polynomial of degree `4`, whose coefficients have the variances `1, 4, 6, 4, 1`, has on average `2`
real zeros, which is more than in Kac's case: the variances of the coefficients matter.

The mean is `4 ∫₀¹ ρₙ`, where `π ρₙ(t) = √(N(t²)) / Q(t²)` for two polynomials `N` and `Q` and all
`t` with `t² ≠ 1` (`TauCeti.kacIntensity_eq_sqrt_sum_div`). The exceptional points `t = ±1`, where
`ρₙ` has the value `0`, do not affect the integral. On each interval of a partition of `[0, 1]` we
enclose the quotient between two polynomials in `t²` of degree `6` that differ by a small constant.
An enclosure amounts to inequalities between polynomials in `y = t²` on an interval `[a, b)`. The
substitution `y = (a + b x) / (1 + x)` turns them into inequalities between polynomials in `x ≥ 0`,
which hold coefficient by coefficient.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, Theorem 2.1 and §3.1.2.
-/

public section

open Finset (mul_sum range sum_congr)
open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti

/-! ### Polynomial enclosures of Kac's intensity -/

/-- The polynomial with coefficients `c` in `y = z / w`, multiplied by `w ^ 6`. -/
private def sextic (c : Fin 7 → ℝ) (w z : ℝ) : ℝ := ∑ i, c i * z ^ (i : ℕ) * w ^ (6 - i : ℕ)

/-- The sum `∑_{i < j ≤ n} (j − i)² y^{i + j − 1}` in `y = z / w`, multiplied by `w ^ (2 n)`. -/
private def gramSum (n : ℕ) (w z : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ∑ i ∈ range j,
    ((j : ℝ) - i) ^ 2 * z ^ (i + j - 1) * w ^ (2 * n - (i + j - 1))

/-- The sum `∑_{i ≤ n} y ^ i` in `y = z / w`, multiplied by `w ^ n`. -/
private def geomSum (n : ℕ) (w z : ℝ) : ℝ := ∑ i ∈ range (n + 1), z ^ i * w ^ (n - i)

private theorem sextic_mul (c : Fin 7 → ℝ) (w y : ℝ) :
    sextic c w (y * w) = w ^ 6 * sextic c 1 y := by
  simp only [sextic, one_pow, mul_one]
  rw [(Commute.all y w).sum_mul_mul_pow_mul_pow_sub c fun i _ ↦ by omega, mul_comm]

private theorem gramSum_mul (n : ℕ) (w y : ℝ) :
    gramSum n w (y * w) = w ^ (2 * n) * gramSum n 1 y := by
  simp only [gramSum, mul_sum (range (n + 1)), one_pow, mul_one]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [(Commute.all y w).sum_mul_mul_pow_mul_pow_sub _ fun i hi ↦ ?_, mul_comm]
  rw [Finset.mem_range] at hi hj
  omega

private theorem geomSum_mul (n : ℕ) (w y : ℝ) :
    geomSum n w (y * w) = w ^ n * geomSum n 1 y := by
  simpa [geomSum, mul_comm (w ^ n)] using (Commute.all y w).geom_sum₂_eq_geom_sum_mul_pow (n + 1)

private theorem pi_mul_kacIntensity {n : ℕ} {t : ℝ} (ht : t ^ 2 ≠ 1) :
    π * kacIntensity n t = √(gramSum n 1 (t ^ 2)) / geomSum n 1 (t ^ 2) := by
  rw [kacIntensity_eq_sqrt_sum_div ht]
  simp only [gramSum, geomSum, one_pow, mul_one]
  field_simp

/-- Polynomial bounds for `π ρₙ(t)` at the points with `t² ∈ [a, b)` and `t² ≠ 1`, from polynomial
inequalities in `x ≥ 0`, where `t² = (a + b x) / (1 + x)`. -/
private theorem pi_mul_kacIntensity_mem_Icc {n : ℕ} {c : Fin 7 → ℝ} {ε a b : ℝ}
    (hlow : ∀ x : ℝ, 0 ≤ x → (sextic c (1 + x) (a + b * x) * geomSum n (1 + x) (a + b * x)) ^ 2 ≤
      (1 + x) ^ 12 * gramSum n (1 + x) (a + b * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ sextic c (1 + x) (a + b * x) + ε * (1 + x) ^ 6)
    (hup : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 12 * gramSum n (1 + x) (a + b * x) ≤
      ((sextic c (1 + x) (a + b * x) + ε * (1 + x) ^ 6) * geomSum n (1 + x) (a + b * x)) ^ 2)
    {t : ℝ} (ht : t ^ 2 ≠ 1) (hat : a ≤ t ^ 2) (htb : t ^ 2 < b) :
    π * kacIntensity n t ∈ Icc (sextic c 1 (t ^ 2)) (sextic c 1 (t ^ 2) + ε) := by
  set y := t ^ 2
  have hby : 0 < b - y := sub_pos.2 htb
  have hx : 0 ≤ (y - a) / (b - y) := div_nonneg (sub_nonneg.2 hat) hby.le
  have hz : a + b * ((y - a) / (b - y)) = y * (1 + (y - a) / (b - y)) := by
    field_simp
    ring
  have hlow := hlow _ hx
  have hpos := hpos _ hx
  have hup := hup _ hx
  rw [hz] at hlow hpos hup
  set w := 1 + (y - a) / (b - y)
  have hw : 0 < w := by positivity
  have hQ : 0 < geomSum n 1 y := by
    simp only [geomSum, one_pow, mul_one]
    exact Finset.sum_pos' (fun i _ ↦ by positivity) ⟨0, by simp, by simp⟩
  rw [sextic_mul, geomSum_mul, gramSum_mul] at hlow hup
  rw [sextic_mul] at hpos
  have hdeg (r : ℝ) : w ^ 12 * (w ^ (2 * n) * r) = (w ^ 6 * w ^ n) ^ 2 * r := by ring
  have hwn : 0 < (w ^ 6 * w ^ n) ^ 2 := by positivity
  rw [hdeg, mul_mul_mul_comm, mul_pow (w ^ 6 * w ^ n)] at hlow
  rw [hdeg, mul_comm ε, ← mul_add, mul_mul_mul_comm, mul_pow (w ^ 6 * w ^ n)] at hup
  rw [mul_comm ε, ← mul_add] at hpos
  rw [pi_mul_kacIntensity ht, mem_Icc, le_div_iff₀ hQ, div_le_iff₀ hQ]
  exact ⟨le_sqrt_of_sq_le (le_of_mul_le_mul_left hlow hwn),
    sqrt_le_iff.2 ⟨mul_nonneg (nonneg_of_mul_nonneg_right hpos (pow_pos hw 6)) hQ.le,
      le_of_mul_le_mul_left hup hwn⟩⟩

private theorem integral_sextic (c : Fin 7 → ℝ) (A B : ℝ) :
    ∫ t in A..B, sextic c 1 (t ^ 2) =
      ∑ i, c i * ((B ^ (2 * (i : ℕ) + 1) - A ^ (2 * (i : ℕ) + 1)) / (2 * (i : ℕ) + 1)) := by
  simp only [sextic, one_pow, mul_one, ← pow_mul]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  rfl

/-- The bounds of `pi_mul_kacIntensity_mem_Icc` integrate to bounds for `π ∫_A^B ρₙ`. They hold for
`t ∈ [A, B)` with `t ≠ 1`, hence almost everywhere on `[A, B]`, which suffices for the integral. -/
private theorem pi_mul_integral_kacIntensity_mem_Icc {n : ℕ} {A B : ℝ} (hA : 0 ≤ A)
    (hAB : A ≤ B) {c : Fin 7 → ℝ} {ε : ℝ}
    (hlow : ∀ x : ℝ, 0 ≤ x →
      (sextic c (1 + x) (A ^ 2 + B ^ 2 * x) * geomSum n (1 + x) (A ^ 2 + B ^ 2 * x)) ^ 2 ≤
        (1 + x) ^ 12 * gramSum n (1 + x) (A ^ 2 + B ^ 2 * x))
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ sextic c (1 + x) (A ^ 2 + B ^ 2 * x) + ε * (1 + x) ^ 6)
    (hup : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 12 * gramSum n (1 + x) (A ^ 2 + B ^ 2 * x) ≤
      ((sextic c (1 + x) (A ^ 2 + B ^ 2 * x) + ε * (1 + x) ^ 6) *
        geomSum n (1 + x) (A ^ 2 + B ^ 2 * x)) ^ 2) :
    π * ∫ t in A..B, kacIntensity n t ∈
      Icc (∑ i, c i * ((B ^ (2 * (i : ℕ) + 1) - A ^ (2 * (i : ℕ) + 1)) / (2 * (i : ℕ) + 1)))
        (∑ i, c i * ((B ^ (2 * (i : ℕ) + 1) - A ^ (2 * (i : ℕ) + 1)) / (2 * (i : ℕ) + 1)) +
          ε * (B - A)) := by
  have hc : IntervalIntegrable (fun t ↦ sextic c 1 (t ^ 2)) volume A B :=
    Continuous.intervalIntegrable (by unfold sextic; fun_prop) _ _
  have hρ := (intervalIntegrable_kacIntensity n A B).const_mul π
  have h : ∀ᵐ t ∂volume.restrict (Icc A B),
      π * kacIntensity n t ∈ Icc (sextic c 1 (t ^ 2)) (sextic c 1 (t ^ 2) + ε) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume B),
      ae_restrict_of_ae (Measure.ae_ne volume 1)] with t ht htB ht1
    have ht0 : 0 ≤ t := hA.trans ht.1
    exact pi_mul_kacIntensity_mem_Icc hlow hpos hup
      (by rwa [Ne, pow_eq_one_iff_of_nonneg ht0 two_ne_zero]) (pow_le_pow_left₀ hA ht.1 2)
      (pow_lt_pow_left₀ (ht.2.lt_of_ne htB) ht0 two_ne_zero)
  rw [← integral_sextic, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_mono_ae_restrict hAB hc hρ (h.mono fun _ ht ↦ ht.1), ?_⟩
  have hup := intervalIntegral.integral_mono_ae_restrict hAB hρ (hc.add intervalIntegrable_const)
    (h.mono fun _ ht ↦ ht.2)
  rwa [intervalIntegral.integral_add hc intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (B - A)] at hup

/-- `enclose_kacIntensity c ε` proves bounds for `π * ∫ t in A..B, kacIntensity n t` with numerals
`n`, `A` and `B`: at the points `t ≠ 1` of `(A, B)`, the polynomial in `t²` with coefficients `c` is
a lower bound for `π ρₙ(t)`, and it becomes an upper bound when `ε` is added. Each hypothesis of
`pi_mul_integral_kacIntensity_mem_Icc` is an inequality between polynomials in `x ≥ 0`, and in the
difference of its two sides all coefficients are nonnegative. -/
local macro "enclose_kacIntensity " c:term:max ε:term:max : tactic =>
  `(tactic| (
    refine Icc_subset_Icc ?_ ?_ (pi_mul_integral_kacIntensity_mem_Icc (c := $c) (ε := $ε)
      (by norm_num) (by norm_num) ?_ ?_ ?_)
    · norm_num [Fin.sum_univ_succ]
    · norm_num [Fin.sum_univ_succ]
    all_goals
      intro x hx
      norm_num [sextic, gramSum, geomSum, Fin.sum_univ_succ, Finset.sum_range_succ]
      rw [← sub_nonneg]
      ring_nf
      positivity))

private theorem pi_mul_integral_kacIntensity_two_first :
    π * ∫ t in (0 : ℝ)..3 / 5, kacIntensity 2 t ∈ Icc 0.633287 0.633295 := by
  enclose_kacIntensity ![0.999996, 0.999682, -3.48505, 5.221755, -6.436888, 6.763129, -3.906661]
    0.000011

private theorem pi_mul_integral_kacIntensity_two_second :
    π * ∫ t in (3 / 5 : ℝ)..1, kacIntensity 2 t ∈ Icc 0.385388 0.385391 := by
  enclose_kacIntensity ![1.00474, 0.934429, -3.0711, 3.622081, -2.465338, 0.955511, -0.16383]
    0.000005

private theorem pi_mul_integral_kacIntensity_three_first :
    π * ∫ t in (0 : ℝ)..3 / 5, kacIntensity 3 t ∈ Icc 0.668514 0.668517 := by
  enclose_kacIntensity ![0.999999, 0.999881, 1.005903, -7.119746, 10.290078, -7.292674, 2.337853]
    0.000004

private theorem pi_mul_integral_kacIntensity_three_second :
    π * ∫ t in (3 / 5 : ℝ)..1, kacIntensity 3 t ∈ Icc 0.503891 0.503901 := by
  enclose_kacIntensity ![0.980983, 1.222553, -0.093037, -4.155174, 5.599578, -3.093314, 0.656436]
    0.000022

private theorem pi_mul_integral_kacIntensity_four_first :
    π * ∫ t in (0 : ℝ)..7 / 10, kacIntensity 4 t ∈ Icc 0.830421 0.830436 := by
  enclose_kacIntensity ![0.99999, 0.999778, 1.006005, 0.958416, -11.605227, 15.7416, -7.021311]
    0.00002

private theorem pi_mul_integral_kacIntensity_four_second :
    π * ∫ t in (7 / 10 : ℝ)..1, kacIntensity 4 t ∈ Icc 0.458005 0.458008 := by
  enclose_kacIntensity ![1.145688, -0.551837, 8.069925, -16.806882, 14.693018, -6.167622, 1.03192]
    0.000006

private theorem pi_mul_integral_kacIntensity_five_first :
    π * ∫ t in (0 : ℝ)..1 / 2, kacIntensity 5 t ∈ Icc 0.5486738 0.5486749 := by
  enclose_kacIntensity ![0.999999, 1.00002, 0.998771, 1.027838, 0.714079, -15.640978, 16.688962]
    0.000002

private theorem pi_mul_integral_kacIntensity_five_second :
    π * ∫ t in (1 / 2 : ℝ)..4 / 5, kacIntensity 5 t ∈ Icc 0.4732334 0.4732353 := by
  enclose_kacIntensity ![0.985145, 1.272361, -1.125187, 10.157996, -22.444021, 17.712146, -4.838478]
    0.000006

private theorem pi_mul_integral_kacIntensity_five_third :
    π * ∫ t in (4 / 5 : ℝ)..1, kacIntensity 5 t ∈ Icc 0.3600754 0.3600761 := by
  enclose_kacIntensity ![1.841021, -5.894088, 23.855745, -36.169972, 25.646395, -8.680628, 1.10935]
    0.000003

/-! ### Kac's integral in degrees two to five -/

/-- Bounds for `π ∫_A^B ρₙ` and `π ∫_B^C ρₙ` add up to bounds for `π ∫_A^C ρₙ`. -/
private theorem pi_mul_integral_kacIntensity_add_mem_Icc {n : ℕ} {A B C l u l' u' : ℝ}
    (h : π * ∫ t in A..B, kacIntensity n t ∈ Icc l u)
    (h' : π * ∫ t in B..C, kacIntensity n t ∈ Icc l' u') :
    π * ∫ t in A..C, kacIntensity n t ∈ Icc (l + l') (u + u') := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_kacIntensity n A B)
    (intervalIntegrable_kacIntensity n B C), mul_add]
  exact Icc_add_Icc_subset _ _ _ _ (add_mem_add h h')

/-- Bounds for `π x` give bounds for `4 x`. -/
private theorem four_mul_mem_Ioo {x l u p q : ℝ} (h : π * x ∈ Icc l u) (hp : 0 ≤ p)
    (hl : p * 3.14159266 < 4 * l) (hu : 4 * u < q * 3.14159265) : 4 * x ∈ Ioo p q := by
  have hpi : 3.14159265 < π := lt_trans (by norm_num) pi_gt_d20
  have hpi' : π < 3.14159266 := pi_lt_d20.trans (by norm_num)
  have hq : 0 ≤ q := by linarith [h.1, h.2]
  constructor <;> refine lt_of_mul_lt_mul_right ?_ pi_pos.le
  · nlinarith [h.1, mul_le_mul_of_nonneg_left hpi'.le hp]
  · nlinarith [h.2, mul_le_mul_of_nonneg_left hpi.le hq]

/-- In degree `2`, the integral `4 ∫₀¹ ρ₂` of Kac's intensity over the line is `1.2970…`. -/
theorem four_mul_integral_kacIntensity_two_mem_Ioo :
    4 * ∫ t in (0 : ℝ)..1, kacIntensity 2 t ∈ Ioo 1.2970 1.2971 := by
  refine four_mul_mem_Ioo (pi_mul_integral_kacIntensity_add_mem_Icc
    pi_mul_integral_kacIntensity_two_first pi_mul_integral_kacIntensity_two_second) ?_ ?_ ?_ <;>
  norm_num

/-- In degree `3`, the integral `4 ∫₀¹ ρ₃` of Kac's intensity over the line is `1.4927…`. -/
theorem four_mul_integral_kacIntensity_three_mem_Ioo :
    4 * ∫ t in (0 : ℝ)..1, kacIntensity 3 t ∈ Ioo 1.4927 1.4928 := by
  refine four_mul_mem_Ioo (pi_mul_integral_kacIntensity_add_mem_Icc
    pi_mul_integral_kacIntensity_three_first pi_mul_integral_kacIntensity_three_second) ?_ ?_ ?_ <;>
  norm_num

/-- In degree `4`, the integral `4 ∫₀¹ ρ₄` of Kac's intensity over the line is `1.6404…`. -/
theorem four_mul_integral_kacIntensity_four_mem_Ioo :
    4 * ∫ t in (0 : ℝ)..1, kacIntensity 4 t ∈ Ioo 1.6404 1.6405 := by
  refine four_mul_mem_Ioo (pi_mul_integral_kacIntensity_add_mem_Icc
    pi_mul_integral_kacIntensity_four_first pi_mul_integral_kacIntensity_four_second) ?_ ?_ ?_ <;>
  norm_num

/-- In degree `5`, the integral `4 ∫₀¹ ρ₅` of Kac's intensity over the line is `1.7595…`. -/
theorem four_mul_integral_kacIntensity_five_mem_Ioo :
    4 * ∫ t in (0 : ℝ)..1, kacIntensity 5 t ∈ Ioo 1.7595 1.7596 := by
  refine four_mul_mem_Ioo (pi_mul_integral_kacIntensity_add_mem_Icc
    (pi_mul_integral_kacIntensity_add_mem_Icc pi_mul_integral_kacIntensity_five_first
      pi_mul_integral_kacIntensity_five_second)
    pi_mul_integral_kacIntensity_five_third) ?_ ?_ ?_ <;>
  norm_num

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti

/-! ### The mean number of real zeros -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Bounds for the integral of Kac's intensity are bounds for the mean number of real zeros. -/
private theorem lintegral_encard_zeros_pow_mem_Ioo {n : ℕ} {a : Ω → EuclideanSpace ℝ (Fin (n + 1))}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) P) {p q : ℝ} (hp : 0 ≤ p)
    (h : 4 * ∫ t in (0 : ℝ)..1, kacIntensity n t ∈ Ioo p q) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P ∈
      Ioo (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  rw [ha.lintegral_encard_zeros_pow_eq]
  exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp).2 h.1,
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hp.trans h.1.le)).2 h.2⟩

/-- A random quadratic polynomial with independent standard normal coefficients has on average
`1.2970…` real zeros. -/
theorem lintegral_encard_zeros_pow_two_mem_Ioo {a : Ω → EuclideanSpace ℝ (Fin 3)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 3))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P ∈
      Ioo (ENNReal.ofReal 1.2970) (ENNReal.ofReal 1.2971) :=
  ha.lintegral_encard_zeros_pow_mem_Ioo (by norm_num) four_mul_integral_kacIntensity_two_mem_Ioo

/-- A random cubic polynomial with independent standard normal coefficients has on average
`1.4927…` real zeros. -/
theorem lintegral_encard_zeros_pow_three_mem_Ioo {a : Ω → EuclideanSpace ℝ (Fin 4)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 4))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P ∈
      Ioo (ENNReal.ofReal 1.4927) (ENNReal.ofReal 1.4928) :=
  ha.lintegral_encard_zeros_pow_mem_Ioo (by norm_num) four_mul_integral_kacIntensity_three_mem_Ioo

/-- A random quartic polynomial with independent standard normal coefficients has on average
`1.6404…` real zeros. -/
theorem lintegral_encard_zeros_pow_four_mem_Ioo {a : Ω → EuclideanSpace ℝ (Fin 5)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 5))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P ∈
      Ioo (ENNReal.ofReal 1.6404) (ENNReal.ofReal 1.6405) :=
  ha.lintegral_encard_zeros_pow_mem_Ioo (by norm_num) four_mul_integral_kacIntensity_four_mem_Ioo

/-- A random quintic polynomial with independent standard normal coefficients has on average
`1.7595…` real zeros. -/
theorem lintegral_encard_zeros_pow_five_mem_Ioo {a : Ω → EuclideanSpace ℝ (Fin 6)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 6))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P ∈
      Ioo (ENNReal.ofReal 1.7595) (ENNReal.ofReal 1.7596) :=
  ha.lintegral_encard_zeros_pow_mem_Ioo (by norm_num) four_mul_integral_kacIntensity_five_mem_Ioo

/-- Kostlan's random quartic polynomial, whose coefficients are independent centred normal variables
with the variances `1, 4, 6, 4, 1`, has on average exactly `2` real zeros. -/
theorem lintegral_encard_zeros_diagonal_choose_pow_four {a : Ω → EuclideanSpace ℝ (Fin 5)}
    (ha : HasLaw a
      (multivariateGaussian 0 (Matrix.diagonal fun i : Fin 5 ↦ (Nat.choose 4 i : ℝ))) P) :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P = 2 := by
  rw [ha.lintegral_encard_zeros_diagonal_choose_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
    sqrt_sq zero_le_two, ENNReal.ofReal_ofNat]

/-- **Kac against Kostlan in degree four.** A random quartic polynomial with independent standard
normal coefficients has on average fewer real zeros than Kostlan's random quartic polynomial. -/
theorem lintegral_encard_zeros_pow_four_lt_diagonal_choose {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {a : Ω → EuclideanSpace ℝ (Fin 5)} {b : Ω' → EuclideanSpace ℝ (Fin 5)}
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin 5))) P)
    (hb : HasLaw b
      (multivariateGaussian 0 (Matrix.diagonal fun i : Fin 5 ↦ (Nat.choose 4 i : ℝ))) P') :
    ∫⁻ ω, {t : ℝ | ∑ i, a ω i * t ^ (i : ℕ) = 0}.encard ∂P <
      ∫⁻ ω, {t : ℝ | ∑ i, b ω i * t ^ (i : ℕ) = 0}.encard ∂P' := by
  rw [hb.lintegral_encard_zeros_diagonal_choose_pow_four]
  exact ha.lintegral_encard_zeros_pow_four_mem_Ioo.2.trans
    (ENNReal.ofReal_lt_ofNat.2 (by norm_num))

end ProbabilityTheory.HasLaw
