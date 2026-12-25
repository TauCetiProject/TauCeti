/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wilks.FisherSnedecor
public import TauCeti.Probability.Distributions.Wilks.Symmetry
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Exact Fisher--Snedecor laws for Wilks' lambda

This file establishes the remaining exact beta and Fisher--Snedecor transformations of Wilks'
lambda distribution `Λ(p, ν, q)` when either the dimension `p` or the hypothesis degrees of
freedom `q` equals `1` or `2`:

* `TauCeti.Probability.wilksMeasure_one_right` and
  `TauCeti.Probability.map_wilksMeasure_one_right_eq_fisherSnedecorMeasure`: for `1 ≤ p`,
  `Λ(p, ν, 1) = Beta((ν + 1 - p) / 2, p / 2)` and `((ν - p + 1) / p) * (1 - Λ) / Λ` has law
  `F(p, ν - p + 1)` (both sides zero when `ν < p`).
* `TauCeti.Probability.map_sqrt_wilksMeasure_two_left`: for `2 ≤ ν` and `1 ≤ q`, the square root
  of `Λ(2, ν, q)` has law `Beta(ν - 1, q)`, proved by matching all natural-order moments on
  `[0, 1]` through Legendre's duplication formula for `Real.Gamma` and compact moment determinacy.
* `TauCeti.Probability.map_wilksMeasure_two_left_eq_fisherSnedecorMeasure` and
  `TauCeti.Probability.map_wilksMeasure_two_right_eq_fisherSnedecorMeasure`: the exact
  square-root `F` laws `((ν - 1) / q) * (1 - √Λ) / √Λ ~ F(2 q, 2 (ν - 1))` for `Λ ~ Λ(2, ν, q)`
  and `((ν - p + 1) / p) * (1 - √Λ) / √Λ ~ F(2 p, 2 (ν - p + 1))` for `Λ ~ Λ(p, ν, 2)` (`1 ≤ p`).

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015, Section 7.2.4 and Exercise 7.6.7.
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley (2003),
  Section 8.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace TauCeti.Probability

/-- With one hypothesis degree of freedom and positive dimension `p`, Wilks' law is a single beta
law: `Λ(p, ν, 1) = Beta((ν + 1 - p) / 2, p / 2)`. When `ν < p`, both sides are the zero
measure. -/
theorem wilksMeasure_one_right {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    wilksMeasure p ν 1 = betaMeasure (((ν + 1 - p : ℕ) : ℝ) / 2) ((p : ℝ) / 2) := by
  rw [wilksMeasure_symm hp le_rfl, wilksMeasure_one_left]

/-- With one hypothesis degree of freedom and positive dimension `p`, the image of `Λ(p, ν, 1)`
under `x ↦ ((ν - p + 1) / p) * ((1 - x) / x)` is `F(p, ν - p + 1)`. When `ν < p`, both sides
are the zero measure. -/
theorem map_wilksMeasure_one_right_eq_fisherSnedecorMeasure {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    (wilksMeasure p ν 1).map (fun x ↦ ((ν : ℝ) - p + 1) / p * ((1 - x) / x)) =
      fisherSnedecorMeasure p ((ν : ℝ) - p + 1) := by
  rcases lt_or_ge ν p with hlt | hle
  · rw [wilksMeasure_of_lt hlt, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hlt' : (ν : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith [h.2]
  · have hcast : (((ν + 1 - p : ℕ) : ℝ)) = (ν : ℝ) - p + 1 := by
      rw [Nat.cast_sub (by omega : p ≤ ν + 1), Nat.cast_add, Nat.cast_one]
      ring
    rw [wilksMeasure_symm hp le_rfl, ← hcast]
    exact map_wilksMeasure_one_left_eq_fisherSnedecorMeasure (ν + 1 - p) p

private theorem gamma_duplication_ratio {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) :
    (Gamma (a + s / 2 + 1 / 2) * Gamma (a + b + 1 / 2) /
        (Gamma (a + 1 / 2) * Gamma (a + b + s / 2 + 1 / 2))) *
      (Gamma (a + s / 2) * Gamma (a + b) / (Gamma a * Gamma (a + b + s / 2))) =
      Gamma (2 * a + s) * Gamma (2 * a + 2 * b) /
        (Gamma (2 * a) * Gamma (2 * a + 2 * b + s)) := by
  have h1 := Gamma_mul_Gamma_add_half_of_pos (s := a + s / 2) (by linarith)
  have h2 := Gamma_mul_Gamma_add_half_of_pos (s := a + b) (by linarith)
  have h3 := Gamma_mul_Gamma_add_half_of_pos (s := a) ha
  have h4 := Gamma_mul_Gamma_add_half_of_pos (s := a + b + s / 2) (by linarith)
  have he1 : 2 * (a + s / 2) = 2 * a + s := by ring
  have he2 : 2 * (a + b) = 2 * a + 2 * b := by ring
  have he4 : 2 * (a + b + s / 2) = 2 * a + 2 * b + s := by ring
  rw [he1] at h1
  rw [he2] at h2
  rw [he4] at h4
  have hpow : (2 : ℝ) ^ (1 - (2 * a + s)) * (2 : ℝ) ^ (1 - (2 * a + 2 * b)) =
      (2 : ℝ) ^ (1 - 2 * a) * (2 : ℝ) ^ (1 - (2 * a + 2 * b + s)) := by
    rw [← rpow_add two_pos, ← rpow_add two_pos]
    congr 1
    ring
  have hnum : (Gamma (a + s / 2 + 1 / 2) * Gamma (a + b + 1 / 2)) *
      (Gamma (a + s / 2) * Gamma (a + b)) =
      (Gamma (a + s / 2) * Gamma (a + s / 2 + 1 / 2)) *
        (Gamma (a + b) * Gamma (a + b + 1 / 2)) := by ring
  have hden : (Gamma (a + 1 / 2) * Gamma (a + b + s / 2 + 1 / 2)) *
      (Gamma a * Gamma (a + b + s / 2)) =
      (Gamma a * Gamma (a + 1 / 2)) *
        (Gamma (a + b + s / 2) * Gamma (a + b + s / 2 + 1 / 2)) := by ring
  rw [div_mul_div_comm, hnum, hden, h1, h2, h3, h4]
  have hp1 : (2 : ℝ) ^ (1 - 2 * a) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hp2 : (2 : ℝ) ^ (1 - (2 * a + 2 * b + s)) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc
    Gamma (2 * a + s) * 2 ^ (1 - (2 * a + s)) * √π *
        (Gamma (2 * a + 2 * b) * 2 ^ (1 - (2 * a + 2 * b)) * √π) /
        (Gamma (2 * a) * 2 ^ (1 - 2 * a) * √π *
          (Gamma (2 * a + 2 * b + s) * 2 ^ (1 - (2 * a + 2 * b + s)) * √π))
        = (Gamma (2 * a + s) * Gamma (2 * a + 2 * b)) *
            ((2 : ℝ) ^ (1 - (2 * a + s)) * 2 ^ (1 - (2 * a + 2 * b)) * (√π * √π)) /
            ((Gamma (2 * a) * Gamma (2 * a + 2 * b + s)) *
              ((2 : ℝ) ^ (1 - 2 * a) * 2 ^ (1 - (2 * a + 2 * b + s)) * (√π * √π))) := by ring
    _ = Gamma (2 * a + s) * Gamma (2 * a + 2 * b) /
          (Gamma (2 * a) * Gamma (2 * a + 2 * b + s)) := by
      rw [hpow, mul_div_mul_right _ _ (mul_ne_zero (mul_ne_zero hp1 hp2) (mul_ne_zero hpi hpi))]

private theorem integral_pow_map_sqrt_wilksMeasure_two {ν q : ℕ} (hν : 2 ≤ ν) (hq : 1 ≤ q)
    (k : ℕ) :
    ∫ y, y ^ k ∂((wilksMeasure 2 ν q).map Real.sqrt) =
      ∫ y, y ^ k ∂betaMeasure ((ν : ℝ) - 1) q := by
  have ha : 0 < ((ν : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  have hb : 0 < (q : ℝ) / 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [integral_map (by fun_prop) (by fun_prop)]
  have hae : (fun x : ℝ ↦ (√x) ^ k) =ᵐ[wilksMeasure 2 ν q] fun x ↦ x ^ ((k : ℝ) / 2) := by
    filter_upwards [ae_mem_Ioc_wilksMeasure 2 ν q] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le, one_div_mul_eq_div]
  rw [integral_congr_ae hae]
  have hs : -(((ν : ℝ) - (2 : ℕ) + 1) / 2) < (k : ℝ) / 2 := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_rpow_wilksMeasure hq hs, Fin.prod_univ_two,
    integral_pow_betaMeasure (by linarith : (0 : ℝ) < (ν : ℝ) - 1) (by linarith : (0 : ℝ) < q)]
  have h01 : ((ν : ℝ) - (0 : ℕ)) / 2 = ((ν : ℝ) - 1) / 2 + 1 / 2 := by simp; ring
  have h11 : ((ν : ℝ) - (1 : ℕ)) / 2 = ((ν : ℝ) - 1) / 2 := by simp
  have h2a : 2 * (((ν : ℝ) - 1) / 2) = (ν : ℝ) - 1 := by ring
  have h2b : 2 * ((q : ℝ) / 2) = q := by ring
  have hdup := gamma_duplication_ratio ha hb (Nat.cast_nonneg k)
  rw [h2a, h2b] at hdup
  convert hdup using 1
  simp only [Fin.val_zero, Fin.val_one, h01, h11]
  ring_nf

/-- In dimension two with `2 ≤ ν` and `1 ≤ q`, the square root of a `Λ(2, ν, q)` variable has
law `Beta(ν - 1, q)`. -/
theorem map_sqrt_wilksMeasure_two_left {ν q : ℕ} (hν : 2 ≤ ν) (hq : 1 ≤ q) :
    (wilksMeasure 2 ν q).map Real.sqrt = betaMeasure ((ν : ℝ) - 1) q := by
  have : IsProbabilityMeasure (wilksMeasure 2 ν q) := isProbabilityMeasure_wilksMeasure hν hq
  have hν' : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have : IsProbabilityMeasure (betaMeasure ((ν : ℝ) - 1) q) := isProbabilityMeasureBeta hν' hq'
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support (K := Icc (0 : ℝ) 1)
    isCompact_Icc ?_ ?_ (integral_pow_map_sqrt_wilksMeasure_two hν hq)
  · rw [Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
    have hae : ∀ᵐ x ∂wilksMeasure 2 ν q, √x ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [ae_mem_Ioc_wilksMeasure 2 ν q] with x hx
      exact ⟨Real.sqrt_nonneg x, Real.sqrt_le_one.mpr hx.2⟩
    exact ae_iff.mp hae
  · exact mem_ae_iff.mp (Filter.eventually_mem_set.mp (ae_mem_Icc_betaMeasure _ _))

/-- In dimension two, the image of `Λ(2, ν, q)` under `x ↦ ((ν - 1) / q) * ((1 - √x) / √x)` is
`F(2 q, 2 (ν - 1))`. Outside `2 ≤ ν` and `1 ≤ q`, both sides are the zero measure. -/
theorem map_wilksMeasure_two_left_eq_fisherSnedecorMeasure (ν q : ℕ) :
    (wilksMeasure 2 ν q).map (fun x ↦ ((ν : ℝ) - 1) / q * ((1 - √x) / √x)) =
      fisherSnedecorMeasure (2 * q) (2 * ((ν : ℝ) - 1)) := by
  rcases lt_or_ge ν 2 with hν | hν
  · rw [wilksMeasure_of_lt hν, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hν' : (ν : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hν
    linarith [h.2]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [wilksMeasure_zero_right (by decide), Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    simp
  have hcomp : (fun x : ℝ ↦ ((ν : ℝ) - 1) / q * ((1 - √x) / √x)) =
      (fun y : ℝ ↦ 2 * ((ν : ℝ) - 1) / (2 * q) * ((1 - y) / y)) ∘ Real.sqrt := by
    ext x
    simp only [Function.comp_apply]
    rw [mul_div_mul_left _ _ two_ne_zero]
  have h2q : (0 : ℝ) ≤ 2 * q := by positivity
  have h2ν : (0 : ℝ) ≤ 2 * ((ν : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sqrt_wilksMeasure_two_left hν hq]
  have h1 : 2 * ((ν : ℝ) - 1) / 2 = (ν : ℝ) - 1 := by ring
  have h2 : 2 * (q : ℝ) / 2 = q := by ring
  have h := betaMeasure_map_eq_fisherSnedecorMeasure h2q h2ν
  rwa [h1, h2] at h

/-- With two hypothesis degrees of freedom and positive dimension `p`, the image of `Λ(p, ν, 2)`
under `x ↦ ((ν - p + 1) / p) * ((1 - √x) / √x)` is `F(2 p, 2 (ν - p + 1))`. When `ν < p`, both
sides are the zero measure. -/
theorem map_wilksMeasure_two_right_eq_fisherSnedecorMeasure {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    (wilksMeasure p ν 2).map (fun x ↦ ((ν : ℝ) - p + 1) / p * ((1 - √x) / √x)) =
      fisherSnedecorMeasure (2 * p) (2 * ((ν : ℝ) - p + 1)) := by
  rcases lt_or_ge ν p with hlt | hle
  · rw [wilksMeasure_of_lt hlt, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hlt' : (ν : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith [h.2]
  · have hcast : (((ν + 2 - p : ℕ) : ℝ) - 1) = (ν : ℝ) - p + 1 := by
      rw [Nat.cast_sub (by omega : p ≤ ν + 2), Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [wilksMeasure_symm hp (by decide), ← hcast]
    exact map_wilksMeasure_two_left_eq_fisherSnedecorMeasure (ν + 2 - p) p

/-! ### Sharpness check -/

-- Positivity `1 ≤ p` is necessary for the `q = 1` and `q = 2` laws: at `p = 0`, `Λ(0, ν, 1)` is
-- the Dirac mass at `1`, so its pushforward is a probability measure while `F(0, ν + 1) = 0`.
example (ν : ℕ) :
    (wilksMeasure 0 ν 1).map (fun x ↦ ((ν : ℝ) - (0 : ℕ) + 1) / (0 : ℕ) * ((1 - x) / x)) ≠
      fisherSnedecorMeasure (0 : ℕ) ((ν : ℝ) - (0 : ℕ) + 1) := by
  intro h
  have hp : IsProbabilityMeasure
      ((wilksMeasure 0 ν 1).map (fun x ↦ ((ν : ℝ) - (0 : ℕ) + 1) / (0 : ℕ) * ((1 - x) / x))) := by
    rw [wilksMeasure_zero_left]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [h, Nat.cast_zero, fisherSnedecorMeasure_of_not_pos (by simp)] at hp
  exact not_isProbabilityMeasure_zero hp

end TauCeti.Probability
