/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The Bretagnolle–Huber inequality

For probability measures `P` and `Q` with `klDiv P Q` finite, the *Bretagnolle–Huber
inequality* bounds the overlap of the two laws from below by their Kullback–Leibler divergence:

```text
exp (-(klDiv P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2.
```

Mathlib's `tvDist` is the signed-measure norm, twice the statistical distance
`sup_A |P A - Q A|`, so the right side is the overlap `∫ min (dP/dμ) (dQ/dμ) dμ`. Unlike Pinsker's
inequality, the bound stays informative when the divergence is large, which is what lower bounds
for testing and for bandit regret need: for every event `A`, the error probabilities `P A` and
`Q Aᶜ` of the test that decides for `Q` on `A` and for `P` on `Aᶜ` cannot both be small,
`exp (-(klDiv P Q).toReal) / 2 ≤ P A + Q Aᶜ`.

The proof passes through the Hellinger affinity `ρ = hellingerAffinity P Q`. Le Cam's inequality
`ρ² + (tvDist P Q / 2)² ≤ 1` comes from the Cauchy–Schwarz inequality applied to
`√(min p q) · √(max p q) = √(p q)`, and Jensen's inequality for the exponential under `P` gives
`exp (-(klDiv P Q).toReal / 2) ≤ ρ`.

## Main results

* `TauCeti.sq_hellingerAffinity_add_sq_tvDist_div_two_le_one`: Le Cam's inequality
  `ρ² + (tvDist P Q / 2)² ≤ 1`;
* `TauCeti.sq_hellingerAffinity_le_two_sub_tvDist`: its consequence `ρ² ≤ 2 - tvDist P Q`, that
  is, half the squared affinity is at most the overlap `1 - tvDist P Q / 2`;
* `TauCeti.exp_neg_toReal_klDiv_div_two_le_hellingerAffinity`:
  `exp (-(klDiv P Q).toReal / 2) ≤ ρ` when `klDiv P Q ≠ ∞`;
* `TauCeti.half_exp_neg_klDiv_le`: the Bretagnolle–Huber inequality;
* `TauCeti.half_exp_neg_klDiv_le_measureReal_add_measureReal_compl`: its form for the two error
  probabilities of a test.

## References

* J. Bretagnolle and C. Huber, *Estimation des densités : risque minimax*, Z. Wahrsch. Verw.
  Gebiete **47** (1979), 119–137.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.3, p. 86,
  and Lemma 2.6, p. 89.
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 14.2.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}

/-- For `0 ≤ r`, the square root of `r` is `r * exp (-log r / 2)`; at `r = 0` both sides vanish,
by Lean's `log 0 = 0`. -/
private theorem mul_exp_neg_log_div_two {r : ℝ} (hr : 0 ≤ r) : r * exp (-log r / 2) = √r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  calc r * exp (-log r / 2) = exp (log r) * exp (-log r / 2) := by rw [exp_log hr]
    _ = exp (log r / 2) := by rw [← exp_add]; ring_nf
    _ = √r := by rw [exp_half, exp_log hr]

section Probability

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Le Cam's inequality.** For probability measures, the squared Hellinger affinity and the
square of half the total variation distance add up to at most `1`. Equivalently, for the squared
Hellinger distance `h² = sqHellinger P Q`, `tvDist P Q ≤ √(h² (4 - h²))`. -/
theorem sq_hellingerAffinity_add_sq_tvDist_div_two_le_one :
    hellingerAffinity P Q ^ 2 + (tvDist P Q / 2) ^ 2 ≤ 1 := by
  set ν := P + Q
  have hP : P ≪ ν := Measure.absolutelyContinuous_self_add P Q
  have hQ : Q ≪ ν := Measure.absolutelyContinuous_add_self P Q
  set p : α → ℝ := fun x ↦ (P.rnDeriv ν x).toReal
  set q : α → ℝ := fun x ↦ (Q.rnDeriv ν x).toReal
  have hp : Integrable p ν := Measure.integrable_toReal_rnDeriv
  have hq : Integrable q ν := Measure.integrable_toReal_rnDeriv
  have hsp : MemLp (fun x ↦ √(p x)) 2 ν := Measure.memLp_two_sqrt_toReal_rnDeriv P ν
  have hsq : MemLp (fun x ↦ √(q x)) 2 ν := Measure.memLp_two_sqrt_toReal_rnDeriv Q ν
  have hp0 (x : α) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hq0 (x : α) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hA : hellingerAffinity P Q = ∫ x, √(p x * q x) ∂ν := hellingerAffinity_def P Q
  -- Cauchy–Schwarz for `√(min p q)` and `√(max p q)`, whose product is `√(p q)`.
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq (hsp.inf hsq) (hsp.sup hsq)
  have hmul (x : α) : √(min (p x) (q x)) * √(max (p x) (q x)) = √(p x * q x) := by
    rw [← sqrt_mul (le_min (hp0 x) (hq0 x)), min_mul_max]
  simp only [Pi.inf_apply, Pi.sup_apply, hmul, ← sqrt_monotone.map_min, ← sqrt_monotone.map_max,
    sq_sqrt (le_min (hp0 _) (hq0 _)), sq_sqrt (le_max_of_le_left (hp0 _))] at hcs
  -- The overlap `∫ min p q` is `1 - tvDist P Q / 2`, and `∫ max p q = 2 - ∫ min p q`.
  have hmin : ∫ x, min (p x) (q x) ∂ν = 1 - tvDist P Q / 2 :=
    integral_min_rnDeriv_eq_one_sub_tvDist_div_two hP hQ
  have hinf : Integrable (fun x ↦ min (p x) (q x)) ν := hp.inf hq
  have hsup : Integrable (fun x ↦ max (p x) (q x)) ν := hp.sup hq
  have hsum : ∫ x, min (p x) (q x) ∂ν + ∫ x, max (p x) (q x) ∂ν = 2 := by
    rw [← integral_add hinf hsup]
    simp only [min_add_max]
    rw [integral_add hp hq, Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ]
    norm_num
  have hmax : ∫ x, max (p x) (q x) ∂ν = 1 + tvDist P Q / 2 := by linarith
  rw [hmin, hmax] at hcs
  rw [hA]
  nlinarith

/-- Le Cam's lower bound on the overlap: for probability measures, the squared Hellinger affinity
is at most `2 - tvDist P Q`, so half of it is at most the overlap `1 - tvDist P Q / 2`. -/
theorem sq_hellingerAffinity_le_two_sub_tvDist :
    hellingerAffinity P Q ^ 2 ≤ 2 - tvDist P Q := by
  have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)
  nlinarith [tvDist_nonneg (μ := P) (ν := Q), tvDist_div_two_le_one (μ := P) (ν := Q)]

/-- For probability measures with finite Kullback–Leibler divergence, the Hellinger affinity is
at least `exp (-(klDiv P Q).toReal / 2)`. -/
theorem exp_neg_toReal_klDiv_div_two_le_hellingerAffinity (h : klDiv P Q ≠ ∞) :
    exp (-(klDiv P Q).toReal / 2) ≤ hellingerAffinity P Q := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.1 h
  set r : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  -- With `Q` as the dominating measure, the affinity is `∫ √r dQ`, for `r = dP/dQ`.
  have hA : hellingerAffinity P Q = ∫ x, √(r x) ∂Q := by
    rw [hellingerAffinity_eq_integral hPQ .rfl]
    refine integral_congr_ae ?_
    filter_upwards [Q.rnDeriv_self] with x hx
    simp [hx, r]
  -- Changing the measure to `P`, it is the `P`-mean of `exp (-llr P Q / 2)`.
  have hchange : (fun x ↦ r x • exp (-llr P Q x / 2)) = fun x ↦ √(r x) := by
    ext x
    exact mul_exp_neg_log_div_two ENNReal.toReal_nonneg
  have hint : Integrable (fun x ↦ exp (-llr P Q x / 2)) P := by
    rw [← integrable_rnDeriv_smul_iff hPQ, hchange]
    exact (Measure.memLp_two_sqrt_toReal_rnDeriv P Q).integrable one_le_two
  rw [hA, ← hchange, integral_rnDeriv_smul hPQ, toReal_klDiv_of_measure_eq hPQ (by simp)]
  simp_rw [neg_div, ← integral_div, ← integral_neg]
  -- Jensen's inequality for the convex function `exp`.
  exact convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (ae_of_all _ fun _ ↦ trivial)
    (hllr.div_const 2).neg (by simpa [Function.comp_def, neg_div] using hint)

/-- **The Bretagnolle–Huber inequality.** For probability measures with finite Kullback–Leibler
divergence, `exp (-(klDiv P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2`. By
`MeasureTheory.integral_min_rnDeriv_eq_one_sub_tvDist_div_two`, the right side is the overlap
`∫ min (dP/dμ) (dQ/dμ) dμ` of the densities. -/
theorem half_exp_neg_klDiv_le (h : klDiv P Q ≠ ∞) :
    exp (-(klDiv P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2 := by
  have hρ := exp_neg_toReal_klDiv_div_two_le_hellingerAffinity h
  have hsq : exp (-(klDiv P Q).toReal) ≤ hellingerAffinity P Q ^ 2 := by
    calc exp (-(klDiv P Q).toReal) = exp (-(klDiv P Q).toReal / 2) ^ 2 := by
          rw [sq, ← exp_add]
          ring_nf
      _ ≤ hellingerAffinity P Q ^ 2 := pow_le_pow_left₀ (exp_pos _).le hρ 2
  linarith [sq_hellingerAffinity_le_two_sub_tvDist (P := P) (Q := Q)]

/-- **The Bretagnolle–Huber inequality for a test.** For probability measures with finite
Kullback–Leibler divergence and any set `s`, the two error probabilities `P s` and `Q sᶜ` of the
test that decides for `Q` on `s` and for `P` on `sᶜ` satisfy
`exp (-(klDiv P Q).toReal) / 2 ≤ P s + Q sᶜ`. -/
theorem half_exp_neg_klDiv_le_measureReal_add_measureReal_compl (h : klDiv P Q ≠ ∞)
    (s : Set α) : exp (-(klDiv P Q).toReal) / 2 ≤ P.real s + Q.real sᶜ := by
  have hQ : 1 ≤ Q.real s + Q.real sᶜ := by
    simpa [measureReal_def, ENNReal.toReal_add] using
      ENNReal.toReal_mono (by simp) (measure_univ_le_add_compl (μ := Q) s)
  have hs := abs_measureReal_sub_le_tvDist_div_two (μ := P) (ν := Q) (by simp) s
  linarith [half_exp_neg_klDiv_le h, neg_abs_le (P.real s - Q.real s)]

end Probability

end TauCeti
