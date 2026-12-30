/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Prod
import TauCeti.InformationTheory.Hellinger.TotalVariation
import TauCeti.InformationTheory.RenyiDivergence.Prod
import TauCeti.MeasureTheory.Measure.MutuallySingular

/-!
# The Rényi divergence of order `1/2` and testing from independent observations

For probability measures `P` and `Q` with Hellinger affinity `ρ = hellingerAffinity P Q` and squared
Hellinger distance `h = sqHellinger P Q = 2 (1 - ρ)`, the Rényi divergence of order `1/2` is

```text
R = renyiDiv (1 / 2) P Q = -2 log ρ = -2 log (1 - h / 2),
```

when `P` and `Q` are not mutually singular, and `R = ∞` when they are. Since `-log ρ ≥ 1 - ρ`, it is
at least `h`.

The overlap `1 - tvDist P Q / 2` is the least sum of the two error probabilities of a test between
`P` and `Q`. Le Cam's inequalities compare it with `ρ`. If `¬P ⟂ₘ Q`, then `R` is finite and
`ρ = exp (-R / 2)`, for the real value of `R`. The divergence is additive over products, so in this
case, for `n` independent observations and the real value of `R`,

```text
exp (-n R) / 2 ≤ 1 - √(1 - exp (-n R)) ≤ 1 - tvDist (P^n) (Q^n) / 2 ≤ exp (-n R / 2).
```

If moreover `P ≠ Q`, then `R > 0`, and the error of the best test decays exponentially in the number
of observations, at a rate between `R / 2` and `R`. If `P` and `Q` are mutually singular, the
overlap is `0` as soon as `n ≥ 1`. The real value of `R = ∞` is `0`, so the lower bounds need the
hypothesis `¬P ⟂ₘ Q`, while the upper bound is then the trivial bound `1`.

## Main results

* `TauCeti.toReal_renyiDiv_one_half`, `TauCeti.renyiDiv_one_half_of_not_mutuallySingular`:
  the divergence of order `1/2` is `-2 log (1 - h / 2)`.
* `TauCeti.exp_neg_toReal_renyiDiv_one_half_div_two`, `TauCeti.exp_neg_toReal_renyiDiv_one_half`:
  if `¬P ⟂ₘ Q`, then `exp (-R / 2)` is the Hellinger affinity and `exp (-R)` is its square, for the
  real value of `R`.
* `TauCeti.ofReal_sqHellinger_le_renyiDiv_one_half`: `h ≤ R`.
* `TauCeti.one_sub_tvDist_div_two_le_exp_neg_renyiDiv_one_half_div_two`,
  `TauCeti.one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_div_two`,
  `TauCeti.half_exp_neg_renyiDiv_one_half_le`: bounds of the overlap of two laws.
* `TauCeti.one_sub_tvDist_pi_div_two_le_exp_neg_renyiDiv_one_half_div_two`,
  `TauCeti.one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_pi_div_two`,
  `TauCeti.half_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_pi_div_two`: the same bounds for
  independent observations.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.3, p. 86.

## Provenance

The statements are adapted from Statlib (<https://github.com/stat-lib/statlib>), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`Statlib/Divergence/Hellinger/Renyi.lean` and `Statlib/Divergence/Hellinger/Prod.lean` by Rémy
Degenne, declarations `toReal_renyiDiv_inv_two`, `renyiDiv_inv_two_of_not_mutuallySingular`,
`exp_neg_toReal_renyiDiv_inv_two_div_two`, `two_mul_sqHellinger_le_renyiDiv_inv_two`,
`one_sub_tvDist_pi_div_two_le_exp`, `one_sub_sqrt_one_sub_exp_le_one_sub_tvDist_pi_div_two` and
`exp_neg_div_two_le_one_sub_tvDist_pi_div_two`. The squared Hellinger distance there is half of
`TauCeti.sqHellinger`.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- The Rényi divergence of order `1/2` of probability measures, as a real number, is `-2 log` of
their Hellinger affinity. If they are mutually singular, both sides are `0`, while the divergence
is `∞`. -/
theorem toReal_renyiDiv_one_half_eq_neg_two_mul_log_hellingerAffinity :
    (renyiDiv (1 / 2) P Q).toReal = -2 * log (hellingerAffinity P Q) := by
  rw [toReal_renyiDiv (by norm_num), ← hellingerAffinity_eq_toReal_hellingerIntegral]
  ring

/-- **Rényi divergence of order `1/2` and squared Hellinger distance.** For probability measures,
the real value of the divergence of order `1/2` is `-2 log (1 - h / 2)`, with `h = sqHellinger P Q`.
If they are mutually singular, both sides are `0`, while the divergence is `∞`. -/
theorem toReal_renyiDiv_one_half :
    (renyiDiv (1 / 2) P Q).toReal = -2 * log (1 - sqHellinger P Q / 2) := by
  rw [toReal_renyiDiv_one_half_eq_neg_two_mul_log_hellingerAffinity, sqHellinger_def]
  ring_nf

/-- For probability measures that are not mutually singular, the Rényi divergence of order `1/2` is
`-2 log (1 - h / 2)`, with `h = sqHellinger P Q`. For mutually singular measures it is `∞`. -/
theorem renyiDiv_one_half_of_not_mutuallySingular (h : ¬P ⟂ₘ Q) :
    renyiDiv (1 / 2) P Q = ENNReal.ofReal (-2 * log (1 - sqHellinger P Q / 2)) := by
  rw [← toReal_renyiDiv_one_half, ENNReal.ofReal_toReal
    ((renyiDiv_eq_top_iff_mutuallySingular (by norm_num) (by norm_num)).not.2 h)]

/-- For probability measures that are not mutually singular, `exp (-R / 2)` is the Hellinger
affinity, where `R` is the real value of the Rényi divergence of order `1/2`. -/
theorem exp_neg_toReal_renyiDiv_one_half_div_two (h : ¬P ⟂ₘ Q) :
    exp (-(renyiDiv (1 / 2) P Q).toReal / 2) = hellingerAffinity P Q := by
  rw [toReal_renyiDiv_one_half_eq_neg_two_mul_log_hellingerAffinity]
  convert exp_log (hellingerAffinity_pos_iff.2 h) using 2
  ring

/-- For probability measures that are not mutually singular, `exp (-R)` is the square of the
Hellinger affinity, where `R` is the real value of the Rényi divergence of order `1/2`. -/
theorem exp_neg_toReal_renyiDiv_one_half (h : ¬P ⟂ₘ Q) :
    exp (-(renyiDiv (1 / 2) P Q).toReal) = hellingerAffinity P Q ^ 2 := by
  rw [← exp_neg_toReal_renyiDiv_one_half_div_two h, exp_half, sq_sqrt (exp_pos _).le]

/-- For probability measures, the squared Hellinger distance `sqHellinger P Q`, in `[0, 2]`, is at
most the Rényi divergence of order `1/2`. -/
theorem ofReal_sqHellinger_le_renyiDiv_one_half :
    ENNReal.ofReal (sqHellinger P Q) ≤ renyiDiv (1 / 2) P Q := by
  convert ofReal_hellingerIntegral_sub_one_div_le_renyiDiv (P := P) (Q := Q)
    (α := 1 / 2) (by norm_num) using 2
  rw [sqHellinger_def, hellingerAffinity_eq_toReal_hellingerIntegral]
  ring

section Testing

/-! ### Bounds of the overlap -/

/-- For probability measures `P` and `Q`, the overlap `1 - tvDist P Q / 2` is at most
`exp (-R / 2)`, where `R` is the real value of the Rényi divergence of order `1/2`. -/
theorem one_sub_tvDist_div_two_le_exp_neg_renyiDiv_one_half_div_two :
    1 - tvDist P Q / 2 ≤ exp (-(renyiDiv (1 / 2) P Q).toReal / 2) := by
  by_cases h : P ⟂ₘ Q
  · rw [(renyiDiv_eq_top_iff_mutuallySingular (by norm_num) (by norm_num)).2 h]
    simpa using div_nonneg (tvDist_nonneg (μ := P) (ν := Q)) zero_le_two
  · rw [exp_neg_toReal_renyiDiv_one_half_div_two h]
    linarith [(sqHellinger_le_tvDist_le (P := P) (Q := Q)).1, sqHellinger_def P Q]

/-- For probability measures `P` and `Q` that are not mutually singular, the overlap
`1 - tvDist P Q / 2` is at least `1 - √(1 - exp (-R))`, where `R` is the real value of the Rényi
divergence of order `1/2`. -/
theorem one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_div_two (h : ¬P ⟂ₘ Q) :
    1 - √(1 - exp (-(renyiDiv (1 / 2) P Q).toReal)) ≤ 1 - tvDist P Q / 2 := by
  rw [exp_neg_toReal_renyiDiv_one_half h]
  gcongr
  exact le_sqrt_of_sq_le
    (by linarith [sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)])

/-- For probability measures `P` and `Q` that are not mutually singular, the overlap
`1 - tvDist P Q / 2` is at least `exp (-R) / 2`, where `R` is the real value of the Rényi divergence
of order `1/2`. This is weaker than
`TauCeti.one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_div_two`. -/
theorem half_exp_neg_renyiDiv_one_half_le (h : ¬P ⟂ₘ Q) :
    exp (-(renyiDiv (1 / 2) P Q).toReal) / 2 ≤ 1 - tvDist P Q / 2 := by
  rw [exp_neg_toReal_renyiDiv_one_half h]
  linarith [sq_hellingerAffinity_le_two_sub_tvDist (P := P) (Q := Q)]

/-! ### Independent observations -/

variable (ι : Type*) [Fintype ι]

/-- **Upper bound for testing with `n` observations.** For probability measures `P` and `Q` and `n`
independent observations, indexed by `ι`, the overlap `1 - tvDist (P^n) (Q^n) / 2` is at most
`exp (-n R / 2)`, where `R` is the real value of the Rényi divergence of order `1/2`. -/
theorem one_sub_tvDist_pi_div_two_le_exp_neg_renyiDiv_one_half_div_two :
    1 - tvDist (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) / 2 ≤
      exp (-(Fintype.card ι * (renyiDiv (1 / 2) P Q).toReal) / 2) := by
  simpa [renyiDiv_pi_const] using one_sub_tvDist_div_two_le_exp_neg_renyiDiv_one_half_div_two
    (P := Measure.pi fun _ : ι ↦ P) (Q := Measure.pi fun _ : ι ↦ Q)

/-- For probability measures `P` and `Q` that are not mutually singular and `n` independent
observations, indexed by `ι`, the overlap `1 - tvDist (P^n) (Q^n) / 2` is at least
`1 - √(1 - exp (-n R))`, where `R` is the real value of the Rényi divergence of order `1/2`. -/
theorem one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_pi_div_two (h : ¬P ⟂ₘ Q) :
    1 - √(1 - exp (-(Fintype.card ι * (renyiDiv (1 / 2) P Q).toReal))) ≤
      1 - tvDist (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) / 2 := by
  simpa [renyiDiv_pi_const] using
    one_sub_sqrt_one_sub_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_div_two
    (P := Measure.pi fun _ : ι ↦ P) (Q := Measure.pi fun _ : ι ↦ Q)
    (by simp [h])

/-- **Lower bound for testing with `n` observations.** For probability measures `P` and `Q` that are
not mutually singular and `n` independent observations, indexed by `ι`, the overlap
`1 - tvDist (P^n) (Q^n) / 2` is at least `exp (-n R) / 2`, where `R` is the real value of the Rényi
divergence of order `1/2`. -/
theorem half_exp_neg_renyiDiv_one_half_le_one_sub_tvDist_pi_div_two (h : ¬P ⟂ₘ Q) :
    exp (-(Fintype.card ι * (renyiDiv (1 / 2) P Q).toReal)) / 2 ≤
      1 - tvDist (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ Q) / 2 := by
  simpa [renyiDiv_pi_const] using half_exp_neg_renyiDiv_one_half_le
    (P := Measure.pi fun _ : ι ↦ P) (Q := Measure.pi fun _ : ι ↦ Q)
    (by simp [h])

end Testing

end TauCeti
