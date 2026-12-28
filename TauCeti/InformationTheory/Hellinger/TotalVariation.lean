/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv

/-!
# Le Cam's inequalities between the Hellinger and total variation distances

For probability measures `P` and `Q` with Hellinger affinity `ρ = hellingerAffinity P Q`,
*Le Cam's inequality* states

```text
ρ² + (tvDist P Q / 2)² ≤ 1.
```

With densities `p` and `q` relative to `P + Q`, it is the Cauchy–Schwarz inequality applied to
`√(min p q) · √(max p q) = √(p q)`, together with Scheffé's identity
`∫ min p q = 1 - tvDist P Q / 2`. It holds for finite measures of any mass, with the square of the
average mass `(P univ + Q univ) / 2` in place of `1`.

For probability measures, since `tvDist P Q / 2 ≤ 1`, it gives `ρ² ≤ 2 - tvDist P Q`:
half the squared affinity bounds the overlap `1 - tvDist P Q / 2` of the two laws, that is, the
least total error of a test between them, from below.

## Main results

* `TauCeti.sq_hellingerAffinity_add_sq_tvDist_div_two_le`: Le Cam's inequality for finite measures,
  `ρ² + (tvDist P Q / 2)² ≤ ((P univ + Q univ) / 2)²`;
* `TauCeti.measureReal_univ_add_sub_two_mul_hellingerAffinity_le_tvDist`: for finite measures,
  `P univ + Q univ - 2 ρ ≤ tvDist P Q`;
* `TauCeti.sq_hellingerAffinity_add_sq_tvDist_div_two_le_one`: Le Cam's inequality
  `ρ² + (tvDist P Q / 2)² ≤ 1`;
* `TauCeti.sq_hellingerAffinity_le_two_sub_tvDist`: its consequence `ρ² ≤ 2 - tvDist P Q`.
* `TauCeti.sq_one_sub_sqHellinger_le_integral_min`: Le Cam's lower bound
  `½ (1 - h² / 2)² ≤ ∫ min (dP/dν) (dQ/dν) dν` of the overlap, `ν = P + Q`, for the squared
  Hellinger distance `h² = sqHellinger P Q` (in `[0, 2]`, not halved).
* `TauCeti.sqHellinger_le_tvDist_le`: Le Cam's inequalities `h² ≤ tvDist P Q ≤ √(h² (4 - h²))`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.3, p. 86.

## Provenance

The two inequalities for finite measures are, in terms of the affinity, the statements
`tvDist_sq_le_four_mul_sqHellinger_mul` and `toReal_sqHellinger_le_tvDist_div_two` of
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`Statlib/Divergence/Hellinger/TotalVariation.lean` by Rémy Degenne. The proofs here are different.
-/

public section

open MeasureTheory Real

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}

section FiniteMeasure

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- **Le Cam's inequality for finite measures.** The squared Hellinger affinity and the square of
half the total variation distance add up to at most the square of the average mass. With
`h = P univ + Q univ - 2 * hellingerAffinity P Q`, which is `∫ (√p - √q)²` for densities `p` and
`q`, this reads `tvDist P Q ^ 2 ≤ h * (2 * P univ + 2 * Q univ - h)`. -/
theorem sq_hellingerAffinity_add_sq_tvDist_div_two_le :
    hellingerAffinity P Q ^ 2 + (tvDist P Q / 2) ^ 2 ≤
      ((P.real Set.univ + Q.real Set.univ) / 2) ^ 2 := by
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
  -- The overlap `∫ min p q` is `(P univ + Q univ - tvDist P Q) / 2`, and `∫ min p q + ∫ max p q` is
  -- `P univ + Q univ`.
  have hmin : tvDist P Q = P.real Set.univ + Q.real Set.univ - 2 * ∫ x, min (p x) (q x) ∂ν :=
    tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv hP hQ
  have hinf : Integrable (fun x ↦ min (p x) (q x)) ν := hp.inf hq
  have hsup : Integrable (fun x ↦ max (p x) (q x)) ν := hp.sup hq
  have hsum : ∫ x, min (p x) (q x) ∂ν + ∫ x, max (p x) (q x) ∂ν =
      P.real Set.univ + Q.real Set.univ := by
    rw [← integral_add hinf hsup]
    simp only [min_add_max]
    rw [integral_add hp hq, Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ]
  rw [hA, hmin, ← hsum]
  linear_combination hcs

/-- For finite measures, the total variation distance is at least
`P univ + Q univ - 2 * hellingerAffinity P Q`, which is `∫ (√p - √q)²` for densities `p` and `q`. -/
theorem measureReal_univ_add_sub_two_mul_hellingerAffinity_le_tvDist :
    P.real Set.univ + Q.real Set.univ - 2 * hellingerAffinity P Q ≤ tvDist P Q := by
  rw [tvDist_eq_measureReal_univ_add_sub_two_mul_integral_min_rnDeriv
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_add_self P Q),
    hellingerAffinity_def]
  have hp : Integrable (fun x ↦ (P.rnDeriv (P + Q) x).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  have hq : Integrable (fun x ↦ (Q.rnDeriv (P + Q) x).toReal) (P + Q) :=
    Measure.integrable_toReal_rnDeriv
  have hmin : Integrable (fun x ↦ min (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal)
      (P + Q) := hp.inf hq
  have hsqrt := Measure.integrable_sqrt_toReal_rnDeriv_mul P Q (P + Q)
  have hle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ √(a * b) := by
    rw [← min_mul_max a b]
    exact Real.le_sqrt_of_sq_le
      ((sq _).trans_le (mul_le_mul_of_nonneg_left min_le_max (le_min ha hb)))
  gcongr
  exact fun x ↦ hle ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end FiniteMeasure

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **Le Cam's inequality.** For probability measures, the squared Hellinger affinity and the
square of half the total variation distance add up to at most `1`. Equivalently, for the squared
Hellinger distance `h² = sqHellinger P Q`, `tvDist P Q ≤ √(h² (4 - h²))`. -/
theorem sq_hellingerAffinity_add_sq_tvDist_div_two_le_one :
    hellingerAffinity P Q ^ 2 + (tvDist P Q / 2) ^ 2 ≤ 1 := by
  have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le (P := P) (Q := Q)
  norm_num at h
  exact h

/-- Le Cam's lower bound on the overlap: for probability measures, the squared Hellinger affinity
is at most `2 - tvDist P Q`, so half of it is at most the overlap `1 - tvDist P Q / 2`. -/
theorem sq_hellingerAffinity_le_two_sub_tvDist :
    hellingerAffinity P Q ^ 2 ≤ 2 - tvDist P Q := by
  have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)
  nlinarith [tvDist_nonneg (μ := P) (ν := Q), tvDist_div_two_le_one (μ := P) (ν := Q)]

/-- **Le Cam's lower bound of the overlap.** For probability measures `P` and `Q`, with
`ν = P + Q`, `½ (1 - sqHellinger P Q / 2)² ≤ ∫ min (dP/dν) (dQ/dν) dν`. -/
theorem sq_one_sub_sqHellinger_le_integral_min :
    (1 - sqHellinger P Q / 2) ^ 2 / 2 ≤
      ∫ x, min (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal ∂(P + Q) := by
  -- Since `sqHellinger P Q = 2 (1 - ρ)` with `ρ` the affinity, `1 - sqHellinger P Q / 2 = ρ`;
  -- rewriting to `ρ` exposes the left side of Le Cam's bound `ρ² ≤ 2 - tvDist P Q`.
  rw [integral_min_rnDeriv_eq_one_sub_tvDist_div_two (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), sqHellinger_def,
    show 1 - 2 * (1 - hellingerAffinity P Q) / 2 = hellingerAffinity P Q by ring]
  linarith [sq_hellingerAffinity_le_two_sub_tvDist (P := P) (Q := Q)]

/-- **Le Cam's inequalities.** For probability measures `P` and `Q`, the squared Hellinger
distance is at most the total variation distance, which is at most
`√(sqHellinger P Q * (4 - sqHellinger P Q))`. -/
theorem sqHellinger_le_tvDist_le :
    sqHellinger P Q ≤ tvDist P Q ∧
      tvDist P Q ≤ √(sqHellinger P Q * (4 - sqHellinger P Q)) := by
  refine ⟨?_, ?_⟩
  · have h := measureReal_univ_add_sub_two_mul_hellingerAffinity_le_tvDist (P := P) (Q := Q)
    rw [probReal_univ, probReal_univ] at h
    rw [sqHellinger_def]
    linarith
  · have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [sqHellinger_def]
    nlinarith [h]

end TauCeti
