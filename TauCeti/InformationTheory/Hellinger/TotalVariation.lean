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
`∫ min p q = 1 - tvDist P Q / 2`. Since `tvDist P Q / 2 ≤ 1`, it gives `ρ² ≤ 2 - tvDist P Q`:
half the squared affinity bounds the overlap `1 - tvDist P Q / 2` of the two laws, that is, the
least total error of a test between them, from below.

## Main results

* `TauCeti.sq_hellingerAffinity_add_sq_tvDist_div_two_le_one`: Le Cam's inequality
  `ρ² + (tvDist P Q / 2)² ≤ 1`;
* `TauCeti.sq_hellingerAffinity_le_two_sub_tvDist`: its consequence `ρ² ≤ 2 - tvDist P Q`.
* `TauCeti.sq_one_sub_sqHellinger_le_integral_min`: Le Cam's lower bound
  `½ (1 - h² / 2)² ≤ ∫ min (dP/dν) (dQ/dν) dν` of the overlap, `ν = P + Q`, for the squared
  Hellinger distance `h² = sqHellinger P Q` (in `[0, 2]`, not halved).
* `TauCeti.sqHellinger_le_tvDist_le`: Le Cam's inequalities `h² ≤ tvDist P Q ≤ √(h² (4 - h²))`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemmas 2.3 and 2.4,
  pp. 86–87.
-/

public section

open MeasureTheory Real

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {P Q : Measure α}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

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
  · have hP := Measure.absolutelyContinuous_self_add P Q
    have hQ := Measure.absolutelyContinuous_add_self P Q
    rw [sqHellinger_eq_integral hP hQ, tvDist_eq_integral_abs_rnDeriv_sub_rnDeriv hP hQ]
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
      (ae_of_all _ fun x ↦ ?_)
    -- `(√a - √b)² ≤ |√a - √b| (√a + √b) = |a - b|` for `a, b ≥ 0`.
    set a := (P.rnDeriv (P + Q) x).toReal
    set b := (Q.rnDeriv (P + Q) x).toReal
    have hs := sqrt_nonneg a
    have ht := sqrt_nonneg b
    calc (√a - √b) ^ 2 = |√a - √b| * |√a - √b| := by rw [abs_mul_abs_self, sq]
      _ ≤ |√a - √b| * (√a + √b) := by
          gcongr; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      _ = |a - b| := by
          -- Difference of squares, then `√a ^ 2 = a` and `√b ^ 2 = b`.
          rw [← abs_of_nonneg (add_nonneg hs ht), ← abs_mul,
            show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring,
            sq_sqrt ENNReal.toReal_nonneg, sq_sqrt ENNReal.toReal_nonneg]
  · have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [sqHellinger_def]
    nlinarith [h]

end TauCeti
