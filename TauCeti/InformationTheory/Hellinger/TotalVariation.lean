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
# Le Cam's inequality between the Hellinger affinity and total variation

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

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.3, p. 86.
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

end TauCeti
