/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.InformationTheory.Hellinger.TotalVariation
import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.RNDeriv

/-!
# Le Cam's inequalities and the Hellinger–Kullback–Leibler bound

For probability measures `P` and `Q`, write `h² = sqHellinger P Q` (in `[0, 2]`, not halved) and
`tvDist P Q` for Mathlib's total variation distance (in `[0, 2]`). Le Cam's inequalities compare
the two distances, and bound the overlap `∫ min (dP/dν) (dQ/dν) dν = 1 - tvDist P Q / 2`,
`ν = P + Q`, from below:

```text
h² ≤ tvDist P Q ≤ √(h² (4 - h²)),        ½ (1 - h² / 2)² ≤ ∫ min (dP/dν) (dQ/dν) dν.
```

The squared Hellinger distance is also at most the Kullback–Leibler divergence.

## Main results

* `TauCeti.sq_one_sub_sqHellinger_le_integral_min`: Le Cam's lower bound of the overlap.
* `TauCeti.sqHellinger_le_tvDist_le`: `h² ≤ tvDist P Q ≤ √(h² (4 - h²))`.
* `TauCeti.ofReal_sqHellinger_le_klDiv`: `ENNReal.ofReal h² ≤ klDiv P Q`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemmas 2.3 and 2.4,
  pp. 86–87.
-/

public section

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- **Le Cam's lower bound of the overlap.** For probability measures `P` and `Q`, with
`ν = P + Q`, `½ (1 - sqHellinger P Q / 2)² ≤ ∫ min (dP/dν) (dQ/dν) dν`. -/
theorem sq_one_sub_sqHellinger_le_integral_min (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (1 - sqHellinger P Q / 2) ^ 2 / 2 ≤
      ∫ x, min (P.rnDeriv (P + Q) x).toReal (Q.rnDeriv (P + Q) x).toReal ∂(P + Q) := by
  rw [integral_min_rnDeriv_eq_one_sub_tvDist_div_two (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), sqHellinger_def,
    show 1 - 2 * (1 - hellingerAffinity P Q) / 2 = hellingerAffinity P Q by ring]
  linarith [sq_hellingerAffinity_le_two_sub_tvDist (P := P) (Q := Q)]

/-- **Le Cam's inequalities.** For probability measures `P` and `Q`, the squared Hellinger
distance is at most the total variation distance, which is at most
`√(sqHellinger P Q * (4 - sqHellinger P Q))`. -/
theorem sqHellinger_le_tvDist_le (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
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
          rw [← abs_of_nonneg (add_nonneg hs ht), ← abs_mul,
            show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring,
            sq_sqrt ENNReal.toReal_nonneg, sq_sqrt ENNReal.toReal_nonneg]
  · have h := sq_hellingerAffinity_add_sq_tvDist_div_two_le_one (P := P) (Q := Q)
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [sqHellinger_def]
    nlinarith [h]

/-- **Hellinger and Kullback–Leibler.** For probability measures `P` and `Q`, the squared
Hellinger distance is at most the Kullback–Leibler divergence. -/
theorem ofReal_sqHellinger_le_klDiv (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ENNReal.ofReal (sqHellinger P Q) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · simp [h]
  -- `exp (-k / 2) ≤ ρ` and `1 - k / 2 ≤ exp (-k / 2)` give `2 (1 - ρ) ≤ k`.
  have hρ := exp_neg_toReal_klDiv_div_two_le_hellingerAffinity (P := P) (Q := Q) h
  rw [← ENNReal.ofReal_toReal h, sqHellinger_def]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [add_one_le_exp (-(klDiv P Q).toReal / 2)]

end TauCeti
