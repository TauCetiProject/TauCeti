/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# The Hellinger integral of Bernoulli laws

Let `x` and `y` be two points separated by a measurable set. The Bernoulli laws `Ber(x, y, p)` and
`Ber(x, y, q)`, with masses `p` and `q` at `x`, have Hellinger integral of order `α`

```text
p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α).
```

In `ℝ≥0∞` this holds for every real order `α` and all `p, q ∈ [0, 1]`. The formula holds in `ℝ` as
well whenever the integral is finite, in particular for `0 ≤ α ≤ 1`. At order `1/2` it gives the
Hellinger affinity `√(p q) + √((1 - p) (1 - q))`, which vanishes only when one law is `δ_x` and the
other is `δ_y`.

The points are separated as soon as `x ≠ y` and singletons are measurable, with the set `{x}`.

## Main results

* `TauCeti.hellingerIntegral_bernoulliMeasure`: the Hellinger integral of two Bernoulli laws, in
  `ℝ≥0∞`, for every real order.
* `TauCeti.toReal_hellingerIntegral_bernoulliMeasure_of_ne_top`: its real value, for every real
  order, when the integral is finite.
* `TauCeti.toReal_hellingerIntegral_bernoulliMeasure`: its real value, for orders in `[0, 1]`.
* `TauCeti.hellingerAffinity_bernoulliMeasure`, `TauCeti.sqHellinger_bernoulliMeasure`: the
  Hellinger affinity and the squared Hellinger distance of two Bernoulli laws.
* `TauCeti.mutuallySingular_bernoulliMeasure_iff`: two Bernoulli laws on the same points are
  mutually singular exactly when their parameters are `0` and `1`, in either order.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {x y : X} {s : Set X}

/-- **Hellinger integral of Bernoulli laws.** If a measurable set `s` contains `x` but not `y` (for
instance `s = {x}` when `x ≠ y` and singletons are measurable), then the Hellinger integral of order
`α` of the laws `Ber(x, y, p)` and `Ber(x, y, q)` is
`p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)`, for every real `α`. The powers are those of
`ℝ≥0∞`, where a negative power of `0` is `∞`, and `0 * ∞ = 0`. -/
theorem hellingerIntegral_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    (α : ℝ) (p q : I) :
    hellingerIntegral α Ber(x, y, p) Ber(x, y, q) =
      ENNReal.ofReal p ^ α * ENNReal.ofReal q ^ (1 - α) +
        ENNReal.ofReal (1 - p) ^ α * ENNReal.ofReal (1 - q) ^ (1 - α) := by
  classical
  have hm (r : I) :
      Measurable (fun z ↦ if z ∈ s then ENNReal.ofReal r else ENNReal.ofReal (1 - r)) :=
    Measurable.ite hs measurable_const measurable_const
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity
      (Probability.bernoulliMeasure_eq_withDensity hs hx hy p)
      (Probability.bernoulliMeasure_eq_withDensity hs hx hy q)
      (hm p).aemeasurable (hm q).aemeasurable, lintegral_add_measure]
  have hf := ((hm p).pow_const α).mul ((hm q).pow_const (1 - α))
  refine (congrArg₂ (· + ·) (lintegral_dirac' x hf) (lintegral_dirac' y hf)).trans ?_
  simp [hx, hy]

/-- When the Hellinger integral of order `α` of two Bernoulli laws is finite, its real value is
`p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)`, with real powers. -/
theorem toReal_hellingerIntegral_bernoulliMeasure_of_ne_top (hs : MeasurableSet s) (hx : x ∈ s)
    (hy : y ∉ s) {α : ℝ} {p q : I} (h : hellingerIntegral α Ber(x, y, p) Ber(x, y, q) ≠ ∞) :
    (hellingerIntegral α Ber(x, y, p) Ber(x, y, q)).toReal =
      (p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α) := by
  rw [hellingerIntegral_bernoulliMeasure hs hx hy] at h ⊢
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 h).1 (ENNReal.add_ne_top.1 h).2]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal q.property.1, ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg p),
    ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg q)]

/-- For an order `α ∈ [0, 1]`, the real value of the Hellinger integral of two Bernoulli laws is
`p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)`, with real powers. -/
theorem toReal_hellingerIntegral_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p q : I) :
    (hellingerIntegral α Ber(x, y, p) Ber(x, y, q)).toReal =
      (p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α) :=
  toReal_hellingerIntegral_bernoulliMeasure_of_ne_top hs hx hy
    (hellingerIntegral_lt_top hα0 hα1).ne

/-- The Hellinger affinity of the Bernoulli laws `Ber(x, y, p)` and `Ber(x, y, q)` is
`√(p q) + √((1 - p) (1 - q))`, when a measurable set contains `x` but not `y`. -/
theorem hellingerAffinity_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    (p q : I) :
    hellingerAffinity Ber(x, y, p) Ber(x, y, q) =
      √((p : ℝ) * q) + √((1 - p : ℝ) * (1 - q)) := by
  rw [hellingerAffinity_eq_toReal_hellingerIntegral,
    toReal_hellingerIntegral_bernoulliMeasure hs hx hy (by norm_num) (by norm_num),
    Real.sqrt_mul p.property.1, Real.sqrt_mul (unitInterval.one_sub_nonneg p)]
  simp only [Real.sqrt_eq_rpow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]

/-- The squared Hellinger distance of the Bernoulli laws `Ber(x, y, p)` and `Ber(x, y, q)` is
`2 (1 - √(p q) - √((1 - p) (1 - q)))`, when a measurable set contains `x` but not `y`. -/
theorem sqHellinger_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) (p q : I) :
    sqHellinger Ber(x, y, p) Ber(x, y, q) =
      2 * (1 - √((p : ℝ) * q) - √((1 - p : ℝ) * (1 - q))) := by
  rw [sqHellinger_def, hellingerAffinity_bernoulliMeasure hs hx hy, sub_sub]

/-- When a measurable set contains `x` but not `y`, the Bernoulli laws `Ber(x, y, p)` and
`Ber(x, y, q)` are mutually singular exactly when one of them is `δ_x` and the other is `δ_y`. -/
theorem mutuallySingular_bernoulliMeasure_iff (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    {p q : I} : Ber(x, y, p) ⟂ₘ Ber(x, y, q) ↔ p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by
  have h1 (r : I) : (1 - r : ℝ) = 0 ↔ r = 1 := by rw [sub_eq_zero, eq_comm, Set.Icc.coe_eq_one]
  rw [← hellingerAffinity_eq_zero_iff, hellingerAffinity_bernoulliMeasure hs hx hy,
    add_eq_zero_iff_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  simp only [Real.sqrt_eq_zero (mul_nonneg p.property.1 q.property.1), Real.sqrt_eq_zero
    (mul_nonneg (unitInterval.one_sub_nonneg p) (unitInterval.one_sub_nonneg q)), mul_eq_zero,
    Set.Icc.coe_eq_zero, h1]
  constructor
  · rintro ⟨rfl | rfl, h | h⟩ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end TauCeti
