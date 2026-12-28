/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.Hellinger.Basic

/-!
# The Hellinger integral of Bernoulli laws

Let `x` and `y` be two points separated by a measurable set. The Bernoulli laws `Ber(x, y, p)` and
`Ber(x, y, q)`, with masses `p` and `q` at `x`, have Hellinger integral of order `α`

```text
p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α).
```

In `ℝ≥0∞` this holds for every real order `α` and all `p, q ∈ [0, 1]`. For `0 ≤ α ≤ 1` both terms
are finite, and the formula holds in `ℝ` as well. At order `1/2` it gives the Hellinger affinity
`√(p q) + √((1 - p) (1 - q))`, which vanishes only when one law is `δ_x` and the other is `δ_y`.

The points are separated as soon as `x ≠ y` and singletons are measurable, with the set `{x}`.

## Main results

* `TauCeti.hellingerIntegral_bernoulliMeasure`: the Hellinger integral of two Bernoulli laws, in
  `ℝ≥0∞`, for every real order.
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

/-- The integral of a measurable function against `δ_x + δ_y` is the sum of its values at `x` and
`y`. -/
private lemma lintegral_dirac_add_dirac {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(Measure.dirac x + Measure.dirac y) = f x + f y := by
  rw [lintegral_add_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf]

/-- If a measurable set `s` contains `x` but not `y`, then `Ber(x, y, p)` has density `p` on `s` and
`1 - p` outside `s` with respect to `δ_x + δ_y`. -/
private lemma bernoulliMeasure_eq_withDensity [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (hx : x ∈ s) (hy : y ∉ s) (p : I) :
    Ber(x, y, p) = (Measure.dirac x + Measure.dirac y).withDensity
      (fun z ↦ if z ∈ s then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
  have hm : Measurable (fun z ↦ if z ∈ s then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) :=
    Measurable.ite hs measurable_const measurable_const
  have hp : ENNReal.ofReal p = unitInterval.toNNReal p := by
    rw [← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  have hp' : ENNReal.ofReal (1 - p) = unitInterval.toNNReal (σ p) := by
    rw [← unitInterval.coe_symm_eq, ← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  ext t ht
  rw [withDensity_apply _ ht, ← lintegral_indicator ht,
    lintegral_dirac_add_dirac (hm.indicator ht), bernoulliMeasure_def, hp, hp',
    add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ ht,
    Measure.dirac_apply' _ ht]
  by_cases hxt : x ∈ t <;> by_cases hyt : y ∈ t <;> simp [hx, hy, hxt, hyt, ENNReal.smul_def]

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
  rw [hellingerIntegral_eq_lintegral_of_eq_withDensity (bernoulliMeasure_eq_withDensity hs hx hy p)
      (bernoulliMeasure_eq_withDensity hs hx hy q) (hm p).aemeasurable (hm q).aemeasurable]
  refine (lintegral_dirac_add_dirac (((hm p).pow_const _).mul ((hm q).pow_const _))).trans ?_
  simp [hx, hy]

/-- For an order `α ∈ [0, 1]`, the real value of the Hellinger integral of two Bernoulli laws is
`p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)`, with real powers. -/
theorem toReal_hellingerIntegral_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p q : I) :
    (hellingerIntegral α Ber(x, y, p) Ber(x, y, q)).toReal =
      (p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α) := by
  have hfin (a b : ℝ) : ENNReal.ofReal a ^ α * ENNReal.ofReal b ^ (1 - α) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα0 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hα1) ENNReal.ofReal_ne_top)
  rw [hellingerIntegral_bernoulliMeasure hs hx hy, ENNReal.toReal_add (hfin _ _) (hfin _ _)]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal p.property.1,
    ENNReal.toReal_ofReal q.property.1, ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg p),
    ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg q)]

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
  rw [← hellingerAffinity_eq_zero_iff, hellingerAffinity_bernoulliMeasure hs hx hy,
    add_eq_zero_iff_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (mul_nonneg p.property.1 q.property.1),
    Real.sqrt_eq_zero
      (mul_nonneg (unitInterval.one_sub_nonneg p) (unitInterval.one_sub_nonneg q)),
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    eq_comm (a := (1 : ℝ))]
  simp only [Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]
  constructor
  · rintro ⟨rfl | rfl, h | h⟩ <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end TauCeti
