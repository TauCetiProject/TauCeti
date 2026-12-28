/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.RenyiDivergence.Basic
import TauCeti.InformationTheory.Hellinger.Bernoulli

/-!
# The Rényi divergence of Bernoulli laws

Let `x` and `y` be two points separated by a measurable set. The Rényi divergence of order `α` of
the Bernoulli law `Ber(x, y, p)` from `Ber(x, y, q)` is

```text
log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) / (α - 1).
```

For `0 < α < 1` this holds unless one of the laws is `δ_x` and the other is `δ_y`; in that case the
divergence is `∞`, while the formula gives `0`, from `Real.log 0 = 0`. For `α > 1` it holds for a
reference parameter `q ∈ (0, 1)`.

## Main results

* `TauCeti.renyiDiv_bernoulliMeasure`: the divergence of order `α ∈ (0, 1)`.
* `TauCeti.toReal_renyiDiv_bernoulliMeasure`: its real value, for all parameters.
* `TauCeti.renyiDiv_bernoulliMeasure_of_one_lt`: the divergence of order `α > 1`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459.

## Provenance

The formula for orders in `(0, 1)` is adapted from Statlib
(<https://github.com/stat-lib/statlib>), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2026 Rémy Degenne: file `Statlib/Divergence/Renyi/Bernoulli.lean` by
Rémy Degenne, declaration `renyiDiv_bernoulliMeasure`, there for `q ∈ (0, 1)`. The proof here is
different: it goes through the Hellinger integral of the two laws.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {x y : X} {s : Set X}

/-- **Rényi divergence of Bernoulli laws**, for an order `α ∈ (0, 1)`. If a measurable set `s`
contains `x` but not `y` (for instance `s = {x}` when `x ≠ y` and singletons are measurable), then
the divergence of `Ber(x, y, p)` from `Ber(x, y, q)` is
`log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) / (α - 1)`, unless one parameter is `0`
and the other is `1`. In the excluded case the laws are mutually singular and the divergence
is `∞`. -/
theorem renyiDiv_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {p q : I} (hpq : ¬(p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0)) :
    renyiDiv α Ber(x, y, p) Ber(x, y, q) = ENNReal.ofReal
      (Real.log ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α)) /
        (α - 1)) := by
  rw [← mutuallySingular_bernoulliMeasure_iff hs hx hy,
    ← hellingerIntegral_eq_zero_iff hα0 hα1] at hpq
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top hpq
      (hellingerIntegral_lt_top hα0.le hα1.le).ne,
    toReal_hellingerIntegral_bernoulliMeasure hs hx hy hα0.le hα1.le]

/-- For an order `α ∈ (0, 1)`, the real value of the Rényi divergence of `Ber(x, y, p)` from
`Ber(x, y, q)` is `log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) / (α - 1)`, for all
parameters. If one parameter is `0` and the other is `1`, both sides are `0`, while the divergence
is `∞`. -/
theorem toReal_renyiDiv_bernoulliMeasure (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (p q : I) :
    (renyiDiv α Ber(x, y, p) Ber(x, y, q)).toReal =
      Real.log ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α)) /
        (α - 1) := by
  rw [toReal_renyiDiv hα0.le, toReal_hellingerIntegral_bernoulliMeasure hs hx hy hα0.le hα1.le]

/-- For an order `α > 1` and a reference parameter `q ∈ (0, 1)`, the Rényi divergence of
`Ber(x, y, p)` from `Ber(x, y, q)` is
`log (p ^ α * q ^ (1 - α) + (1 - p) ^ α * (1 - q) ^ (1 - α)) / (α - 1)`. -/
theorem renyiDiv_bernoulliMeasure_of_one_lt (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s)
    {α : ℝ} (hα : 1 < α) (p : I) {q : I} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    renyiDiv α Ber(x, y, p) Ber(x, y, q) = ENNReal.ofReal
      (Real.log ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α)) /
        (α - 1)) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα.le
  have hp : 0 ≤ (1 - p : ℝ) := unitInterval.one_sub_nonneg p
  have hq : 0 < (q : ℝ) := unitInterval.pos_iff_ne_zero.2 hq0
  have hq' : 0 < (1 - q : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 hq1)
  have hH : hellingerIntegral α Ber(x, y, p) Ber(x, y, q) = ENNReal.ofReal
      ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α) + (1 - p : ℝ) ^ α * (1 - q : ℝ) ^ (1 - α)) := by
    rw [hellingerIntegral_bernoulliMeasure hs hx hy, ENNReal.ofReal_rpow_of_nonneg p.property.1 hα0,
      ENNReal.ofReal_rpow_of_nonneg hp hα0, ENNReal.ofReal_rpow_of_pos hq,
      ENNReal.ofReal_rpow_of_pos hq', ← ENNReal.ofReal_mul (Real.rpow_nonneg p.property.1 _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hp _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg p.property.1 _) (Real.rpow_nonneg hq.le _))
        (mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hq'.le _))]
  have h0 : hellingerIntegral α Ber(x, y, p) Ber(x, y, q) ≠ 0 :=
    (hellingerIntegral_eq_zero_iff_of_one_le hα.le).not.2 (IsProbabilityMeasure.ne_zero _)
  rw [renyiDiv_eq_of_hellingerIntegral_ne_zero_ne_top h0 (hH ▸ ENNReal.ofReal_ne_top), hH,
    ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (hH ▸ pos_iff_ne_zero.2 h0)).le]

end TauCeti
