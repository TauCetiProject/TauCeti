/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.Chebyshev.Integrability

/-!
# Starts whose theta increment falls below half the prediction

For reals `Y` and `d`, the relative mean square of the error in the increment of the Chebyshev
function `θ` over the windows `(v, (1 + d) v]` is

  `J(Y, d) = ∫₁^Y (θ((1 + d) v) - θ(v) - d v)² dv`.

By the prime number theorem the increment `θ((1 + d) v) - θ(v)` should be close to `d v`. A start
`v ∈ (a, b]` is exceptional when the increment falls below `d v / 2`, that is, when the window
`(v, (1 + d) v]` carries less than half its predicted weight of primes. For `1 ≤ a ≤ b ≤ Y` and
`0 ≤ d`, the error at an exceptional start is at most `-d a / 2`, so restricting the integral to the
exceptional starts gives the Chebyshev-type bound

  `(d a / 2)² |E| ≤ J(Y, d)`

for the set `E` of exceptional starts. Thus an upper bound for `J(Y, d)`, such as the one Chirre and
Hagen prove under the Riemann hypothesis, shows that most starts in `(a, b]` are good.

## Main definitions

* `TauCeti.thetaMoment Y d`: the integral `∫₁^Y (θ((1 + d) v) - θ(v) - d v)² dv`.
* `TauCeti.exceptionalStarts a b d`: the starts `v ∈ (a, b]` with
  `θ((1 + d) v) - θ(v) < d v / 2`.

## Main statements

* `TauCeti.sq_mul_measureReal_exceptionalStarts_le_thetaMoment`: for `1 ≤ a ≤ b ≤ Y` and
  `0 ≤ d`, `(d a / 2)² |exceptionalStarts a b d| ≤ thetaMoment Y d`.

## References

* A. Henriksson, *Balanced semiprimes in short intervals under the Riemann hypothesis*, §2,
  between equations (2) and (3). [DOI 10.5281/zenodo.24416597](https://doi.org/10.5281/zenodo.24416597)
* A. Chirre and M. V. Hagen, *On Goldbach numbers in short intervals*, Research in Number Theory
  **12**, article 82 (2026), §4, Theorem 3, an upper bound for `J(Y, d)` under the Riemann
  hypothesis. [DOI 10.1007/s40993-026-00767-6](https://doi.org/10.1007/s40993-026-00767-6)
-/

public section

open Set MeasureTheory Chebyshev

namespace TauCeti

/-- The relative mean square `∫₁^Y (θ((1 + d) v) - θ(v) - d v)² dv` of the error in the increment
of the Chebyshev function `θ` over the windows `(v, (1 + d) v]`. -/
noncomputable def thetaMoment (Y d : ℝ) : ℝ :=
  ∫ v in (1 : ℝ)..Y, (θ ((1 + d) * v) - θ v - d * v) ^ 2

/-- `thetaMoment Y d` is `∫₁^Y (θ((1 + d) v) - θ(v) - d v)² dv`. -/
theorem thetaMoment_def (Y d : ℝ) :
    thetaMoment Y d = ∫ v in (1 : ℝ)..Y, (θ ((1 + d) * v) - θ v - d * v) ^ 2 := (rfl)

/-- For `1 ≤ Y`, the mean square `thetaMoment Y d` is nonnegative. -/
theorem thetaMoment_nonneg {Y : ℝ} (hY : 1 ≤ Y) (d : ℝ) : 0 ≤ thetaMoment Y d :=
  intervalIntegral.integral_nonneg hY fun _ _ ↦ sq_nonneg _

/-- The starts `v ∈ (a, b]` at which the increment `θ((1 + d) v) - θ(v)` of the Chebyshev
function `θ` is below half the predicted value `d v`. -/
def exceptionalStarts (a b d : ℝ) : Set ℝ :=
  {v ∈ Ioc a b | θ ((1 + d) * v) - θ v < d * v / 2}

/-- `exceptionalStarts a b d` is `{v ∈ (a, b] | θ((1 + d) v) - θ(v) < d v / 2}`. -/
theorem exceptionalStarts_def (a b d : ℝ) :
    exceptionalStarts a b d = {v ∈ Ioc a b | θ ((1 + d) * v) - θ v < d * v / 2} := (rfl)

/-- A start `v` is exceptional if and only if `v ∈ (a, b]` and
`θ((1 + d) v) - θ(v) < d v / 2`. -/
@[simp]
theorem mem_exceptionalStarts {a b d v : ℝ} :
    v ∈ exceptionalStarts a b d ↔ v ∈ Ioc a b ∧ θ ((1 + d) * v) - θ v < d * v / 2 :=
  Iff.rfl

/-- The exceptional starts of `(a, b]` lie in `(a, b]`. -/
theorem exceptionalStarts_subset_Ioc (a b d : ℝ) : exceptionalStarts a b d ⊆ Ioc a b :=
  sep_subset _ _

/-- The set of exceptional starts is measurable. -/
@[measurability]
theorem measurableSet_exceptionalStarts (a b d : ℝ) :
    MeasurableSet (exceptionalStarts a b d) :=
  measurableSet_Ioc.inter <|
    measurableSet_lt (measurable_theta_mul_sub_theta _) ((measurable_const_mul d).div_const 2)

/-- For `1 ≤ a ≤ b ≤ Y` and `0 ≤ d`, the Lebesgue measure of the exceptional starts of `(a, b]`,
multiplied by `(d a / 2)²`, is at most `thetaMoment Y d`: at each exceptional start the squared
error in the theta increment is at least `(d a / 2)²`. -/
theorem sq_mul_measureReal_exceptionalStarts_le_thetaMoment {a b Y d : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbY : b ≤ Y) (hd : 0 ≤ d) :
    (d * a / 2) ^ 2 * volume.real (exceptionalStarts a b d) ≤ thetaMoment Y d := by
  have hsub : exceptionalStarts a b d ⊆ Ioc 1 Y :=
    (exceptionalStarts_subset_Ioc a b d).trans (Ioc_subset_Ioc ha hbY)
  have hint : IntegrableOn (fun v ↦ (θ ((1 + d) * v) - θ v - d * v) ^ 2) (Ioc 1 Y) :=
    (intervalIntegrable_theta_mul_sub_theta_sub_mul_sq (1 + d) d 1 Y).1
  rw [thetaMoment_def, intervalIntegral.integral_of_le (ha.trans (hab.trans hbY))]
  refine (setIntegral_ge_of_const_le_real (measurableSet_exceptionalStarts a b d)
    ((measure_mono hsub).trans_lt measure_Ioc_lt_top).ne (fun v hv ↦ ?_)
    (hint.mono_set hsub)).trans
    (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub))
  -- at an exceptional start the error is below `-d v / 2 ≤ -d a / 2 ≤ 0`
  obtain ⟨⟨hav, -⟩, hv⟩ := hv
  have hdav : d * a ≤ d * v := mul_le_mul_of_nonneg_left hav.le hd
  have hda : 0 ≤ d * a / 2 := by have := mul_nonneg hd (zero_le_one.trans ha); linarith
  exact (pow_le_pow_left₀ hda (by linarith) 2).trans_eq (neg_sq _)

end TauCeti
