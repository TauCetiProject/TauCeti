/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Subordinator Laplace exponent

We define `laplaceExponent` from a `LevyTriplet` and identify its formula with
`bernsteinLevyKhintchineExponent` using
`MeasureTheory.integral_map_toNNReal_of_ae_nonneg` to transport the jump integral. The formula is
homogeneous in the triplet: for `c ≥ 0`, the compensated drift and the Laplace exponent of `c • T`
are `c` times those of `T` (`TauCeti.LevyTriplet.smul_drift_sub_integral`,
`TauCeti.laplaceExponent_smul`).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

/-- The subordinator Laplace exponent formula from Sato, *Lévy Processes and Infinitely
Divisible Distributions*, Theorem 24.11, using the compensated drift obtained by subtracting
the first moment of jumps in `Ioc 0 1`. For nonnegative `s`, this is the Laplace exponent
of a subordinator when `T.gaussVar = 0`, `T.levyMeasure` is carried by `Ici 0`,
`∫⁻ x, ENNReal.ofReal (min 1 x) ∂T.levyMeasure < ∞`, and the compensated drift
`T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure` is nonnegative.

The formula ignores `T.gaussVar`. Each Bochner integral evaluates to `0` if its integrand
is not integrable against the corresponding measure. In particular, for negative `s` the
jump integral can diverge even for a subordinator triplet. -/
noncomputable def laplaceExponent (T : LevyTriplet) (s : ℝ) : ℝ :=
  (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) * s +
    ∫ x, (1 - Real.exp (-(s * x))) ∂T.levyMeasure

/-- The compensated drift and jump integral giving `laplaceExponent`. -/
lemma laplaceExponent_apply (T : LevyTriplet) (s : ℝ) :
    laplaceExponent T s =
      (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) * s +
        ∫ x, (1 - Real.exp (-(s * x))) ∂T.levyMeasure := (rfl)

/-- The Laplace exponent vanishes at `0`. -/
@[simp]
theorem laplaceExponent_zero (T : LevyTriplet) : laplaceExponent T 0 = 0 := by
  simp [laplaceExponent_apply]

/-- The compensated drift `T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure` of `c • T` is `c` times
that of `T`. -/
theorem LevyTriplet.smul_drift_sub_integral (T : LevyTriplet) (c : ℝ≥0) :
    (c • T).drift - ∫ x in Ioc 0 1, x ∂(c • T).levyMeasure =
      c * (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) := by
  rw [smul_drift, smul_levyMeasure, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, ← mul_sub]

/-- The Laplace exponent of `c • T` is `c` times that of `T`. -/
@[simp]
theorem laplaceExponent_smul (c : ℝ≥0) (T : LevyTriplet) (s : ℝ) :
    laplaceExponent (c • T) s = c * laplaceExponent T s := by
  rw [laplaceExponent_apply, laplaceExponent_apply, LevyTriplet.smul_drift_sub_integral,
    LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  ring

/-- If the jump measure of `T` is carried by `Ici 0`, its Laplace exponent formula agrees
with the Bernstein Lévy–Khintchine formula with zero killing, the compensated drift, and
the pushforward of the jump measure along `Real.toNNReal`. -/
theorem laplaceExponent_eq_bernsteinLevyKhintchineExponent (T : LevyTriplet)
    (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) (s : ℝ) :
    laplaceExponent T s =
      bernsteinLevyKhintchineExponent 0 (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure)
        (T.levyMeasure.map Real.toNNReal) s := by
  simp only [laplaceExponent_apply, bernsteinLevyKhintchineExponent_apply,
    bernsteinLevyJumpExponent_apply, zero_add]
  rw [integral_map_toNNReal_of_ae_nonneg hν (fun x ↦ 1 - Real.exp (-(s * x)))]

end TauCeti
