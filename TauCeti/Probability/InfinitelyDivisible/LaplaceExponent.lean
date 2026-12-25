/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
public import TauCeti.Probability.InfinitelyDivisible.Poisson

/-!
# Subordinator Laplace exponent

We define `laplaceExponent` from a `LevyTriplet` and identify its formula with
`bernsteinLevyKhintchineExponent` using
`MeasureTheory.integral_map_toNNReal_of_ae_nonneg` to transport the jump integral. For the
Poisson triplet `(r, 0, r δ₁)` the jump `1` is compensated exactly by the drift `r`, and
`laplaceExponent` is `r (1 - e^{-s})`.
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
@[simp]
lemma laplaceExponent_apply (T : LevyTriplet) (s : ℝ) :
    laplaceExponent T s =
      (T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) * s +
        ∫ x, (1 - Real.exp (-(s * x))) ∂T.levyMeasure := (rfl)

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

/-- The Laplace exponent of the Poisson triplet `(r, 0, r δ₁)` is `r (1 - e^{-s})`: the drift `r`
cancels the compensation of the jump `1`, which lies in `(0, 1]`. -/
theorem laplaceExponent_poisson (r : ℝ≥0) (s : ℝ) :
    laplaceExponent (LevyTriplet.poisson r) s = r * (1 - Real.exp (-s)) := by
  simp [Measure.restrict_smul, integral_smul_nnreal_measure, setIntegral_dirac, NNReal.smul_def]

end TauCeti
