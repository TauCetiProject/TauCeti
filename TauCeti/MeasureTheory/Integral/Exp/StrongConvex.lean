/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Measure

import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.LowerBound
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integrability of `exp (-V)` for a strongly convex potential

Let `V` be an `m`-strongly convex function on a finite-dimensional real inner product space `E`,
and `μ` an additive Haar measure on `E`. Then `exp (c ‖x‖ ^ 2 - V x)` is `μ`-integrable for every
`c < m / 2` (`StrongConvexOn.integrable_exp_mul_sq_norm_sub`), whatever the sign of `m`. In
particular, for `m > 0`, the density `exp (-V)` is integrable
(`StrongConvexOn.integrable_exp_neg`), so that it normalises to a probability density, the Gibbs
law of the potential `V`; the factor `exp (c ‖x‖ ^ 2)` with `0 < c < m / 2` gives that law
Gaussian moments.

The proof uses the quadratic growth `V x ≥ a + c' ‖x‖ ^ 2` for `c < c' < m / 2`
(`StrongConvexOn.exists_add_mul_sq_norm_le`), which bounds `exp (c ‖x‖ ^ 2 - V x)` by a multiple
of the integrable radial exponential `exp (-‖x‖)` (`TauCeti.integrable_exp_neg_mul_norm`).

The bound `m / 2` is sharp: for `V x = m / 2 * ‖x‖ ^ 2` with `m > 0` the function
`exp ((c - m / 2) ‖x‖ ^ 2)` is not integrable at `c = m / 2` in positive dimension. The hypothesis
`m > 0` of `StrongConvexOn.integrable_exp_neg` cannot be dropped either: `V = 0` is convex and
`exp (-V) = 1` is not integrable in positive dimension.
-/

public section

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : E → ℝ} {m c : ℝ}

namespace StrongConvexOn

/-- If `V` is `m`-strongly convex on a finite-dimensional real inner product space, then
`exp (c ‖x‖ ^ 2 - V x)` is integrable against every additive Haar measure for every `c < m / 2`.
The modulus `m` may have either sign. -/
theorem integrable_exp_mul_sq_norm_sub (hV : StrongConvexOn univ m V) (hc : c < m / 2)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (fun x ↦ Real.exp (c * ‖x‖ ^ 2 - V x)) μ := by
  obtain ⟨a, ha⟩ := hV.exists_add_mul_sq_norm_le (c := c + (m / 2 - c) / 2) (by linarith)
  have hδ : 0 < (m / 2 - c) / 2 := by linarith
  have hVc : Continuous V := continuousOn_univ.1 (hV.continuousOn isOpen_univ)
  refine ((TauCeti.integrable_exp_neg_mul_norm μ one_pos).const_mul
    (Real.exp (((m / 2 - c) / 2)⁻¹ * (1 / 2) ^ 2 - a))).mono'
    (by fun_prop : Continuous fun x ↦ Real.exp (c * ‖x‖ ^ 2 - V x)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  -- `‖x‖ ≤ δ ‖x‖ ^ 2 + δ⁻¹ / 4` absorbs the linear decay into the quadratic margin `δ`.
  have hamgm := two_mul_le_add_mul_sq (a := ‖x‖) (b := 1 / 2) hδ
  have := ha x
  linarith

/-- If `V` is `m`-strongly convex on a finite-dimensional real inner product space with `m > 0`,
then `exp (-V)` is integrable against every additive Haar measure. -/
theorem integrable_exp_neg (hV : StrongConvexOn univ m V) (hm : 0 < m) (μ : Measure E)
    [μ.IsAddHaarMeasure] : Integrable (fun x ↦ Real.exp (-V x)) μ := by
  simpa using hV.integrable_exp_mul_sq_norm_sub (c := 0) (by linarith) μ

end StrongConvexOn
