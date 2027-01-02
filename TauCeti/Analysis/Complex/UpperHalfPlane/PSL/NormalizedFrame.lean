/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.TraceSq
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation
public import TauCeti.Topology.MetricSpace.TranslationLength

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.TraceLength

/-!
# Translation length in a normalized twist frame

The frame places the twisting axis on the imaginary axis of `ℍ`, where `dilation t` acts
by signed hyperbolic displacement `t`. The balance condition on the lifts `C` and `A` gives
`P = C₀₁ A₁₀ = C₁₀ A₀₁`. With untwisted trace `T₀ = tr(C A)`, the twisted product
`dilation t * C * dilation (-t) * A` has trace `T₀ + 2P (cosh t - 1)`.

When `T₀` and `P` have the same sign, the absolute trace is nondecreasing in `|t|`. Changing the
sign of either lift changes the signs of `T₀` and `P` together. The bounds `|P| ≥ 1` and `|T₀| > 2`
then give hyperbolicity and `2 * |t| < ℓ`, where `ℓ` is the translation length of the twisted
product. If it represents a transverse closed geodesic of length at most `B`, then `|t| < B / 2`.

## Main theorem

* In `Matrix.ProjectiveSpecialLinearGroup`,
  `four_lt_traceSq_and_two_mul_abs_lt_translationLength_of_balanced`
  proves hyperbolicity of the twisted product and bounds its translation length from below.

## References

* The authors of lean-low-dimensional-topology compute the common-perpendicular foot from
  matrix entries. At height one the two off-diagonal entries are negatives of one another,
  giving the balance condition for two such matrices.
  [Common-perpendicular foot](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/HyperbolicCommonFootParameter.lean#L72-L88),
  [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- If the off-diagonal products agree and have magnitude at least one, and the untwisted trace
has magnitude greater than two and the sign of those products, the twisted product is hyperbolic
and its translation length exceeds twice the absolute twist parameter. -/
theorem four_lt_traceSq_and_two_mul_abs_lt_translationLength_of_balanced (A C : SL(2, ℝ)) (t : ℝ)
    (hbalance : C 0 1 * A 1 0 = C 1 0 * A 0 1) (hP : 1 ≤ |C 0 1 * A 1 0|)
    (htrace : 2 < |(C * A).val.trace|) (hsign : 0 ≤ (C * A).val.trace * (C 0 1 * A 1 0)) :
    4 < traceSq (↑(dilation t * C * dilation (-t) * A) : PSL(2, ℝ)) ∧
      2 * |t| < translationLength ℍ (↑(dilation t * C * dilation (-t) * A) : PSL(2, ℝ)) := by
  let M := dilation t * C * dilation (-t) * A
  have hshift : 0 ≤ 2 * (Real.cosh t - 1) :=
    mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_cosh t))
  have hsame : 0 ≤ (C * A).val.trace * ((C 0 1 * A 1 0) * (2 * (Real.cosh t - 1))) := by
    rw [← mul_assoc]
    exact mul_nonneg hsign hshift
  have habs : 2 * Real.cosh t < |M.val.trace| := by
    have htrace_shift : M.val.trace =
        (C * A).val.trace + (C 0 1 * A 1 0) * (2 * (Real.cosh t - 1)) := by
      simp only [M]
      rw [trace_dilation_conj_mul, ← hbalance, Real.cosh_eq]
      ring
    rw [htrace_shift,
      (abs_add_eq_add_abs_iff _ _).2 (mul_nonneg_iff.mp hsame), abs_mul, abs_of_nonneg hshift]
    linarith only [htrace, mul_le_mul_of_nonneg_right hP hshift]
  have hcosh_min : 2 ≤ 2 * Real.cosh t := by linarith only [Real.one_le_cosh t]
  have hhyperbolic : 2 < |M.val.trace| := hcosh_min.trans_lt habs
  have hsq : (2 * Real.cosh t) ^ 2 < M.val.trace ^ 2 := by
    simpa only [sq_abs] using
      (sq_lt_sq₀ (mul_nonneg zero_le_two (Real.cosh_pos t).le) (abs_nonneg _)).2 habs
  have hcosh : Real.cosh (2 * |t|) < M.val.trace ^ 2 / 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_abs]
    nlinarith only [hsq]
  have hlength : 2 * |t| < translationLength ℍ (M : PSL(2, ℝ)) := by
    have hpos := Real.cosh_pos (2 * |t|)
    rw [translationLength_mk_eq_arcosh_trace_sq (A := M) hhyperbolic,
      ← Real.arcosh_cosh (mul_nonneg zero_le_two (abs_nonneg t))]
    exact (Real.arcosh_lt_arcosh hpos (hpos.trans hcosh)).2 hcosh
  simpa only [M] using And.intro ((four_lt_traceSq_mk_iff M).2 hhyperbolic) hlength

end Matrix.ProjectiveSpecialLinearGroup
