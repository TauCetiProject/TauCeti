/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral

/-!
# Autocorrelations are positive definite

For a square-integrable real function `f` on an additive group with a right-invariant measure, the
autocorrelation `f ⋆ f(-·)`, that is `x ↦ ∫ f(t) f(t - x) dt`, is positive definite. Its value at
`a - b` is the `L²` inner product of the translates `f(· + a)` and `f(· + b)`, so the kernel
`(a, b) ↦ (f ⋆ f(-·))(a - b)` is a Gram matrix. For an even function this is the convolution
square `f ⋆ f`; this is how compactly supported positive-definite kernels such as the triangle
function and the Odlyzko kernel are produced.

This is the continuous analogue of `Finset.posSemidef_convolution_inv`, with the `L²` inner
product of translates in place of the counting measure.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped Convolution ComplexConjugate

namespace TauCeti

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] {μ : Measure G}
  [μ.IsAddRightInvariant] {f : G → ℝ}

/-- The value of the autocorrelation `f ⋆ f(-·)` at a difference `a - b` is the integral of the
product of the translates `f(· + a)` and `f(· + b)`. -/
theorem convolution_comp_neg_sub_eq_integral (a b : G) :
    (f ⋆[lsmul ℝ ℝ, μ] fun t => f (-t)) (a - b) = ∫ s, f (s + a) * f (s + b) ∂μ := by
  rw [convolution_def, ← integral_add_right_eq_self _ a]
  congr 1 with s
  simp only [lsmul_apply, smul_eq_mul]
  congr 2
  abel

/-- The autocorrelation `f ⋆ f(-·)` of a square-integrable real function is positive definite. -/
theorem isPositiveDefiniteSub_convolution_comp_neg (hf : MemLp f 2 μ) :
    IsPositiveDefiniteSub fun x => ((f ⋆[lsmul ℝ ℝ, μ] fun t => f (-t)) x : ℂ) := by
  have hmem (a : G) : MemLp (fun s => (f (s + a) : ℂ)) 2 μ :=
    (hf.comp_measurePreserving (measurePreserving_add_right μ a)).ofReal
  have heq : Matrix.gram ℂ (fun a => (hmem a).toLp) =
      fun a b : G => ((f ⋆[lsmul ℝ ℝ, μ] fun t => f (-t)) (a - b) : ℂ) := by
    ext a b
    rw [Matrix.gram_apply, L2.inner_def, convolution_comp_neg_sub_eq_integral,
      ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(hmem a).coeFn_toLp, (hmem b).coeFn_toLp] with s ha hb
    simp [ha, hb, mul_comm]
  exact isPositiveDefiniteSub_iff_posSemidef.mpr (heq ▸ Matrix.posSemidef_gram ℂ _)

end TauCeti
