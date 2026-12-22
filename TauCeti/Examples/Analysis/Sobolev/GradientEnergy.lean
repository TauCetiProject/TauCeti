/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Energy

/-!
# The solenoidal gradient-energy identity fails for gradient fields

The solenoidal identity `‖∇u‖²_{L²} = ½ ‖∇u - (∇u)†‖²_{L²}` of
`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two` needs `div u = 0`.
Here and below, the `L²` norm of an operator field is the `L²` norm of its pointwise
Hilbert–Schmidt norm, `‖A‖²_{L²} = ∫ ‖A x‖_HS² dμ`. For the gradient field `u = ∇φ` of a nonzero
compactly supported `C²` function `φ`, whose derivative is the Hessian `D²φ`:

* the right side `½ ‖D²φ - (D²φ)†‖²_{L²}` is zero, because `D²φ` is self-adjoint
  (`ContDiffAt.isSelfAdjoint_hessianOperator`);
* the left side `‖D²φ‖²_{L²}` is positive when `E` has positive dimension and `μ` is positive on
  open sets and finite on compact sets
  (`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_pos`). For an additive Haar measure it
  equals `‖Δφ‖²_{L²}`
  (`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq`).

Hence `ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two`: the
identity fails for every such `φ`, and `exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne`
exhibits one, a smooth bump function.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti.Examples.GradientEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {φ : E → ℝ}

/-- **The solenoidal identity fails for gradient fields.** On a space of positive dimension, with
a measure `μ` positive on open sets and finite on compact sets, every nonzero compactly supported
`C²` function `φ` has `∫ ‖D²φ‖_HS² dμ ≠ ½ ∫ ‖D²φ - (D²φ)†‖_HS² dμ`, with pointwise
Hilbert–Schmidt norms: the right side vanishes and the left side is positive. -/
theorem _root_.ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hne : φ ≠ 0) :
    ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
      (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
        2 := by
  simpa [fun x ↦ (hφ.contDiffAt (x := x)).isSelfAdjoint_hessianOperator.adjoint_eq] using
    (hφ.integral_sq_hilbertSchmidtNorm_hessianOperator_pos hc hne).ne'

/-- A concrete gradient field violating the solenoidal identity: on a space of positive dimension,
with a measure `μ` positive on open sets and finite on compact sets, a smooth bump function `φ` has
`∫ ‖D²φ‖_HS² dμ ≠ ½ ∫ ‖D²φ - (D²φ)†‖_HS² dμ`, with pointwise Hilbert–Schmidt norms. -/
theorem exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
        (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
          2 := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hne : (f : E → ℝ) ≠ 0 := fun h ↦ by
    simpa [f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] using
      congrFun h 0
  exact ⟨f, f.contDiff, f.hasCompactSupport,
    f.contDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two
      f.hasCompactSupport hne⟩

end TauCeti.Examples.GradientEnergy
