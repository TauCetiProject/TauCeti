/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.KKTMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The Lagrangian of a nonlinear program and its Hessian

For a nonlinear program with objective `f`, finitely many inequality constraints `g i ≤ 0` and
equality constraints `h j = 0` in a real normed space, the *Lagrangian* with multipliers
`μ : ι → ℝ` and `ν : κ → ℝ` is the function `f + ∑ i, μ i • g i + ∑ j, ν j • h j`.
Second-order optimality conditions test its Hessian on the critical cone at a point `x`. This
file defines the Lagrangian and the quadratic form `lagrangianHessian f g h x μ ν` of its Hessian,
`d ↦ f'' (x) (d, d) + ∑ i, μ i * g i'' (x) (d, d) + ∑ j, ν j * h j'' (x) (d, d)`, and relates the
two.

With nonnegative `μ`, the Lagrangian is at most `f` on the feasible set, and it agrees with `f` at
`x` under complementary slackness. At a Karush–Kuhn–Tucker multiplier it is stationary at `x`, and
when the functions with a nonzero multiplier are `C²` at `x` its second derivative is the sum of
the second derivatives of the summands. So the Lagrangian of a multiplier minorizes the increments
of `f` on the feasible set and has the same first-order behaviour at `x`, while its Hessian carries
the curvature of the constraints.

The Hessian form is defined summand by summand with `fderiv`, so it needs no differentiability;
it is the second derivative of the Lagrangian when the functions with a nonzero multiplier are
`C²` at `x`. Only those functions enter the regularity hypotheses below; in particular an inactive
inequality constraint, whose Karush–Kuhn–Tucker multiplier vanishes, needs no regularity.

## Main definitions

* `TauCeti.NonlinearProgramming.lagrangian f g h μ ν`: the Lagrangian
  `f + ∑ i, μ i • g i + ∑ j, ν j • h j`.
* `TauCeti.NonlinearProgramming.lagrangianHessian f g h x μ ν d`: the Hessian form of the
  Lagrangian at `x`, evaluated at the direction `d`.

## Main statements

* `TauCeti.NonlinearProgramming.lagrangian_le_of_mem_feasibleSet`: with nonnegative `μ`, the
  Lagrangian is at most the objective on the feasible set.
* `TauCeti.NonlinearProgramming.IsKKTMultiplier.fderiv_lagrangian_eq_zero`: the Lagrangian of a
  multiplier is stationary at `x`.
* `TauCeti.NonlinearProgramming.fderiv_fderiv_lagrangian_apply`: the second derivative of the
  Lagrangian at `x` along `d` is `lagrangianHessian f g h x μ ν d`.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, §2.1–2.2, pp. 4–6.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [Fintype ι] [Fintype κ]

section Lagrangian

/-- The Lagrangian `f + ∑ i, μ i • g i + ∑ j, ν j • h j` of the objective `f`, the inequality
constraints `g i ≤ 0` and the equality constraints `h j = 0`, with multipliers `μ` and `ν`. -/
noncomputable def lagrangian (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (μ : ι → ℝ)
    (ν : κ → ℝ) (y : E) : ℝ :=
  f y + ∑ i, μ i * g i y + ∑ j, ν j * h j y

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {x y : E}

theorem lagrangian_def :
    lagrangian f g h μ ν y = f y + ∑ i, μ i * g i y + ∑ j, ν j * h j y :=
  (rfl)

/-- With nonnegative multipliers of the inequality constraints, the Lagrangian is at most the
objective on the feasible set. -/
theorem lagrangian_le_of_mem_feasibleSet (hμ : ∀ i, 0 ≤ μ i) (hy : y ∈ feasibleSet g h) :
    lagrangian f g h μ ν y ≤ f y := by
  obtain ⟨hgy, hhy⟩ := mem_feasibleSet.1 hy
  have hg : ∑ i, μ i * g i y ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ i) (hgy i)
  simp only [lagrangian_def, hhy, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-- Under complementary slackness, `μ i * g i x = 0` and `ν j * h j x = 0`, the Lagrangian agrees
with the objective at `x`. -/
theorem lagrangian_eq_of_forall_mul_eq_zero (hμ : ∀ i, μ i * g i x = 0)
    (hν : ∀ j, ν j * h j x = 0) : lagrangian f g h μ ν x = f x := by
  simp [lagrangian_def, hμ, hν]

end Lagrangian

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic form of the Hessian of the Lagrangian `f + ∑ i, μ i • g i + ∑ j, ν j • h j` at
`x`, evaluated at the direction `d`. It is defined summand by summand, and equals
`fderiv ℝ (fderiv ℝ (lagrangian f g h μ ν)) x d d` when the functions with a nonzero multiplier
are `C²` at `x` (`TauCeti.NonlinearProgramming.fderiv_fderiv_lagrangian_apply`). -/
noncomputable def lagrangianHessian (f : E → ℝ) (g : ι → E → ℝ) (h : κ → E → ℝ) (x : E)
    (μ : ι → ℝ) (ν : κ → ℝ) (d : E) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x d d + ∑ i, μ i * fderiv ℝ (fderiv ℝ (g i)) x d d +
    ∑ j, ν j * fderiv ℝ (fderiv ℝ (h j)) x d d

variable {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {μ : ι → ℝ} {ν : κ → ℝ} {x d : E}

theorem lagrangianHessian_def :
    lagrangianHessian f g h x μ ν d = fderiv ℝ (fderiv ℝ f) x d d +
      ∑ i, μ i * fderiv ℝ (fderiv ℝ (g i)) x d d + ∑ j, ν j * fderiv ℝ (fderiv ℝ (h j)) x d d :=
  (rfl)

/-- The Lagrangian is differentiable at `x`, with derivative
`fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x`, when the objective
and the constraints with a nonzero multiplier are differentiable at `x`. -/
theorem hasFDerivAt_lagrangian (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, μ i ≠ 0 → DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ν j ≠ 0 → DifferentiableAt ℝ (h j) x) :
    HasFDerivAt (lagrangian f g h μ ν)
      (fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x) x := by
  refine (hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦ ?_)).add
    (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  · rcases eq_or_ne (μ i) 0 with hi | hi
    · simpa [hi] using hasFDerivAt_const (0 : ℝ) x
    · exact (hg i hi).hasFDerivAt.const_mul (μ i)
  · rcases eq_or_ne (ν j) 0 with hj | hj
    · simpa [hj] using hasFDerivAt_const (0 : ℝ) x
    · exact (hh j hj).hasFDerivAt.const_mul (ν j)

/-- **The Lagrangian of a multiplier is stationary.** If `(μ, ν)` is a Karush–Kuhn–Tucker
multiplier at `x`, and the objective and the constraints with a nonzero multiplier are
differentiable at `x`, the derivative of the Lagrangian at `x` vanishes. -/
theorem IsKKTMultiplier.fderiv_lagrangian_eq_zero (hkkt : IsKKTMultiplier f g h x μ ν)
    (hf : DifferentiableAt ℝ f x) (hg : ∀ i, μ i ≠ 0 → DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ν j ≠ 0 → DifferentiableAt ℝ (h j) x) :
    fderiv ℝ (lagrangian f g h μ ν) x = 0 :=
  (hasFDerivAt_lagrangian hf hg hh).fderiv.trans hkkt.fderiv_add_sum_add_sum_eq_zero

/-- The Lagrangian is `Cⁿ` at `x` when the objective and the constraints with a nonzero multiplier
are. -/
theorem contDiffAt_lagrangian {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ n (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ n (h j) x) :
    ContDiffAt ℝ n (lagrangian f g h μ ν) x := by
  refine (hf.add (ContDiffAt.sum fun i _ ↦ ?_)).add (ContDiffAt.sum fun j _ ↦ ?_)
  · rcases eq_or_ne (μ i) 0 with hi | hi
    · simpa [hi] using contDiffAt_const (c := (0 : ℝ))
    · exact contDiffAt_const.mul (hg i hi)
  · rcases eq_or_ne (ν j) 0 with hj | hj
    · simpa [hj] using contDiffAt_const (c := (0 : ℝ))
    · exact contDiffAt_const.mul (hh j hj)

/-- The second derivative of the Lagrangian at `x` is the sum of the second derivatives of its
summands, when the objective and the constraints with a nonzero multiplier are `C²` at `x`. -/
theorem fderiv_fderiv_lagrangian (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x) :
    fderiv ℝ (fderiv ℝ (lagrangian f g h μ ν)) x = fderiv ℝ (fderiv ℝ f) x +
      ∑ i, μ i • fderiv ℝ (fderiv ℝ (g i)) x + ∑ j, ν j • fderiv ℝ (fderiv ℝ (h j)) x := by
  -- Near `x`, the derivative of the Lagrangian is the corresponding combination of derivatives.
  have hgy : ∀ᶠ y in 𝓝 x, ∀ i, μ i ≠ 0 → DifferentiableAt ℝ (g i) y := by
    refine eventually_all.2 fun i ↦ ?_
    rcases eq_or_ne (μ i) 0 with hi | hi
    · simp [hi]
    · exact ((hg i hi).eventually (by simp)).mono fun y hy _ ↦ hy.differentiableAt (by simp)
  have hhy : ∀ᶠ y in 𝓝 x, ∀ j, ν j ≠ 0 → DifferentiableAt ℝ (h j) y := by
    refine eventually_all.2 fun j ↦ ?_
    rcases eq_or_ne (ν j) 0 with hj | hj
    · simp [hj]
    · exact ((hh j hj).eventually (by simp)).mono fun y hy _ ↦ hy.differentiableAt (by simp)
  have hd : fderiv ℝ (lagrangian f g h μ ν) =ᶠ[𝓝 x] fun y ↦
      fderiv ℝ f y + ∑ i, μ i • fderiv ℝ (g i) y + ∑ j, ν j • fderiv ℝ (h j) y := by
    filter_upwards [hf.eventually (by simp), hgy, hhy] with y hfy hgy hhy
    exact (hasFDerivAt_lagrangian (hfy.differentiableAt (by simp)) hgy hhy).fderiv
  refine hd.fderiv_eq.trans (HasFDerivAt.fderiv ?_)
  refine ((hf.hasFDerivAt_fderiv le_rfl).add (HasFDerivAt.fun_sum fun i _ ↦ ?_)).add
    (HasFDerivAt.fun_sum fun j _ ↦ ?_)
  · rcases eq_or_ne (μ i) 0 with hi | hi
    · simpa [hi] using hasFDerivAt_const (0 : E →L[ℝ] ℝ) x
    · exact ((hg i hi).hasFDerivAt_fderiv le_rfl).const_smul (μ i)
  · rcases eq_or_ne (ν j) 0 with hj | hj
    · simpa [hj] using hasFDerivAt_const (0 : E →L[ℝ] ℝ) x
    · exact ((hh j hj).hasFDerivAt_fderiv le_rfl).const_smul (ν j)

/-- **The Hessian of the Lagrangian.** When the objective and the constraints with a nonzero
multiplier are `C²` at `x`, the second derivative of the Lagrangian at `x` along `d` is
`lagrangianHessian f g h x μ ν d`. -/
theorem fderiv_fderiv_lagrangian_apply (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x)
    (d : E) :
    fderiv ℝ (fderiv ℝ (lagrangian f g h μ ν)) x d d = lagrangianHessian f g h x μ ν d := by
  simp [fderiv_fderiv_lagrangian hf hg hh, lagrangianHessian_def]

end TauCeti.NonlinearProgramming
