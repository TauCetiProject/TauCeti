/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Solvability
import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting

/-!
# The derivative of a Runge–Kutta step

Let `f` be `L`-Lipschitz in the state, let the absolute row sums of the matrix `A` of a Butcher
tableau be at most `α`, and let `|h| L α < 1`, so that the stage equations are uniquely solvable.
If `f (t + c i * h)` is differentiable at the stage point `Y i = y + h • ∑ j, A i j • k j` for each
`i`, then the stage vector `k` and the step map are differentiable at `y` as functions of the
initial point. The derivatives of the stages solve the stage equations of the variational equation:
a Runge–Kutta step commutes with linearisation.

The stage vector is the fixed point of a uniform family of contractions, so its differentiability
is `TauCeti.differentiableAt_fixedPointMap`. No continuity of the derivative of `f` is needed.

## Main results

* `TauCeti.ButcherTableau.differentiableAt_stages`: the stages are differentiable in the point.
* `TauCeti.ButcherTableau.fderiv_stages_apply`: their derivatives solve the variational stage
  equations.
* `TauCeti.ButcherTableau.hasFDerivAt_add_smul_increment`: the derivative of the step map.

## References

* J. M. Sanz-Serna, *Symplectic Runge–Kutta schemes for adjoint equations, automatic
  differentiation, optimal control and more*, arXiv:1503.04021, 2015, Theorem 3.2.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {f : ℝ → E → E} {L : ℝ≥0} {α h : ℝ}

/-- **The stages are differentiable in the point.** If `|h| L α < 1` and the field is differentiable
at each stage point, then the stage vector is differentiable in the initial point. -/
theorem differentiableAt_stages (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hf : ∀ t, LipschitzWith L (f t))
    (hsmall : |h| * L * α < 1) (t : ℝ) (y : E)
    (hd : ∀ i, DifferentiableAt ℝ (f (t + T.c i * h))
      (y + h • ∑ j, T.A i j • T.stages f t y h j)) :
    DifferentiableAt ℝ (fun x ↦ T.stages f t x h) y := by
  have hc := contractingWith_stageMap hα hf hsmall t
  let Φ : E × (Fin s → E) → Fin s → E := fun q ↦ T.stageMap f t q.1 h q.2
  have hstages : (fun x ↦ T.stages f t x h) = fixedPointMap Φ hc :=
    funext fun x ↦ (eq_fixedPointMap_iff Φ hc).2
      (isStage_iff_isFixedPt.1 (isStage_stages (existsUnique_isStage hα hf hsmall t x)))
  rw [hstages]
  refine differentiableAt_fixedPointMap hc (differentiableAt_pi.2 fun i ↦ ?_)
  have hi : DifferentiableAt ℝ (f (t + T.c i * h))
      (y + h • ∑ j, T.A i j • fixedPointMap Φ hc y j) := by
    simpa only [← hstages] using hd i
  simp only [Φ, stageMap_apply]
  exact hi.comp (y, fixedPointMap Φ hc y)
    (f := fun q : E × (Fin s → E) ↦ q.1 + h • ∑ j, T.A i j • q.2 j) (by fun_prop)

/-- **The variational stage equations.** The derivatives `K i` of the stages in the direction `u`
satisfy `K i = Df(Y i) (u + h • ∑ j, A i j • K j)`, where `Y i` are the stage points: they are the
stages of the method for the variational equation `δ' = Df δ` along the step, started from `u`. -/
theorem fderiv_stages_apply (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hf : ∀ t, LipschitzWith L (f t))
    (hsmall : |h| * L * α < 1) (t : ℝ) (y : E)
    (hd : ∀ i, DifferentiableAt ℝ (f (t + T.c i * h))
      (y + h • ∑ j, T.A i j • T.stages f t y h j)) (u : E) (i : Fin s) :
    fderiv ℝ (fun x ↦ T.stages f t x h) y u i =
      fderiv ℝ (f (t + T.c i * h)) (y + h • ∑ j, T.A i j • T.stages f t y h j)
        (u + h • ∑ j, T.A i j • fderiv ℝ (fun x ↦ T.stages f t x h) y u j) := by
  have hK := (differentiableAt_stages hα hf hsmall t y hd).hasFDerivAt
  have hi := hasFDerivAt_pi'.1 hK
  have hY : HasFDerivAt (fun x ↦ x + h • ∑ j, T.A i j • T.stages f t x h j)
      (.id ℝ E + h • ∑ j, T.A i j •
        (.proj j ∘L fderiv ℝ (fun x ↦ T.stages f t x h) y)) y :=
    (hasFDerivAt_id y).add
      ((HasFDerivAt.fun_sum fun j _ ↦ (hi j).const_smul (T.A i j)).const_smul h)
  have hcomp := (hd i).hasFDerivAt.comp y hY
  have heq : (fun x ↦ T.stages f t x h i) =
      f (t + T.c i * h) ∘ fun x ↦ x + h • ∑ j, T.A i j • T.stages f t x h j :=
    funext fun x ↦ isStage_iff.1 (isStage_stages (existsUnique_isStage hα hf hsmall t x)) i
  have h := congrArg (· u) ((heq ▸ hi i).unique hcomp)
  simpa using h

/-- **The derivative of a Runge–Kutta step.** The step map `x ↦ x + h • T.increment f t x h` is
differentiable at `y`, with derivative `u ↦ u + h • ∑ i, b i • K i u`, where `K` is the derivative
of the stage vector. -/
theorem hasFDerivAt_add_smul_increment (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) (y : E)
    (hd : ∀ i, DifferentiableAt ℝ (f (t + T.c i * h))
      (y + h • ∑ j, T.A i j • T.stages f t y h j)) :
    HasFDerivAt (fun x ↦ x + h • T.increment f t x h)
      (.id ℝ E + h • ∑ i, T.b i • (.proj i ∘L fderiv ℝ (fun x ↦ T.stages f t x h) y)) y := by
  have hi := hasFDerivAt_pi'.1 (differentiableAt_stages hα hf hsmall t y hd).hasFDerivAt
  simp only [increment_def]
  exact (hasFDerivAt_id y).add
    ((HasFDerivAt.fun_sum fun i _ ↦ (hi i).const_smul (T.b i)).const_smul h)

end ButcherTableau

end TauCeti
