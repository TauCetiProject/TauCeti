/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.NegLogOneSubNormSq
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism

/-!
# The Kähler potential of the ball is invariant under `U(1, n)`

The invariant Kähler form of complex hyperbolic space on the open unit ball `B` of `ℂⁿ` is
`ω = -i ∂\bar∂ log (1 - ‖w‖²)`: its Hermitian metric is the Levi form of the potential
`-log (1 - ‖w‖²)`, computed in closed form in `TauCeti.leviForm_neg_log_one_sub_norm_sq_apply`.

An element `g = [[a, bᵀ], [c, D]]` of `U(1, n)` acts on `B` by the fractional linear map
`ballMap g w = (c + D w) / (a + bᵀ w)`, and the transformation rule
`1 - ‖g · w‖² = (1 - ‖w‖²) / ‖a + bᵀ w‖²` shows that the pullback of the potential differs from the
potential by `log ‖a + bᵀ w‖²`, which is pluriharmonic because `a + bᵀ w` is holomorphic and does
not vanish on `B`. Since the Levi form transforms as a Hermitian form under holomorphic maps, the
metric is invariant: `ω` is `U(1, n)`-invariant.

## Main results

* `Matrix.GeneralLinearGroup.log_one_sub_norm_ballMap_sq`: the transformation rule
  `log (1 - ‖g · w‖²) = log (1 - ‖w‖²) - log ‖a + bᵀ w‖²` on the open ball.
* `Matrix.GeneralLinearGroup.leviForm_neg_log_one_sub_norm_sq_ballMap`: the Levi form of
  `-log (1 - ‖w‖²)` is invariant under the maps of `U(1, n)`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Metric Filter Topology TauCeti TauCeti.Matrix

namespace Matrix.GeneralLinearGroup

variable {q : Type*} [Fintype q] [DecidableEq q]

/-- **The transformation rule of the Kähler potential**: for `g ∈ U(1, q)` and `w` in the open
unit ball, `log (1 - ‖g · w‖²) = log (1 - ‖w‖²) - log ‖a + bᵀ w‖²`. -/
theorem log_one_sub_norm_ballMap_sq {𝕜 : Type*} [RCLike 𝕜] {g : GL (Fin 1 ⊕ q) 𝕜}
    {w : EuclideanSpace 𝕜 q} (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hw : ‖w‖ < 1) :
    Real.log (1 - ‖ballMap g w‖ ^ 2) =
      Real.log (1 - ‖w‖ ^ 2) - Real.log (‖ballMapDenom g w‖ ^ 2) := by
  have hd := ballMapDenom_ne_zero hg hw.le
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [one_sub_norm_ballMap_sq hg hd, Real.log_div hpos.ne' (by positivity)]

variable {g : GL (Fin 1 ⊕ q) ℂ} {w : EuclideanSpace ℂ q}

/-- **The Kähler metric of the ball is `U(1, q)`-invariant.** For `g ∈ U(1, q)` and `w` in the
open unit ball, the Levi form of the potential `-log (1 - ‖z‖²)` at `g · w`, evaluated on the
images of `v` and `v'` under the derivative of `g` at `w`, is its Levi form at `w` evaluated on
`v` and `v'`. -/
theorem leviForm_neg_log_one_sub_norm_sq_ballMap (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q ℂ)
    (hw : ‖w‖ < 1) (v v' : EuclideanSpace ℂ q) :
    leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) (ballMap g w) (fderiv ℂ (ballMap g) w v)
        (fderiv ℂ (ballMap g) w v') =
      leviForm (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) w v v' := by
  have hd := ballMapDenom_ne_zero hg hw.le
  have hpot {z : EuclideanSpace ℂ q} (hz : ‖z‖ < 1) :
      ContDiffAt ℝ 2 (fun z : EuclideanSpace ℂ q ↦ -Real.log (1 - ‖z‖ ^ 2)) z :=
    contDiffAt_neg_log_one_sub_norm_sq ℂ contDiffAt_id hz
  have hlog : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖ballMapDenom g z‖ ^ 2)) w :=
    ((((contDiff_ballMapDenom g).contDiffAt.restrict_scalars ℝ).norm_sq ℂ).log
      (by positivity))
  -- On the ball, the pulled-back potential is the potential plus `log ‖a + bᵀ z‖²`.
  have heq : (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) ∘ ballMap g =ᶠ[𝓝 w]
      (fun z ↦ -Real.log (1 - ‖z‖ ^ 2)) + fun z ↦ Real.log (‖ballMapDenom g z‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz
    simp only [Function.comp_apply, Pi.add_apply,
      log_one_sub_norm_ballMap_sq hg (mem_ball_zero_iff.1 hz)]
    ring
  rw [← leviForm_comp_apply
      (hpot ((norm_ballMap_lt_one_iff hg hd).2 hw)) (contDiffAt_ballMap hd),
    leviForm_congr_of_eventuallyEq heq, leviForm_add (hpot hw) hlog,
    leviForm_log_norm_sq_eq_zero (contDiff_ballMapDenom g).contDiffAt hd, add_zero]

end Matrix.GeneralLinearGroup
