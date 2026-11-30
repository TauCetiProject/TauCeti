/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The smooth path along a segment in `L∞`

For points `x` and `y` in a real normed space and any measure `μ` on `ℝ`, the smooth path
`TauCeti.smoothSegmentPath x y` (`s ↦ x + ψ(s) (y - x)`) is essentially bounded and defines an
element `TauCeti.smoothSegmentPathLp x y` of `L∞(μ)`. It depends `1`-Lipschitz on the endpoint `y`
(`TauCeti.lipschitzWith_smoothSegmentPathLp`) and reduces to the constant class when `x = y`
(`TauCeti.smoothSegmentPathLp_self`).

## Main declarations

* `TauCeti.memLp_smoothSegmentPath`: `TauCeti.smoothSegmentPath x y` belongs to `L∞(μ)`.
* `TauCeti.smoothSegmentPathLp`: the `L∞(μ)` class of `TauCeti.smoothSegmentPath x y`.
* `TauCeti.smoothSegmentPathLp_def`: definitional equation for `TauCeti.smoothSegmentPathLp`.
* `TauCeti.coeFn_smoothSegmentPathLp`: almost everywhere agreement with `TauCeti.smoothSegmentPath`.
* `TauCeti.smoothSegmentPathLp_self`: normal form for equal endpoints.
* `TauCeti.smoothSegmentPathLp_sub_smoothSegmentPathLp`: difference of two smooth segment
  classes.
* `TauCeti.lipschitzWith_smoothSegmentPathLp`: `1`-Lipschitz dependence on the endpoint.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}

/-- The smooth segment path `TauCeti.smoothSegmentPath x y` is essentially bounded. -/
theorem memLp_smoothSegmentPath (x y : E) : MemLp (smoothSegmentPath x y) ∞ μ :=
  memLp_top_of_bound ((contDiff_smoothSegmentPath (x := x) (y := y) (n := 0)).continuous
    |>.aestronglyMeasurable) (max ‖x‖ ‖y‖) <| ae_of_all _ fun s ↦ by
      simpa only [smoothSegmentPath_self, sub_zero] using
        norm_smoothSegmentPath_sub_smoothSegmentPath_le x y 0 0 s

/-- The `L∞` class of `TauCeti.smoothSegmentPath x y`. -/
def smoothSegmentPathLp (x y : E) : Lp E ∞ μ :=
  (memLp_smoothSegmentPath x y).toLp _

/-- Definitional equation for `TauCeti.smoothSegmentPathLp`. -/
theorem smoothSegmentPathLp_def (x y : E) :
    (smoothSegmentPathLp x y : Lp E ∞ μ) = (memLp_smoothSegmentPath x y).toLp _ :=
  (rfl)

/-- `TauCeti.smoothSegmentPathLp x y` agrees almost everywhere with
`TauCeti.smoothSegmentPath x y`. -/
theorem coeFn_smoothSegmentPathLp (x y : E) :
    (smoothSegmentPathLp x y : Lp E ∞ μ) =ᵐ[μ] smoothSegmentPath x y :=
  (memLp_smoothSegmentPath x y).coeFn_toLp

/-- When the endpoints coincide, `TauCeti.smoothSegmentPathLp x x` is the constant class `x`. -/
@[simp]
theorem smoothSegmentPathLp_self (x : E) :
    (smoothSegmentPathLp x x : Lp E ∞ μ) = (memLp_top_const x).toLp (fun _ ↦ x) :=
  Lp.ext ((coeFn_smoothSegmentPathLp x x).trans <|
    (Filter.EventuallyEq.of_eq (funext fun s ↦ smoothSegmentPath_self x s)).trans
      (memLp_top_const x).coeFn_toLp.symm)

/-- The difference of two smooth segment classes in `L∞` is the smooth segment class between the
differences of their endpoints. -/
theorem smoothSegmentPathLp_sub_smoothSegmentPathLp (x₁ y₁ x₂ y₂ : E) :
    (smoothSegmentPathLp x₁ y₁ : Lp E ∞ μ) - smoothSegmentPathLp x₂ y₂ =
      smoothSegmentPathLp (x₁ - x₂) (y₁ - y₂) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (smoothSegmentPathLp (μ := μ) x₁ y₁) (smoothSegmentPathLp x₂ y₂),
    coeFn_smoothSegmentPathLp x₁ y₁, coeFn_smoothSegmentPathLp x₂ y₂,
    coeFn_smoothSegmentPathLp (x₁ - x₂) (y₁ - y₂)] with s hsub h₁ h₂ h₃
  rw [hsub, Pi.sub_apply, h₁, h₂, h₃, smoothSegmentPath_sub_smoothSegmentPath]

/-- The `L∞` class `TauCeti.smoothSegmentPathLp x` depends `1`-Lipschitz on the endpoint `y`. -/
theorem lipschitzWith_smoothSegmentPathLp (x : E) :
    LipschitzWith 1 (smoothSegmentPathLp (μ := μ) x) :=
  LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [NNReal.coe_one, one_mul]
    refine Lp.dist_le_of_ae_dist_le_top dist_nonneg ?_
    filter_upwards [coeFn_smoothSegmentPathLp x y, coeFn_smoothSegmentPathLp x y'] with s h h'
    rw [h, h', dist_eq_norm, dist_eq_norm]
    simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using
      norm_smoothSegmentPath_sub_smoothSegmentPath_le x y x y' s

end TauCeti
