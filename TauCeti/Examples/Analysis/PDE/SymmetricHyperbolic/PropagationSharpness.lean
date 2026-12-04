/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Energy
public import TauCeti.Analysis.PDE.Transport.ConstantVelocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Star.Real

/-!
# Sharpness of the speed in finite propagation

Finite propagation speed says: if `c` is a speed of a symmetric hyperbolic system, the initial
value vanishes on the ball `B(x₀, R)` and the source vanishes on the open cone
`{(t, x) : ‖x − x₀‖ < R − c t}`, then the solution vanishes on that cone. This file checks on
transport `∂ₜu + ∂ₓu = 0`, whose least speed is `1`, that the speed in the cone cannot be
lowered.

For transport `Examples.transportSystem a` with speed `a` (`A⁰ = 1`, `A¹ = a`, `B = 0`), the
speeds are exactly the `c ≥ |a|` (`Examples.isPropagationSpeed_transportSystem_iff`), and for
`u₀` of class `C¹` the classical solution with zero source is `u(t, x) = u₀(x − a t)`
(`Examples.transportSolution`, `Examples.isClassicalSolution_transportSolution`).

Take `a = 1`, `x₀ = 0`, `R = 1` and initial data `u₀ ≥ 0` positive exactly on `(−2, −1)`. Then
`u(t, ·)` is positive exactly on `(−2 + t, −1 + t)`, and `u₀` vanishes on `B(0, 1)`.

* For `0 ≤ c < 1` and every `0 < t < 1`, the translated support meets the cone
  `|x| < 1 − c t`: at `x = −1 + t (1 + c) / 2` the solution is positive
  (`Examples.Sharpness.exists_norm_lt_and_transportSolution_pos`). So the conclusion fails for
  every speed below `1`.
* For `c = 1` the conclusion holds: `u(t, x) = 0` whenever `|x| < 1 − t`
  (`Examples.Sharpness.transportSolution_eq_zero_of_norm_lt`).
-/

public section

open Matrix Set

namespace TauCeti.SymmetricHyperbolic.Examples

/-- The speeds of transport with speed `a` are exactly the numbers `c ≥ |a|`. -/
theorem isPropagationSpeed_transportSystem_iff (a c : ℝ) :
    (transportSystem a).IsPropagationSpeed c ↔ |a| ≤ c := by
  simp only [LinearSystem.isPropagationSpeed_iff, transportSystem_A0, transportSystem_A,
    Fin.sum_univ_one, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, abs_mul]
  constructor
  · rintro ⟨-, h⟩
    simpa using h 0 0 (EuclideanSpace.single 0 1) (by simp) ![1]
  · intro hc
    refine ⟨(abs_nonneg a).trans hc, fun _ _ direction hdir ξ ↦ ?_⟩
    have hd : |direction 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le direction 0).trans hdir
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by simpa only [star_trivial] using dotProduct_self_star_nonneg ξ
    rw [abs_of_nonneg hξ]
    have : |direction 0| * |a| ≤ c := by nlinarith [abs_nonneg a, abs_nonneg (direction 0)]
    exact mul_le_mul_of_nonneg_right this hξ

variable {u₀ : ℝ → Fin 1 → ℝ}

/-- The solution `u(t, x) = u₀(x − a t)` of transport with speed `a`: the constant-velocity
transport solution `constantVelocityTransportSolution a u₀` read on the first coordinate of `x`. -/
def transportSolution (a : ℝ) (u₀ : ℝ → Fin 1 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Fin 1 → ℝ :=
  constantVelocityTransportSolution a u₀ (t, x 0)

/-- The defining formula of `transportSolution`. -/
@[simp]
theorem transportSolution_def (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    transportSolution a u₀ t x = u₀ (x 0 - a * t) := by
  rw [transportSolution, constantVelocityTransportSolution_apply, smul_eq_mul, mul_comm]

/-- For `u₀` of class `C¹`, `u(t, x) = u₀(x − a t)` is a classical solution of transport with
speed `a` and zero source on `[0, T]`. -/
theorem isClassicalSolution_transportSolution (a T : ℝ) (hu₀ : ContDiff ℝ 1 u₀) :
    (transportSystem a).IsClassicalSolution 0 T (transportSolution a u₀) := by
  have hfun : transportSolution a u₀ = fun t x ↦ constantVelocityTransportSolution a u₀ (t, x 0) :=
    funext fun _ ↦ funext fun _ ↦ by rw [transportSolution]
  have huncurry : Function.uncurry (transportSolution a u₀) =
      constantVelocityTransportSolution a u₀ ∘
        fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0) := by
    funext p
    simp only [Function.uncurry_def, Function.comp_apply, transportSolution]
  have hcoord : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0) :=
    contDiff_fst.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd)
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr
    ⟨huncurry ▸ ((contDiff_constantVelocityTransportSolution hu₀ a).comp hcoord).contDiffOn,
      fun t _ x ↦ ?_⟩
  have hD := hasFDerivAt_constantVelocityTransportSolution (b := a) (p := (t, x 0))
    (hu₀.differentiable one_ne_zero (x 0 - t • a)).hasFDerivAt
  have ht : HasDerivAt (fun s ↦ constantVelocityTransportSolution a u₀ (s, x 0)) _ t :=
    hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x 0)))
  have hx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      constantVelocityTransportSolution a u₀ (t, y 0)) _ x :=
    hD.comp x ((hasFDerivAt_const t x).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt)
  rw [hfun, LinearSystem.apply_def, ht.deriv, hx.fderiv]
  ext i
  simp [Matrix.smul_mulVec]

namespace Sharpness

/-- **The speed `1` is sharp.** If `u₀` is positive on `(−2, −1)`, then for every speed
`0 ≤ c < 1` and every time `0 < t < 1` there is a point `x` of the open cone `|x| < 1 − c t` at
which `u(t, x) = u₀(x − t)` is positive, namely `x = −1 + t (1 + c) / 2`. -/
theorem exists_norm_lt_and_transportSolution_pos
    (hpos : ∀ y ∈ Ioo (-2 : ℝ) (-1), 0 < u₀ y 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ < 1 - c * t ∧ 0 < transportSolution 1 u₀ t x 0 := by
  refine ⟨EuclideanSpace.single 0 (-1 + t * (1 + c) / 2), ?_, ?_⟩
  · have hle : t * (1 + c) / 2 ≤ 1 := by nlinarith
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  · simp only [transportSolution_def, PiLp.single_apply, ↓reduceIte, one_mul]
    exact hpos _ ⟨by nlinarith, by nlinarith⟩

/-- **The conclusion holds for the speed `1`.** If `u₀` vanishes outside `(−2, −1)`, then
`u(t, x) = u₀(x − t)` vanishes on the cone `|x| < 1 − t`. -/
theorem transportSolution_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1 - t) :
    transportSolution 1 u₀ t x = 0 := by
  rw [transportSolution_def, one_mul]
  refine hzero _ fun hy ↦ ?_
  have h0 : |x 0| < 1 - t := (by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  linarith [neg_abs_le (x 0), hy.2]

/-- The initial value `u₀(x)` vanishes on the ball `|x| < 1` when `u₀` vanishes outside
`(−2, −1)`. -/
theorem transportSolution_zero_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1) : transportSolution 1 u₀ 0 x = 0 :=
  transportSolution_eq_zero_of_norm_lt hzero (by simpa using hx)

end Sharpness

end TauCeti.SymmetricHyperbolic.Examples
