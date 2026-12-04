/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Star.Real

/-!
# Sharpness of the speed in finite propagation

Finite propagation speed says: if `c` is a speed of a symmetric hyperbolic system, the initial
value vanishes on the ball `B(x₀, R)` and the source vanishes on the open cone
`{(t, x) : ‖x − x₀‖ < R − c t}`, then the solution vanishes on that cone. This file checks on
transport `∂ₜu + ∂ₓu = 0`, whose least speed is `1`, that the speed in the cone cannot be
lowered.

Let `S` be the transport system `A⁰ = 1`, `A¹ = 1`, `B = 0` (`Examples.Sharpness.unitTransport`);
its speeds are exactly the `c ≥ 1` (`Examples.Sharpness.isPropagationSpeed_unitTransport_iff`).
Take `x₀ = 0`, `R = 1` and initial data `u₀ ≥ 0` positive exactly on `(−2, −1)`. For `u₀` of
class `C¹` the classical solution with zero source is `u(t, x) = u₀(x − t)`
(`Examples.Sharpness.isClassicalSolution_transportSolution`), so `u(t, ·)` is positive exactly on
`(−2 + t, −1 + t)`, and `u₀` vanishes on `B(0, 1)`.

* For `0 ≤ c < 1` and every `0 < t < 1`, the translated support meets the cone
  `|x| < 1 − c t`: at `x = −1 + t (1 + c) / 2` the solution is positive
  (`Examples.Sharpness.exists_norm_lt_and_transport_pos`). So the conclusion fails for every
  speed below `1`.
* For `c = 1` the conclusion holds: `u(t, x) = 0` whenever `0 ≤ t` and `|x| < 1 − t`
  (`Examples.Sharpness.transport_eq_zero_of_norm_lt`).
-/

public section

open Matrix Set

namespace TauCeti.SymmetricHyperbolic.Examples.Sharpness

/-- Transport `∂ₜu + ∂ₓu = 0` as a linear system: `A⁰ = 1`, `A¹ = 1`, `B = 0`. -/
noncomputable def unitTransport : LinearSystem 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩

/-- The speeds of unit transport are exactly the numbers `c ≥ 1`. -/
theorem isPropagationSpeed_unitTransport_iff (c : ℝ) :
    unitTransport.IsPropagationSpeed c ↔ 1 ≤ c := by
  simp only [unitTransport, LinearSystem.isPropagationSpeed_iff, Fin.sum_univ_one,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
  constructor
  · rintro ⟨-, h⟩
    simpa using h 0 0 (EuclideanSpace.single 0 1) (by simp) ![1]
  · intro hc
    refine ⟨zero_le_one.trans hc, fun _ _ direction hdir ξ ↦ ?_⟩
    have hd : |direction 0| ≤ 1 := by
      simpa using (PiLp.norm_apply_le direction 0).trans hdir
    have hξ : 0 ≤ ξ ⬝ᵥ ξ := by simpa only [star_trivial] using dotProduct_self_star_nonneg ξ
    rw [abs_of_nonneg hξ]
    exact mul_le_mul_of_nonneg_right (hd.trans hc) hξ

variable {u₀ : ℝ → Fin 1 → ℝ}

/-- The solution `u(t, x) = u₀(x − t)` of transport with unit speed. -/
def transportSolution (u₀ : ℝ → Fin 1 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Fin 1 → ℝ :=
  u₀ (x 0 - t)

/-- The defining formula of `transportSolution`. -/
theorem transportSolution_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    transportSolution u₀ t x = u₀ (x 0 - t) := by
  rw [transportSolution]

/-- For `u₀` of class `C¹`, `u(t, x) = u₀(x − t)` is a classical solution of unit transport with
zero source on `[0, T]`. -/
theorem isClassicalSolution_transportSolution (T : ℝ) (hu₀ : ContDiff ℝ 1 u₀) :
    unitTransport.IsClassicalSolution 0 T (transportSolution u₀) := by
  have h0 : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  have hlin : ContDiff ℝ 1 fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0 - p.1 :=
    h0.sub contDiff_fst
  refine (LinearSystem.isClassicalSolution_iff _ _ _ _).mpr
    ⟨(hu₀.comp hlin).contDiffOn, fun t _ x ↦ ?_⟩
  have hd := (hu₀.differentiable one_ne_zero (x 0 - t)).hasDerivAt
  have hin : HasDerivAt (fun s ↦ x 0 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (x 0)
  have ht : HasDerivAt (fun s ↦ u₀ (x 0 - s)) ((-1 : ℝ) • deriv u₀ (x 0 - t)) t :=
    hd.scomp t hin
  have hin' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - t)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const _
  have hx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ u₀ (y 0 - t)) _ x :=
    hd.hasFDerivAt.comp x hin'
  have hfun : transportSolution u₀ = fun t x ↦ u₀ (x 0 - t) := rfl
  rw [hfun, LinearSystem.apply_def, ht.deriv, hx.fderiv]
  ext i
  simp [unitTransport]

/-- **The speed `1` is sharp.** If `u₀` is positive on `(−2, −1)`, then for every speed
`0 ≤ c < 1` and every time `0 < t < 1` there is a point `x` of the open cone `|x| < 1 − c t` at
which `u(t, x) = u₀(x − t)` is positive, namely `x = −1 + t (1 + c) / 2`. -/
theorem exists_norm_lt_and_transport_pos (hpos : ∀ y ∈ Ioo (-2 : ℝ) (-1), 0 < u₀ y 0) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ < 1 - c * t ∧ 0 < transportSolution u₀ t x 0 := by
  refine ⟨EuclideanSpace.single 0 (-1 + t * (1 + c) / 2), ?_, ?_⟩
  · have hle : t * (1 + c) / 2 ≤ 1 := by nlinarith
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  · simp only [transportSolution_def, PiLp.single_apply, ↓reduceIte]
    exact hpos _ ⟨by nlinarith, by nlinarith⟩

/-- **The conclusion holds for the speed `1`.** If `u₀` vanishes outside `(−2, −1)`, then
`u(t, x) = u₀(x − t)` vanishes on the cone `|x| < 1 − t`, `t ≥ 0`. -/
theorem transport_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0) {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1 - t) : transportSolution u₀ t x = 0 := by
  rw [transportSolution_def]
  refine hzero _ fun hy ↦ ?_
  have h0 : |x 0| < 1 - t := (by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  linarith [neg_abs_le (x 0), hy.2]

/-- The initial value `u₀(x)` vanishes on the ball `|x| < 1` when `u₀` vanishes outside
`(−2, −1)`. -/
theorem transport_zero_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1) : transportSolution u₀ 0 x = 0 :=
  transport_eq_zero_of_norm_lt hzero (by simpa using hx)

end TauCeti.SymmetricHyperbolic.Examples.Sharpness
