/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
public import TauCeti.Analysis.PDE.Transport.ConstantVelocity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Order.Star.Real

/-!
# Transport as a symmetric hyperbolic system

Transport `∂ₜu + a ∂ₓu = 0` with constant speed `a` on the line, as the system
`transportSystem a` (`A⁰ = 1`, `A¹ = a`, `B = 0`), with its coefficients as simp lemmas.

* It is symmetric hyperbolic with constant `1` (`isSymmetricHyperbolic_transportSystem`).
* Its speeds are exactly the `c ≥ |a|` (`isPropagationSpeed_transportSystem_iff`).
* For `u₀` of class `C¹`, `u(t, x) = u₀(x − a t)` (`transportSolution`, built on
  `constantVelocityTransportSolution`) is a classical solution with zero source
  (`isClassicalSolution_transportSolution`).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.Examples

/-- Transport with constant speed `a`. -/
noncomputable def transportSystem (a : ℝ) : LinearSystem 1 1 :=
  ⟨fun _ _ ↦ 1, fun _ _ _ ↦ a • 1, fun _ _ ↦ 0⟩

/-- The time coefficient of transport is `1`. -/
@[simp] theorem transportSystem_A0 (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).A0 t x = 1 := by
  rw [transportSystem]

/-- The spatial coefficient of transport with speed `a` is `a • 1`. -/
@[simp] theorem transportSystem_A (a : ℝ) (j : Fin 1) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).A j t x = a • 1 := by
  rw [transportSystem]

/-- The zeroth-order coefficient of transport is `0`. -/
@[simp] theorem transportSystem_B (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (transportSystem a).B t x = 0 := by
  rw [transportSystem]

/-- Transport with speed `a` is symmetric hyperbolic with constant `1`. -/
theorem isSymmetricHyperbolic_transportSystem (a : ℝ) :
    (transportSystem a).IsSymmetricHyperbolic 1 := by
  simp [LinearSystem.isSymmetricHyperbolic_iff, isSymm_one.smul a]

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

/-- The value of `transportSolution` at `(t, x)` is `u₀(x − a t)`. -/
@[simp]
theorem transportSolution_apply (a t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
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

end TauCeti.SymmetricHyperbolic.Examples
