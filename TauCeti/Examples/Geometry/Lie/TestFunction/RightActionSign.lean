/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.TestFunction.ConvolutionSupport
public import TauCeti.Geometry.Lie.TestFunction.Topology
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Lie.RightInvariantVectorField

/-!
# The sign in `R(X) R(a) = R(-L_X a)` on the real line

On `G = (ℝ, +)`, written multiplicatively, with `X = d/dx` (`unitVector`), the left derivative of
a test function is its ordinary derivative, `L_X a = a'` (`leftDeriv_unitVector_apply`, from
`leftDeriv_apply_eq_mul_deriv` for every `v ∈ Lie(G) = ℝ`). For the unbounded smooth function
`f(g) = g` and a test function `b`, the right action against Lebesgue measure is
`R(b) f (g) = ∫ b(y) (g + y) dy = g ∫ b + ∫ y b(y) dy` (`rightActionId`, `rightActionId_eq`). So:

* `R(X) R(a) f = ∫ a`: the derivative of `R(a) f` is the constant `∫ a`
  (`hasDerivAt_rightActionId`);
* `R(-L_X a) f = -∫ a'(y) (g + y) dy = ∫ a` by integration by parts, the same value
  (`rightActionId_neg_leftDeriv`);
* `R(L_X a) f = -∫ a` (`rightActionId_leftDeriv`), which differs from `∫ a` whenever `∫ a ≠ 0`,
  for instance for the bump `ψ` of `TauCeti.LieTestFunctionChecks.unitBump`
  (`rightActionId_leftDeriv_unitBump_ne`).

This fixes the sign in `R(X) R(a) = R(-L_X a)`, where `L_X a (y) = d/dt|₀ a(exp(tX) y)`.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), §2.4.2–§2.4.3.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.LieTestFunctionChecks

/-- On `Multiplicative ℝ`, which keeps the charts of `ℝ` (`Multiplicative.chartedSpace`), the
manifold derivative of `f` at `g` is the ordinary derivative of `f ∘ ofAdd` at `g.toAdd`. -/
private theorem mfderiv_apply_eq_fderiv_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : Multiplicative ℝ → F) (g : Multiplicative ℝ)
    (v : TangentSpace 𝓘(ℝ) g) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, F) f g v =
      fderiv ℝ (fun x : ℝ ↦ f (Multiplicative.ofAdd x)) g.toAdd (@id ℝ v) :=
  -- The charts of `Multiplicative ℝ` are those of `ℝ`, so `mfderiv` of `f` at `g` is by definition
  -- `mfderiv` of `f ∘ ofAdd` at `g.toAdd` on the normed space `ℝ`.
  congrArg (fun L : ℝ →L[ℝ] F ↦ L v)
    (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun x : ℝ ↦ f (Multiplicative.ofAdd x)) (x := g.toAdd))

/-- The self-map version of `mfderiv_apply_eq_fderiv_apply`: for `f : Multiplicative ℝ →
Multiplicative ℝ`, the manifold derivative of `f` at `g` is the ordinary derivative of
`toAdd ∘ f ∘ ofAdd` at `g.toAdd`. -/
private theorem mfderiv_apply_eq_fderiv_apply_self (f : Multiplicative ℝ → Multiplicative ℝ)
    (g : Multiplicative ℝ) (v : TangentSpace 𝓘(ℝ) g) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ) f g v : ℝ) =
      fderiv ℝ (fun x : ℝ ↦ (f (Multiplicative.ofAdd x)).toAdd) g.toAdd (@id ℝ v) :=
  -- As in `mfderiv_apply_eq_fderiv_apply`, both charts are those of `ℝ`.
  mfderiv_apply_eq_fderiv_apply (fun x ↦ (f x).toAdd) g v

/-- On `Multiplicative ℝ`, the manifold derivative of `f` at `g` along `v` is `v` times the
ordinary derivative of `f ∘ ofAdd` at `g.toAdd`. -/
private theorem mvfderiv_apply_eq_smul_deriv (f : Multiplicative ℝ → ℂ) (g : Multiplicative ℝ)
    (v : TangentSpace 𝓘(ℝ) g) :
    mvfderiv 𝓘(ℝ) f g v = @id ℝ v • deriv (fun x : ℝ ↦ f (Multiplicative.ofAdd x)) g.toAdd := by
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_apply_eq_fderiv_apply, fderiv_eq_smul_deriv]

/-- **Left differentiation on the real line.** On `G = (ℝ, +)`, written multiplicatively, the left
derivative `L_v a` of a test function along `v ∈ Lie(G) = ℝ` is `v` times the ordinary derivative:
`L_v a (g) = v · a'(g)`. -/
theorem leftDeriv_apply_eq_mul_deriv (v : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ))
    (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (g : Multiplicative ℝ) :
    LieTestFunction.leftDeriv v a g =
      ((@id ℝ v : ℝ) : ℂ) * deriv (fun x : ℝ ↦ a (Multiplicative.ofAdd x)) g.toAdd := by
  rw [LieTestFunction.leftDeriv_apply]
  -- The right-invariant vector field of `v` is the constant `v`: right multiplication by `g` is
  -- the translation `x ↦ x + g`.
  have hv : (mulRightInvariantVectorField v g : ℝ) = v := by
    rw [mulRightInvariantVectorField_apply, mfderiv_apply_eq_fderiv_apply_self]
    simp [toAdd_mul, fderiv_add_const]
    -- `@id ℝ v` is `v : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ)` read in its model space `ℝ`.
    rfl
  rw [mvfderiv_apply_eq_smul_deriv, hv, Complex.real_smul]

/-- The unit vector `d/dx` of the Lie algebra `ℝ` of `(ℝ, +)`. -/
def unitVector : GroupLieAlgebra 𝓘(ℝ) (Multiplicative ℝ) := (1 : ℝ)

/-- `L_{d/dx} a = a'`. -/
theorem leftDeriv_unitVector_apply (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ))
    (g : Multiplicative ℝ) :
    LieTestFunction.leftDeriv unitVector a g =
      deriv (fun x : ℝ ↦ a (Multiplicative.ofAdd x)) g.toAdd := by
  rw [leftDeriv_apply_eq_mul_deriv]
  simp [unitVector]

/-- The right action `R(b) f (g) = ∫ b(y) f(g + y) dy` of a test function `b` on the unbounded
smooth function `f(g) = g` of the real line, against Lebesgue measure. -/
def rightActionId (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) : ℂ :=
  ∫ y : ℝ, b (Multiplicative.ofAdd y) * ((t + y : ℝ) : ℂ)

private theorem continuous_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    Continuous fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  b.contMDiff.continuous.comp continuous_ofAdd

private theorem hasCompactSupport_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    HasCompactSupport fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  b.hasCompactSupport.comp_homeomorph Homeomorph.ofAdd

private theorem contDiff_coe (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) :
    ContDiff ℝ ∞ fun y : ℝ ↦ b (Multiplicative.ofAdd y) :=
  -- `Multiplicative ℝ` keeps the charts of `ℝ` (`Multiplicative.chartedSpace`), so `b` read
  -- through `ofAdd` is smooth on the normed space `ℝ` exactly when `b` is smooth on the manifold.
  contMDiff_iff_contDiff.1 b.contMDiff

private theorem integrable_mul (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) {u : ℝ → ℂ}
    (hu : Continuous u) : Integrable fun y : ℝ ↦ b (Multiplicative.ofAdd y) * u y :=
  ((continuous_coe b).mul hu).integrable_of_hasCompactSupport
    ((hasCompactSupport_coe b).mul_right)

/-- `R(b) f (t) = t ∫ b + ∫ y b(y) dy`. -/
theorem rightActionId_eq (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId b t = t * (∫ y : ℝ, b (Multiplicative.ofAdd y)) +
      ∫ y : ℝ, b (Multiplicative.ofAdd y) * (y : ℂ) := by
  rw [rightActionId, ← integral_const_mul, ← integral_add
    ((integrable_mul b continuous_const).congr (.of_forall fun y ↦ by ring))
    (integrable_mul b Complex.continuous_ofReal)]
  congr 1
  ext y
  push_cast
  ring

/-- **`R(X) R(a) f = ∫ a`**: the derivative of `R(a) f` is the constant `∫ a`. -/
theorem hasDerivAt_rightActionId (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rightActionId a s) (∫ y : ℝ, a (Multiplicative.ofAdd y)) t := by
  simp_rw [rightActionId_eq]
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
    (∫ y : ℝ, a (Multiplicative.ofAdd y))
  simpa using h.add_const (∫ y : ℝ, a (Multiplicative.ofAdd y) * (y : ℂ))

/-- **`R(L_X a) f = -∫ a`**, by integration by parts: `∫ a'(y) (t + y) dy = -∫ a`. -/
theorem rightActionId_leftDeriv (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (LieTestFunction.leftDeriv unitVector a) t =
      -∫ y : ℝ, a (Multiplicative.ofAdd y) := by
  set V : ℝ → ℂ := fun y ↦ a (Multiplicative.ofAdd y)
  have hV := contDiff_coe a
  have hV' : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hVc : HasCompactSupport (deriv V) := (hasCompactSupport_coe a).deriv
  have hU : Continuous fun y : ℝ ↦ ((t + y : ℝ) : ℂ) := by fun_prop
  simp_rw [rightActionId, leftDeriv_unitVector_apply, toAdd_ofAdd]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ)
    (u := fun y : ℝ ↦ ((t + y : ℝ) : ℂ)) (u' := fun _ ↦ 1) (v := V) (v' := deriv V)
    (fun x _ ↦ by simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_add (t : ℂ)))
    (fun x _ ↦ (hV.differentiable (by simp) x).hasDerivAt)
    ((hU.mul hV').integrable_of_hasCompactSupport hVc.mul_left)
    ((integrable_mul a continuous_const (u := fun _ ↦ (1 : ℂ))).congr
      (.of_forall fun y ↦ by simp [V]))
    ((integrable_mul a hU).congr
      (.of_forall fun y ↦ by simp [V, mul_comm]))
  simpa [mul_comm] using h

/-- The right action `R(b) f` is linear in `b`; in particular `R(-b) f = -R(b) f`. -/
theorem rightActionId_neg (b : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (-b) t = -rightActionId b t := by
  simp_rw [rightActionId, neg_apply, neg_mul, integral_neg]

/-- **`R(-L_X a) f = ∫ a = R(X) R(a) f`.** -/
theorem rightActionId_neg_leftDeriv (a : LieTestFunction 𝓘(ℝ) (Multiplicative ℝ)) (t : ℝ) :
    rightActionId (-LieTestFunction.leftDeriv unitVector a) t =
      ∫ y : ℝ, a (Multiplicative.ofAdd y) := by
  rw [rightActionId_neg, rightActionId_leftDeriv, neg_neg]

/-- The bump `ψ` has positive integral, so `∫ ψ ≠ 0`. -/
theorem integral_unitBump_ne_zero : ∫ y : ℝ, unitBump (Multiplicative.ofAdd y) ≠ 0 := by
  simp_rw [unitBump_apply, toAdd_ofAdd]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (bump.integral_pos (μ := volume)).ne'

/-- **The opposite sign is wrong**: for the bump `ψ`, `R(L_X ψ) f = -∫ ψ` differs from
`R(X) R(ψ) f = ∫ ψ`. -/
theorem rightActionId_leftDeriv_unitBump_ne (t : ℝ) :
    rightActionId (LieTestFunction.leftDeriv unitVector unitBump) t ≠
      ∫ y : ℝ, unitBump (Multiplicative.ofAdd y) := by
  rw [rightActionId_leftDeriv]
  intro h
  exact integral_unitBump_ne_zero (by linear_combination -h / 2)

end TauCeti.LieTestFunctionChecks
