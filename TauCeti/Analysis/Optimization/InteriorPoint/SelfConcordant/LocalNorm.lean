/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Symmetric
import TauCeti.LinearAlgebra.BilinearForm.TrilinearBound

/-!
# The local norm and the basic inequality for self-concordant functions

The *local norm* of a direction `h` at a point `x` of a twice differentiable function `f` is
`|h|ₓ = √(D²f(x)[h, h])`, the length of `h` for the Hessian of `f` at `x`. For a convex function
it is a seminorm, and it is a norm exactly when the Hessian is positive definite.

The defining inequality of a self-concordant function bounds the third derivative in a single
direction by the local norm: `|D³f(x)[v, v, v]| ≤ 2 |v|ₓ ^ 3`. The *basic inequality*
`SelfConcordantOn.abs_third_le_localNorm` extends it to three independent directions,
`|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`. It follows from a bound for symmetric trilinear forms
(`TauCeti.abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt`), because `D³f(x)` is symmetric
and `D²f(x)` is positive semidefinite for a function that is `C³` and convex near `x`.

## Main definitions

* `TauCeti.localNorm f x h`: the local norm `√(D²f(x)[h, h])`.

## Main results

* `TauCeti.SelfConcordantOn.abs_third_le_localNorm`: the basic inequality
  `|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`.
* `TauCeti.SelfConcordantOn.sq_localNorm`: the square of the local norm is `D²f(x)[h, h]`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item 0, and the exercises of §2.3.
-/

public section

open Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *local norm* of a direction `h` at a point `x` for a function `f`, namely
`|h|ₓ = √(D²f(x)[h, h])`, the length of `h` for the Hessian of `f` at `x`. It is a seminorm when
`f` is convex near `x`. -/
noncomputable def localNorm (f : E → ℝ) (x h : E) : ℝ :=
  √(fderiv ℝ (fderiv ℝ f) x h h)

theorem localNorm_def (f : E → ℝ) (x h : E) :
    localNorm f x h = √(fderiv ℝ (fderiv ℝ f) x h h) :=
  (rfl)

theorem localNorm_nonneg (f : E → ℝ) (x h : E) : 0 ≤ localNorm f x h :=
  Real.sqrt_nonneg _

@[simp]
theorem localNorm_zero (f : E → ℝ) (x : E) : localNorm f x 0 = 0 := by
  simp [localNorm_def]

theorem localNorm_smul (f : E → ℝ) (x : E) (c : ℝ) (h : E) :
    localNorm f x (c • h) = |c| * localNorm f x h := by
  have h2 : fderiv ℝ (fderiv ℝ f) x (c • h) (c • h) = (c * c) * fderiv ℝ (fderiv ℝ f) x h h := by
    simp [mul_assoc]
  rw [localNorm_def, h2, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  rfl

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E}

/-- The square of the local norm of a self-concordant function is its second derivative:
the radicand `D²f(x)[h, h]` is nonnegative by convexity. -/
theorem sq_localNorm (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (h : E) :
    localNorm f x h ^ 2 = fderiv ℝ (fderiv ℝ f) x h h :=
  Real.sq_sqrt (hf.fderiv_fderiv_self_nonneg hx h)

/-- **The basic inequality.** For a self-concordant function `f` on `U` and `x ∈ U`,
`|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`: the defining inequality, which concerns a single
direction, holds for three independent directions with the same constant. -/
theorem abs_third_le_localNorm (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (h₁ h₂ h₃ : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h₁ h₂ h₃| ≤
      2 * localNorm f x h₁ * localNorm f x h₂ * localNorm f x h₃ := by
  have hc : ContDiffAt ℝ 3 f x := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)
  have hsmooth (k : ℕ) (hk : (k : ℕ∞ω) ≤ 3) : minSmoothness ℝ k ≤ 3 := by
    rwa [minSmoothness_of_isRCLikeNormedField]
  -- The second derivative is symmetric, and so is the third in all three arguments.
  have hQsymm (u v : E) :
      fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
    simpa [iteratedFDeriv_two_apply] using (hc.iteratedFDeriv_comp_perm_of_minSmoothness_le
      (hsmooth 2 (by norm_num)) ![v, u] (Equiv.swap 0 1))
  have hl (u v w : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
    simpa [iteratedFDeriv_three_apply] using (hc.iteratedFDeriv_comp_perm_of_minSmoothness_le
      (hsmooth 3 (by norm_num)) ![v, u, w] (Equiv.swap 0 1))
  have hr (u v w : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    simpa [iteratedFDeriv_three_apply, h0] using (hc.iteratedFDeriv_comp_perm_of_minSmoothness_le
      (hsmooth 3 (by norm_num)) ![u, w, v] (Equiv.swap 1 2))
  have diag (u : E) : |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u u u| ≤
      2 * √(fderiv ℝ (fderiv ℝ f) x u u) ^ 3 := by
    have hnn := hf.fderiv_fderiv_self_nonneg hx u
    have h3 : fderiv ℝ (fderiv ℝ f) x u u ^ ((3 : ℝ) / 2) =
        √(fderiv ℝ (fderiv ℝ f) x u u) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    exact (hf.abs_fderiv_fderiv_fderiv_le hx u).trans_eq (by rw [h3])
  -- The Hessian and the third derivative at `x`, as bilinear and trilinear forms.
  let Q : LinearMap.BilinForm ℝ E := (fderiv ℝ (fderiv ℝ f) x).toBilinForm
  let T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u).toBilinForm
      map_add' := fun u v ↦ by ext a b; simp
      map_smul' := fun c u ↦ by ext a b; simp }
  have hQ : Q.IsPosSemidef := ⟨⟨hQsymm⟩, ⟨fun u ↦ hf.fderiv_fderiv_self_nonneg hx u⟩⟩
  exact abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt (Q := Q) (T := T) hQ hl hr diag h₁ h₂ h₃

end SelfConcordantOn

end TauCeti
