/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.LinearAlgebra.BilinearForm.TrilinearBound

/-!
# The local norm and the basic inequality for self-concordant functions

The *local norm* of a direction `h` at a point `x` of a twice differentiable function `f` is
`|h|ₓ = √(D²f(x)[h, h])`, the length of `h` for the Hessian of `f` at `x`. When
`D²f(x)[h, h] ≥ 0` for every `h`, for instance for a convex `C²` function, it is a seminorm
(`TauCeti.localNorm_smul`, `TauCeti.localNorm_add_le`), and a norm exactly when the Hessian is
positive definite.

The defining inequality of a self-concordant function bounds the third derivative in a single
direction by the local norm: `|D³f(x)[v, v, v]| ≤ 2 |v|ₓ ^ 3`. The *basic inequality*
`SelfConcordantOn.abs_third_le_localNorm` extends it to three independent directions,
`|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`. It follows from a bound for symmetric trilinear forms
(`TauCeti.abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt`), because `D³f(x)` is symmetric
for a function that is `C³` at `x`.

## Main definitions

* `TauCeti.localNorm f x h`: the local norm `√(D²f(x)[h, h])`.

## Main results

* `TauCeti.SelfConcordantOn.abs_third_le_localNorm`: the basic inequality
  `|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`.
* `TauCeti.sq_localNorm_of_nonneg`, `TauCeti.SelfConcordantOn.sq_localNorm`: the square of the
  local norm is `D²f(x)[h, h]`.
* `TauCeti.localNorm_add_le`, `TauCeti.SelfConcordantOn.localNorm_add_le`: the triangle inequality
  `|u + v|ₓ ≤ |u|ₓ + |v|ₓ`.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item 0, and the exercises of §2.3.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *local norm* of a direction `h` at a point `x` for a function `f`, namely
`|h|ₓ = √(D²f(x)[h, h])`, the length of `h` for the Hessian of `f` at `x`. It is a seminorm when
`D²f(x)[h, h] ≥ 0` for every `h`, for instance when `f` is convex and `C²` near `x`. -/
noncomputable def localNorm (f : E → ℝ) (x h : E) : ℝ :=
  √(fderiv ℝ (fderiv ℝ f) x h h)

theorem localNorm_def (f : E → ℝ) (x h : E) :
    localNorm f x h = √(fderiv ℝ (fderiv ℝ f) x h h) :=
  (rfl)

@[simp, grind .]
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

/-- The square of the local norm is the second derivative, where the latter is nonnegative. -/
theorem sq_localNorm_of_nonneg {f : E → ℝ} {x h : E} (hnn : 0 ≤ fderiv ℝ (fderiv ℝ f) x h h) :
    localNorm f x h ^ 2 = fderiv ℝ (fderiv ℝ f) x h h :=
  Real.sq_sqrt hnn

/-- **The triangle inequality for the local norm.** If `D²f(x)[h, h] ≥ 0` for every `h`, then
`|u + v|ₓ ≤ |u|ₓ + |v|ₓ`. -/
theorem localNorm_add_le {f : E → ℝ} {x : E} (hnn : ∀ h, 0 ≤ fderiv ℝ (fderiv ℝ f) x h h)
    (u v : E) : localNorm f x (u + v) ≤ localNorm f x u + localNorm f x v := by
  set D := fderiv ℝ (fderiv ℝ f) x
  have hexp (t : ℝ) :
      D (u + t • v) (u + t • v) = D v v * t * t + (D u v + D v u) * t + D u u := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  -- Cauchy-Schwarz, from the nonnegativity of `t ↦ D (u + t v) (u + t v)`
  have hdisc := discrim_le_zero (a := D v v) (b := D u v + D v u) (c := D u u)
    fun t ↦ by linarith [hnn (u + t • v), hexp t]
  have hcs : D u v + D v u ≤ 2 * (localNorm f x u * localNorm f x v) := by
    have hu := localNorm_nonneg f x u
    have hv := localNorm_nonneg f x v
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, sq_localNorm_of_nonneg (hnn u), sq_localNorm_of_nonneg (hnn v)]
    unfold discrim at hdisc
    linarith
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (localNorm_nonneg f x u) (localNorm_nonneg f x v), ?_⟩
  rw [add_sq, sq_localNorm_of_nonneg (hnn u), sq_localNorm_of_nonneg (hnn v)]
  have := hexp 1
  simp only [one_smul, mul_one] at this
  linarith

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E}

/-- The square of the local norm of a self-concordant function is its second derivative:
the radicand `D²f(x)[h, h]` is nonnegative by convexity. -/
theorem sq_localNorm (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (h : E) :
    localNorm f x h ^ 2 = fderiv ℝ (fderiv ℝ f) x h h :=
  sq_localNorm_of_nonneg (hf.fderiv_fderiv_self_nonneg hx h)

/-- The triangle inequality for the local norm of a self-concordant function at a point of `U`. -/
theorem localNorm_add_le (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (u v : E) :
    localNorm f x (u + v) ≤ localNorm f x u + localNorm f x v :=
  TauCeti.localNorm_add_le (hf.fderiv_fderiv_self_nonneg hx) u v

/-- **The basic inequality.** For a self-concordant function `f` on `U` and `x ∈ U`,
`|D³f(x)[h₁, h₂, h₃]| ≤ 2 |h₁|ₓ |h₂|ₓ |h₃|ₓ`: the defining inequality, which concerns a single
direction, holds for three independent directions with the same constant. -/
theorem abs_third_le_localNorm (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (h₁ h₂ h₃ : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x h₁ h₂ h₃| ≤
      2 * localNorm f x h₁ * localNorm f x h₂ * localNorm f x h₃ := by
  have hc : ContDiffAt ℝ 3 f x := hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)
  -- The third derivative is symmetric in all three arguments.
  have hl (u v w : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w :=
    congr($(((hc.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
      (by norm_num [minSmoothness_of_isRCLikeNormedField])).eq u v) w)
  have hr (u v w : E) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v :=
    fderiv_fderiv_fderiv_apply_comm hc (by norm_num [minSmoothness_of_isRCLikeNormedField]) u v w
  have diag (u : E) : |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u u u| ≤
      2 * √(fderiv ℝ (fderiv ℝ f) x u u) ^ 3 := by
    rw [← Real.rpow_ofNat, ← Real.rpow_div_two_eq_sqrt 3 (hf.fderiv_fderiv_self_nonneg hx u)]
    exact hf.abs_fderiv_fderiv_fderiv_le hx u
  -- The Hessian and the third derivative at `x`, as bilinear and trilinear forms.
  exact abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt
    (Q := (fderiv ℝ (fderiv ℝ f) x).toBilinForm)
    (T := ContinuousLinearMap.toLinearMap₁₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).toLinearMap)
    hl hr diag h₁ h₂ h₃

end SelfConcordantOn

end TauCeti
