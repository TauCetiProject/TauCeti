/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.SquareRootSeminorm
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.BilinearForm.TrilinearBound
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# The local norm and the basic inequality for self-concordant functions

The *local norm* of a direction `h` at a point `x` of a twice differentiable function `f` is
`|h|ₓ = √(D²f(x)[h, h])`. Where `D²f(x)[h, h] ≥ 0` it is the length of `h` for the Hessian of `f`
at `x`, and where `D²f(x)[h, h] < 0` it is `0`. When `D²f(x)[h, h] ≥ 0` for every `h`, for instance
for a convex `C²` function, it is a seminorm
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
  local norm is `D²f(x)[h, h]`, where that is nonnegative, so in particular for a self-concordant
  function.
* `TauCeti.localNorm_add_le`, `TauCeti.SelfConcordantOn.localNorm_add_le`: the triangle inequality
  `|u + v|ₓ ≤ |u|ₓ + |v|ₓ`, where `D²f(x)[h, h] ≥ 0` for every `h`, so in particular for a
  self-concordant function.
* `TauCeti.fderiv_fderiv_self_nonneg_of_pos`: a positive definite Hessian is nonnegative on the
  diagonal, so that the two results above apply to it.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996, §2.2, item 0, and the exercises of §2.3.
-/

public section

namespace TauCeti

section TopologicalModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The *local norm* of a direction `h` at a point `x` for a function `f`, namely
`|h|ₓ = √(D²f(x)[h, h])`. Where `D²f(x)[h, h] ≥ 0` it is the length of `h` for the Hessian of `f`
at `x`, and where `D²f(x)[h, h] < 0` it is `0`. It is a seminorm when `D²f(x)[h, h] ≥ 0` for every
`h`, for instance when `f` is convex and `C²` near `x`. If `fderiv ℝ f` is not differentiable at
`x`, the second derivative is `0` by the convention for `fderiv`, and so is the local norm. -/
noncomputable def localNorm (f : E → ℝ) (x h : E) : ℝ :=
  √(fderiv ℝ (fderiv ℝ f) x h h)

/-- The defining formula of `TauCeti.localNorm`. -/
theorem localNorm_def (f : E → ℝ) (x h : E) :
    localNorm f x h = √(fderiv ℝ (fderiv ℝ f) x h h) :=
  (rfl)

/-- The local norm is nonnegative. -/
@[simp]
theorem localNorm_nonneg (f : E → ℝ) (x h : E) : 0 ≤ localNorm f x h := by
  rw [localNorm_def]
  exact Real.sqrt_nonneg _

grind_pattern localNorm_nonneg => localNorm f x h

/-- The local norm of the zero direction is zero. -/
@[simp]
theorem localNorm_zero (f : E → ℝ) (x : E) : localNorm f x 0 = 0 := by
  simp [localNorm_def]

/-- The local norm of `h` vanishes exactly when `D²f(x)[h, h] ≤ 0`. -/
theorem localNorm_eq_zero_iff {f : E → ℝ} {x h : E} :
    localNorm f x h = 0 ↔ fderiv ℝ (fderiv ℝ f) x h h ≤ 0 := by
  rw [localNorm_def, Real.sqrt_eq_zero']

/-- The local norm is absolutely homogeneous: `|c • h|ₓ = |c| |h|ₓ`. -/
@[simp]
theorem localNorm_smul (f : E → ℝ) (x : E) (c : ℝ) (h : E) :
    localNorm f x (c • h) = |c| * localNorm f x h := by
  simpa only [localNorm_def, LinearMap.BilinMap.toQuadraticMap_apply,
    ContinuousLinearMap.toBilinForm_apply] using
    QuadraticMap.sqrt_map_smul (fderiv ℝ (fderiv ℝ f) x).toBilinForm.toQuadraticMap c h

/-- The local norm is invariant under negation. -/
@[simp]
theorem localNorm_neg (f : E → ℝ) (x h : E) : localNorm f x (-h) = localNorm f x h := by
  simpa using localNorm_smul f x (-1) h

/-- The local norm of `u - v` equals that of `v - u`. -/
theorem localNorm_sub_rev (f : E → ℝ) (x u v : E) :
    localNorm f x (u - v) = localNorm f x (v - u) := by
  rw [← localNorm_neg, neg_sub]

/-- The square of the local norm is the second derivative, where the latter is nonnegative. -/
@[simp]
theorem sq_localNorm_of_nonneg {f : E → ℝ} {x h : E} (hnn : 0 ≤ fderiv ℝ (fderiv ℝ f) x h h) :
    localNorm f x h ^ 2 = fderiv ℝ (fderiv ℝ f) x h h := by
  rw [localNorm_def, Real.sq_sqrt hnn]

/-- A positive definite Hessian is nonnegative on the diagonal, which is the hypothesis of
`TauCeti.sq_localNorm_of_nonneg` and `TauCeti.localNorm_add_le`. -/
theorem fderiv_fderiv_self_nonneg_of_pos {f : E → ℝ} {x : E}
    (hpd : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hpd v hv).le

/-- **The triangle inequality for the local norm.** If `D²f(x)[h, h] ≥ 0` for every `h`, then
`|u + v|ₓ ≤ |u|ₓ + |v|ₓ`. -/
theorem localNorm_add_le {f : E → ℝ} {x : E} (hnn : ∀ h, 0 ≤ fderiv ℝ (fderiv ℝ f) x h h)
    (u v : E) : localNorm f x (u + v) ≤ localNorm f x u + localNorm f x v := by
  -- The Hessian as a sesquilinear form: conjugation on `ℝ` is the identity by definition.
  obtain ⟨a, ha⟩ : ∃ a : E →ₗ⋆[ℝ] E →ₗ[ℝ] ℝ, ∀ u v, a u v = fderiv ℝ (fderiv ℝ f) x u v :=
    ⟨(fderiv ℝ (fderiv ℝ f) x).toBilinForm, ContinuousLinearMap.toBilinForm_apply _⟩
  have hc := LinearMap.convexOn_re_apply_self (𝕜 := ℝ) (a := a)
    (by simpa only [RCLike.re_to_real, ha] using hnn)
  simp only [RCLike.re_to_real, ha] at hc
  simp only [localNorm_def]
  exact sqrt_add_le_of_convexOn_smul_sq hc (fun c h ↦ by simp [sq, mul_assoc]) u v

end TopologicalModule

namespace SelfConcordantOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E}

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
    rw [Real.pow_sqrt_eq_rpow (hf.fderiv_fderiv_self_nonneg hx u), Nat.cast_ofNat]
    exact hf.abs_fderiv_fderiv_fderiv_le hx u
  -- The Hessian and the third derivative at `x`, as bilinear and trilinear forms.
  obtain ⟨Q, hQ⟩ : ∃ Q : LinearMap.BilinForm ℝ E, ∀ u v, Q u v = fderiv ℝ (fderiv ℝ f) x u v :=
    ⟨(fderiv ℝ (fderiv ℝ f) x).toBilinForm, fun _ _ ↦ by simp⟩
  obtain ⟨T, hT⟩ : ∃ T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      ∀ u v w, T u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w :=
    ⟨ContinuousLinearMap.toLinearMap₁₂.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).toLinearMap,
      fun _ _ _ ↦ by simp⟩
  simp only [localNorm_def, ← hQ, ← hT] at hl hr diag ⊢
  exact abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt hl hr diag h₁ h₂ h₃

end SelfConcordantOn

end TauCeti
