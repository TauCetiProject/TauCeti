/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.FormOperator

/-!
# Checks for the operator of a shifted coercive form

On `V = H = ℝ` with `J = id`, the form `Q(u, v) = q u v` represents multiplication by `q`. These
checks compute the solution operator `S` of a shift `B = Q + c ⟪J·, J·⟫` and the form operator
`A = S⁻¹ - c` in the two examples of the roadmap, which pin down the conventions:

* `Q(u, v) = 2 u v`, `c = 0`: the solution map sends `h` to `h / 2`, so `S = ½ Id` and `A = 2 Id`,
  the multiplication `Q` represents. Exchanging the two entries of the graph would give `½ Id`
  instead.
* `Q(u, v) = -u v`: the shift `c = 1` gives `B = 0`, which is not coercive; `c = 2` gives
  `B(u, v) = u v`, `S = Id` and `A = S⁻¹ - 2 = -Id`; `c = 3` gives `S = ½ Id` and the same
  `A = 2 - 3 = -Id`. The sign error `S⁻¹ + c` would give `3 Id`.
-/

public section

noncomputable section

open LinearPMap
open scoped InnerProductSpace

namespace IsCoercive

/-- On `ℝ` with `J = id`, the form operator of `Q(u, v) = q u v` is multiplication by `q`, for
every admissible shift. -/
theorem formOperator_apply_of_mul {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ} (hB : IsCoercive B) {q c : ℝ}
    (hBQ : ∀ u v, B u v = q • ContinuousLinearMap.mul ℝ ℝ u v + c * ⟪u, v⟫_ℝ)
    (x : (hB.formOperator (ContinuousLinearMap.id ℝ ℝ) c).domain) :
    hB.formOperator (ContinuousLinearMap.id ℝ ℝ) c x = q * x := by
  have hJ : DenseRange (ContinuousLinearMap.id ℝ ℝ) := Function.Surjective.denseRange
    fun x ↦ ⟨x, rfl⟩
  obtain ⟨u, hu, hQ⟩ := (hB.mem_graph_formOperator_iff (Q := q • ContinuousLinearMap.mul ℝ ℝ) hJ
    (fun u v ↦ by simpa using hBQ u v)).1 ((hB.formOperator _ c).mem_graph x)
  have h := hQ 1
  simp only [ContinuousLinearMap.id_apply] at hu h
  simp only [_root_.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul_one,
    RCLike.inner_apply, conj_trivial] at h
  rw [← hu]
  linarith

/-- On `ℝ` with `J = id`, the solution operator of `B(u, v) = b u v`, `b > 0`, is division
by `b`. -/
theorem formSolutionOperator_apply_of_mul {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ} (hB : IsCoercive B) {b : ℝ}
    (hb : b ≠ 0) (hBb : ∀ u v, B u v = b * u * v) (h : ℝ) :
    hB.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = b⁻¹ * h := by
  rw [formSolutionOperator_apply, ContinuousLinearMap.id_apply]
  refine (hB.eq_formSolutionMap _ fun v ↦ ?_).symm
  rw [hBb, ContinuousLinearMap.id_apply, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  field_simp

/-! ### `Q(u, v) = 2 u v`, `c = 0` -/

/-- The form `B(u, v) = 2 u v` on `ℝ` is coercive. -/
theorem isCoercive_two_smul_mul : IsCoercive ((2 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) :=
  ⟨2, two_pos, fun u ↦ by simp [Real.norm_eq_abs, mul_assoc, abs_mul_abs_self]⟩

/-- **Check.** For `Q(u, v) = 2 u v` and `c = 0`, the solution operator is `S = ½ Id`. -/
theorem formSolutionOperator_two_smul_mul (h : ℝ) :
    isCoercive_two_smul_mul.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h / 2 := by
  rw [formSolutionOperator_apply_of_mul _ two_ne_zero (fun u v ↦ by simp [mul_assoc]),
    inv_mul_eq_div]

/-- **Check.** For `Q(u, v) = 2 u v` and `c = 0`, the form operator is `A = 2 Id`, the
multiplication `Q` represents. -/
theorem formOperator_two_smul_mul
    (x : (isCoercive_two_smul_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 0).domain) :
    isCoercive_two_smul_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 0 x = 2 * x :=
  formOperator_apply_of_mul _ (fun u v ↦ by simp) x

/-! ### `Q(u, v) = -u v`, `c = 1, 2, 3` -/

/-- **Check.** For `Q(u, v) = -u v`, the shift `c = 1` gives the zero form, which is not
coercive: no coercive form is `Q + ⟪·, ·⟫`. -/
theorem not_isCoercive_neg_mul_add_inner {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    (hBQ : ∀ u v, B u v = -(u * v) + 1 * ⟪u, v⟫_ℝ) : ¬ IsCoercive B := by
  rintro ⟨C, hC, h⟩
  have h1 := h 1
  rw [hBQ] at h1
  simp only [norm_one, mul_one, real_inner_self_eq_norm_sq, one_pow] at h1
  linarith

/-- The form `B(u, v) = u v` on `ℝ` is coercive. -/
theorem isCoercive_mul : IsCoercive (ContinuousLinearMap.mul ℝ ℝ) :=
  ⟨1, one_pos, fun u ↦ by simp [Real.norm_eq_abs, abs_mul_abs_self]⟩

/-- **Check.** For `Q(u, v) = -u v` and `c = 2`, the solution operator of `B(u, v) = u v` is
`S = Id` and the form operator is `A = S⁻¹ - 2 = -Id`. -/
theorem formSolutionOperator_mul_and_formOperator (h : ℝ)
    (x : (isCoercive_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 2).domain) :
    isCoercive_mul.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h ∧
      isCoercive_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 2 x = -x := by
  refine ⟨?_, ?_⟩
  · rw [formSolutionOperator_apply_of_mul _ one_ne_zero (fun u v ↦ by simp), inv_one, one_mul]
  · rw [formOperator_apply_of_mul (q := -1) _ (fun u v ↦ by
      simp [RCLike.inner_apply]; ring) x]
    ring

/-- **Check.** For `Q(u, v) = -u v` and `c = 3`, the solution operator of `B(u, v) = 2 u v` is
`S = ½ Id` and the form operator is again `A = 2 - 3 = -Id`: it does not depend on the shift. -/
theorem formOperator_two_smul_mul_three
    (x : (isCoercive_two_smul_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 3).domain) :
    isCoercive_two_smul_mul.formOperator (ContinuousLinearMap.id ℝ ℝ) 3 x = -x := by
  rw [formOperator_apply_of_mul (q := -1) _ (fun u v ↦ by
    simp [RCLike.inner_apply]; ring) x]
  ring

end IsCoercive
