/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.FormOperator
public import TauCeti.Examples.Analysis.InnerProductSpace.LaxMilgram

/-!
# Checks for the operator of a shifted coercive form

On `V = H = ℝ` with `J = id`, the form `Q(u, v) = q u v` represents multiplication by `q`. These
checks compute the solution operator `S` of a shift `B = Q + c ⟪J·, J·⟫` and the form operator
`A = S⁻¹ - c` in two scalar models, which pin down the conventions:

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

/-- The scalar model identifies the entire partial operator, including its domain. -/
private theorem formOperator_eq_of_mul {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ} (hB : IsCoercive B) {q c : ℝ}
    (hBQ : ∀ u v, B u v = q • ContinuousLinearMap.mul ℝ ℝ u v + c * ⟪u, v⟫_ℝ) :
    hB.formOperator (ContinuousLinearMap.id ℝ ℝ) c =
      (q • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ := by
  apply eq_of_eq_graph
  ext x
  rw [hB.mem_graph_formOperator_iff (Q := q • ContinuousLinearMap.mul ℝ ℝ) denseRange_id
    (fun u v ↦ by simpa using hBQ u v)]
  simp only [ContinuousLinearMap.id_apply, exists_eq_left]
  simp only [_root_.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, RCLike.inner_apply,
    conj_trivial, mem_graph_iff, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, Subtype.exists, Submodule.mem_top,
    exists_const, exists_eq_left]
  constructor
  · intro h
    simpa using h 1
  · intro h v
    rw [← h]
    ring

/-- On the real line, the solution operator of a coercive multiplication form divides by its
coefficient. -/
private theorem formSolutionOperator_apply_of_mul {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    (hB : IsCoercive B) {b : ℝ} (hBb : ∀ u v, B u v = b * u * v) (h : ℝ) :
    hB.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = b⁻¹ * h := by
  have hb : b ≠ 0 := by
    obtain ⟨C, hC, hcoer⟩ := hB
    have h1 := hcoer 1
    simp [hBb] at h1
    linarith
  rw [formSolutionOperator_apply, ContinuousLinearMap.id_apply]
  refine (hB.eq_formSolutionMap _ fun v ↦ ?_).symm
  simp [hBb, RCLike.inner_apply]
  field_simp

end IsCoercive

namespace TauCeti.Examples.FormOperatorChecks

open LaxMilgram

/-! ### `Q(u, v) = 2 u v`, `c = 0` -/

/-- For `Q(u, v) = 2 u v` and `c = 0`, the solution operator is `S = ½ Id`. -/
example (h : ℝ) :
    isCoercive_twoMul.formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h / 2 := by
  rw [IsCoercive.formSolutionOperator_apply_of_mul _ (b := 2)
    (fun u v ↦ by simp [twoMul, mul_assoc]),
    inv_mul_eq_div]

/-- For `Q(u, v) = 2 u v` and `c = 0`, the form operator is `A = 2 Id` on all of `ℝ`. -/
theorem formOperator_twoMul_zero :
    isCoercive_twoMul.formOperator (ContinuousLinearMap.id ℝ ℝ) 0 =
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul _ (fun u v ↦ by simp [twoMul])

/-! ### `Q(u, v) = -u v`, `c = 1, 2, 3` -/

/-- The shift `c = 1` of `Q(u, v) = -u v` is not coercive. -/
example {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    (hBQ : ∀ u v, B u v = -(u * v) + 1 * ⟪u, v⟫_ℝ) : ¬ IsCoercive B := by
  rintro ⟨C, hC, h⟩
  have h1 := h 1
  rw [hBQ] at h1
  simp only [norm_one, mul_one, real_inner_self_eq_norm_sq, one_pow] at h1
  linarith

/-- For `Q(u, v) = -u v` and `c = 2`, the solution operator is `S = Id`. -/
example (h : ℝ) :
    (isCoercive_innerSL (V := ℝ)).formSolutionOperator (ContinuousLinearMap.id ℝ ℝ) h = h := by
  simpa using IsCoercive.formSolutionOperator_apply_of_mul (isCoercive_innerSL (V := ℝ))
    (b := 1) (fun u v ↦ by rw [innerSL_apply_apply]; simp [RCLike.inner_apply, mul_comm]) h

/-- For `Q(u, v) = -u v` and `c = 2`, the form operator is `A = -Id` on all of `ℝ`. -/
example :
    (isCoercive_innerSL (V := ℝ)).formOperator (ContinuousLinearMap.id ℝ ℝ) 2 =
      ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul (isCoercive_innerSL (V := ℝ)) (q := -1)
    (c := 2) (fun u v ↦ by rw [innerSL_apply_apply]; simp [RCLike.inner_apply]; ring)

/-- For `Q(u, v) = -u v` and `c = 3`, the form operator is again `A = -Id` on all of `ℝ`:
it does not depend on the shift. -/
example :
    isCoercive_twoMul.formOperator (ContinuousLinearMap.id ℝ ℝ) 3 =
      ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toPMap ⊤ :=
  IsCoercive.formOperator_eq_of_mul isCoercive_twoMul (q := -1)
    (c := 3) (fun u v ↦ by simp [twoMul, RCLike.inner_apply]; ring)

end TauCeti.Examples.FormOperatorChecks
