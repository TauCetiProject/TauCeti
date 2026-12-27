/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Examples.Analysis.ODE.RungeKutta.Basic

/-!
# Checks for uniqueness of the stage vector

`TauCeti.ButcherTableau.isStage_unique` proves that two stage vectors from the same `y`, `t` and
`h ≥ 0` agree when the tableau matrix `A` is invertible, the field has one-sided Lipschitz
constant `μ`, and `h μ < α` for a constant `α` with

  `α ∑ i, d i ξ i ² ≤ ∑ i j, d i (A⁻¹) i j ξ i ξ j` for all real `ξ`,

where `d` is a positive weight. These examples compute the best constant `α` for standard
tableaux, each as an equivalence `(∀ ξ, …) ↔ α ≤ α₀`, and derive the uniqueness statements.

* The implicit Euler tableau, `A⁻¹ = (1)`, `d = 1`: `α₀ = 1`, so stage vectors are unique for
  `h μ < 1`.
* The implicit midpoint tableau, `A⁻¹ = (2)`, `d = 1`: `α₀ = 2`, uniqueness for `h μ < 2`.
* The hypothesis `h μ < α` is needed: for the implicit Euler tableau and the field `f r u = μ u`
  with `h μ = 1`, every vector is a stage vector from `y = 0`.
* The two-stage Radau IIA tableau, `A⁻¹ = (3/2, 1/2; -9/2, 5/2)`: with the weights `d = b`,
  `α₀ = 1`; with `d = (1, 1)`, `α₀ = 2 - √17 / 2`, which is negative. The choice of `d` matters.
* The two-stage Gauss tableau, `A = (1/4, 1/4 - √3/6; 1/4 + √3/6, 1/4)`, `b = (1/2, 1/2)`,
  `c = (1/2 - √3/6, 1/2 + √3/6)`, has `A⁻¹ = (3, -3 + 2√3; -3 - 2√3, 3)`; with `d = (1, 1)` the
  quadratic form is `3 (ξ 0 - ξ 1)²`, so `α₀ = 0` and with this weight the theorem gives
  uniqueness only for `h μ < 0`.
* Other weights do better: `d = (9, 1)` gives uniqueness for the Radau IIA stages when
  `h μ < 3/2`, and `d = (2 + √3, 2 - √3)` for the Gauss stages when `h μ < 3`.

## References

* K. Dekker, [*On the iteration error in algebraically stable Runge–Kutta methods*](
  https://ir.cwi.nl/pub/6716), Report NW 138/82, Mathematisch Centrum, Amsterdam, 1982,
  Lemma 4.2 and the remark following it.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The implicit Euler and implicit midpoint tableaux -/

/-- The inverse of the implicit Euler matrix is `(1)`. -/
theorem implicitEuler_A_inv : implicitEuler.A⁻¹ = !![1] :=
  Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; norm_num)

/-- The implicit Euler matrix is invertible. -/
theorem isUnit_det_implicitEuler_A : IsUnit implicitEuler.A.det :=
  Matrix.isUnit_det_of_left_inverse (B := !![1]) (by ext i j; fin_cases i; fin_cases j; norm_num)

/-- For the implicit Euler tableau with weight `d = 1`, the lower bound on the quadratic form of
`A⁻¹` holds exactly for `α ≤ 1`. -/
theorem implicitEuler_A_inv_quadratic_lower_bound_iff {α : ℝ} :
    (∀ ξ : Fin 1 → ℝ, α * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, implicitEuler.A⁻¹ i j * ξ i * ξ j) ↔ α ≤ 1 := by
  simp only [implicitEuler_A_inv, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, one_mul]
  refine ⟨fun H ↦ by simpa using H 1, fun hα ξ ↦ ?_⟩
  nlinarith [sq_nonneg (ξ 0)]

/-- **Uniqueness of the implicit Euler stage.** For a field with one-sided Lipschitz constant
`μ`, `0 ≤ h` and `h μ < 1`, two stage vectors of the implicit Euler tableau from the same `y`
agree. -/
theorem implicitEuler_isStage_unique {f : ℝ → F → F} {μ t h : ℝ} {y : F} {k k' : Fin 1 → F}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2) (hh : 0 ≤ h) (hμ : h * μ < 1)
    (hk : implicitEuler.IsStage f t y h k) (hk' : implicitEuler.IsStage f t y h k') : k = k' :=
  isStage_unique _ isUnit_det_implicitEuler_A (d := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun ξ ↦ by
      simpa only [one_mul] using implicitEuler_A_inv_quadratic_lower_bound_iff.mpr le_rfl ξ)
    (fun _ ↦ hf _ _ _) hh hμ hk hk'

/-- The inverse of the implicit midpoint matrix is `(2)`. -/
theorem implicitMidpoint_A_inv : implicitMidpoint.A⁻¹ = !![2] :=
  Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; norm_num)

/-- The implicit midpoint matrix is invertible. -/
theorem isUnit_det_implicitMidpoint_A : IsUnit implicitMidpoint.A.det :=
  Matrix.isUnit_det_of_left_inverse (B := !![2]) (by ext i j; fin_cases i; fin_cases j; norm_num)

/-- For the implicit midpoint tableau with weight `d = 1`, the lower bound on the quadratic form
of `A⁻¹` holds exactly for `α ≤ 2`. -/
theorem implicitMidpoint_A_inv_quadratic_lower_bound_iff {α : ℝ} :
    (∀ ξ : Fin 1 → ℝ, α * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, implicitMidpoint.A⁻¹ i j * ξ i * ξ j) ↔ α ≤ 2 := by
  simp only [implicitMidpoint_A_inv, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  refine ⟨fun H ↦ by simpa using H 1, fun hα ξ ↦ ?_⟩
  nlinarith [sq_nonneg (ξ 0)]

/-- **Uniqueness of the implicit midpoint stage.** For a field with one-sided Lipschitz constant
`μ`, `0 ≤ h` and `h μ < 2`, two stage vectors of the implicit midpoint tableau from the same `y`
agree. -/
theorem implicitMidpoint_isStage_unique {f : ℝ → F → F} {μ t h : ℝ} {y : F} {k k' : Fin 1 → F}
    (hf : ∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2) (hh : 0 ≤ h) (hμ : h * μ < 2)
    (hk : implicitMidpoint.IsStage f t y h k) (hk' : implicitMidpoint.IsStage f t y h k') :
    k = k' :=
  isStage_unique _ isUnit_det_implicitMidpoint_A (d := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun ξ ↦ by
      simpa only [one_mul] using implicitMidpoint_A_inv_quadratic_lower_bound_iff.mpr le_rfl ξ)
    (fun _ ↦ hf _ _ _) hh hμ hk hk'

/-! ### The gap `h μ < α` is needed -/

/-- **The gap `h μ < α` is needed in `TauCeti.ButcherTableau.isStage_unique`.** The
uniqueness statement `implicitEuler_isStage_unique` fails when `h μ < 1` is weakened to
`h μ ≤ 1`: the field `f r u = u` on `ℝ` has one-sided Lipschitz constant `1`, and at `h = 1` every
vector, in particular `0` and `1`, is a stage vector from `y = 0`
(`implicitEuler_isStage_linear_of_zero`). -/
theorem implicitEuler_not_isStage_unique_of_mul_le_one :
    ¬∀ (f : ℝ → ℝ → ℝ) (μ h : ℝ), (∀ r u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2) →
      0 ≤ h → h * μ ≤ 1 → ∀ k k' : Fin 1 → ℝ, implicitEuler.IsStage f 0 0 h k →
        implicitEuler.IsStage f 0 0 h k' → k = k' := fun H ↦ by
  have hf : ∀ r u v : ℝ, ⟪1 * u - 1 * v, u - v⟫_ℝ ≤ 1 * ‖u - v‖ ^ 2 := fun _ u v ↦ by
    simp only [one_mul, real_inner_self_eq_norm_sq, le_refl]
  have h := congrFun (H (fun _ u ↦ 1 * u) 1 1 hf zero_le_one (mul_one 1).le 0 1
    (implicitEuler_isStage_linear_of_zero 1 0 1 (mul_one 1) 0)
    (implicitEuler_isStage_linear_of_zero 1 0 1 (mul_one 1) 1)) 0
  norm_num at h

/-! ### The two-stage Radau IIA tableau -/

/-- The inverse of the two-stage Radau IIA matrix is `(3/2, 1/2; -9/2, 5/2)`. -/
theorem radauIIA_A_inv : radauIIA.A⁻¹ = !![3 / 2, 1 / 2; -9 / 2, 5 / 2] :=
  Matrix.inv_eq_left_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-- The two-stage Radau IIA matrix is invertible. -/
theorem isUnit_det_radauIIA_A : IsUnit radauIIA.A.det :=
  Matrix.isUnit_det_of_left_inverse (B := !![3 / 2, 1 / 2; -9 / 2, 5 / 2]) (by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])

/-- For the two-stage Radau IIA tableau with the weights `d = b = (3/4, 1/4)`, the lower bound
on the quadratic form of `A⁻¹` holds exactly for `α ≤ 1`. At `α = 1` the difference of the two
sides is `(3/8) (ξ 0 - ξ 1)²`. -/
theorem radauIIA_b_weighted_A_inv_quadratic_lower_bound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * ∑ i, radauIIA.b i * ξ i ^ 2 ≤
      ∑ i, ∑ j, (radauIIA.b i * radauIIA.A⁻¹ i j) * ξ i * ξ j) ↔ α ≤ 1 := by
  simp only [radauIIA_A_inv, radauIIA_b, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun H ↦ ?_, fun hα ξ ↦ ?_⟩
  · have h := H 1
    norm_num at h
    linarith
  · nlinarith [sq_nonneg (ξ 0 - ξ 1), mul_nonneg (sub_nonneg.mpr hα)
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (ξ 0)))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg (ξ 1))))]

/-- For the two-stage Radau IIA tableau with the weight `d = (1, 1)`, the lower bound on the
quadratic form of `A⁻¹` holds exactly for `α ≤ 2 - √17 / 2`, the smallest eigenvalue of
`(3/2, -2; -2, 5/2)`. This constant is negative (`radauIIA_exists_A_inv_quadratic_neg`), so with
this weight dissipativity alone (`μ = 0`) gives no uniqueness, unlike the weight `d = b`; the
theorem still applies to fields with `h μ < 2 - √17 / 2`. -/
theorem radauIIA_A_inv_quadratic_lower_bound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, radauIIA.A⁻¹ i j * ξ i * ξ j) ↔
      α ≤ 2 - √17 / 2 := by
  simp only [radauIIA_A_inv, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < √17 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  refine ⟨fun H ↦ ?_, fun hα ξ ↦ ?_⟩
  · -- Test the bound on the eigenvector `(4, √17 - 1)` of the smallest eigenvalue.
    have h := H ![4, √17 - 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    nlinarith
  · -- At the smallest eigenvalue the shifted form has discriminant `0`.
    set a := ξ 0
    set b := ξ 1
    have hQ := nonneg_of_discrim_le_zero (a := 3 / 2 - (2 - √17 / 2)) (b := -4)
      (c := 5 / 2 - (2 - √17 / 2)) (by linarith) (by rw [discrim]; nlinarith) a b
    nlinarith [mul_nonneg (sub_nonneg.mpr hα) (add_nonneg (sq_nonneg a) (sq_nonneg b))]

/-- The quadratic form of the two-stage Radau IIA matrix `A⁻¹` is indefinite: it takes the value
`-3/2` at `ξ = (4, 3)`. So with the weight `d = (1, 1)` the lower bound fails at `α = 0`. -/
theorem radauIIA_exists_A_inv_quadratic_neg :
    ∃ ξ : Fin 2 → ℝ, ∑ i, ∑ j, radauIIA.A⁻¹ i j * ξ i * ξ j < 0 :=
  ⟨![4, 3], by rw [radauIIA_A_inv]; norm_num [Fin.sum_univ_two]⟩

/-- **Uniqueness of the two-stage Radau IIA stages.** For a field with one-sided Lipschitz
constant `μ` at the stage times, `0 ≤ h` and `h μ < 3/2`, two stage vectors of the two-stage
Radau IIA tableau from the same `y` agree. This applies `TauCeti.ButcherTableau.isStage_unique`
with the weight `d = (9, 1)`, for which the quadratic form of `A⁻¹` is
`(27/2) ξ 0 ² + (5/2) ξ 1 ²`, so `α = 3/2`; the weight `d = b` gives only `h μ < 1`
(`radauIIA_b_weighted_A_inv_quadratic_lower_bound_iff`). -/
theorem radauIIA_isStage_unique {f : ℝ → F → F} {μ t h : ℝ} {y : F} {k k' : Fin 2 → F}
    (hf : ∀ i u v, ⟪f (t + radauIIA.c i * h) u - f (t + radauIIA.c i * h) v, u - v⟫_ℝ ≤
      μ * ‖u - v‖ ^ 2)
    (hh : 0 ≤ h) (hμ : h * μ < 3 / 2)
    (hk : radauIIA.IsStage f t y h k) (hk' : radauIIA.IsStage f t y h k') : k = k' :=
  isStage_unique _ isUnit_det_radauIIA_A (d := ![9, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun ξ ↦ by
      simp only [radauIIA_A_inv, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (ξ 1)])
    (fun i ↦ hf i _ _) hh hμ hk hk'

/-! ### The two-stage Gauss tableau -/

/-- The left inverse `(3, -3 + 2√3; -3 - 2√3, 3)` of the two-stage Gauss matrix. -/
private theorem gaussLegendre_left_inv :
    !![3, -3 + 2 * √3; -3 - 2 * √3, 3] * gaussLegendre.A = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linarith

/-- The inverse of the two-stage Gauss matrix is `(3, -3 + 2√3; -3 - 2√3, 3)`. -/
theorem gaussLegendre_A_inv : gaussLegendre.A⁻¹ = !![3, -3 + 2 * √3; -3 - 2 * √3, 3] :=
  Matrix.inv_eq_left_inv gaussLegendre_left_inv

/-- The two-stage Gauss matrix is invertible. -/
theorem isUnit_det_gaussLegendre_A : IsUnit gaussLegendre.A.det :=
  Matrix.isUnit_det_of_left_inverse gaussLegendre_left_inv

/-- For the two-stage Gauss tableau with the weight `d = (1, 1)`, the quadratic form of `A⁻¹`
is `3 (ξ 0 - ξ 1)²`, and the lower bound holds exactly for `α ≤ 0`. -/
theorem gaussLegendre_A_inv_quadratic_lower_bound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * ∑ i, ξ i ^ 2 ≤
      ∑ i, ∑ j, gaussLegendre.A⁻¹ i j * ξ i * ξ j) ↔ α ≤ 0 := by
  simp only [gaussLegendre_A_inv, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun H ↦ ?_, fun hα ξ ↦ ?_⟩
  · have h := H 1
    norm_num at h
    linarith
  · nlinarith [sq_nonneg (ξ 0 - ξ 1), mul_nonneg (neg_nonneg.mpr hα)
      (add_nonneg (sq_nonneg (ξ 0)) (sq_nonneg (ξ 1)))]

/-- **Uniqueness of the two-stage Gauss stages.** For a field with one-sided Lipschitz constant
`μ` at the stage times, `0 ≤ h` and `h μ < 3`, two stage vectors of the two-stage Gauss tableau
from the same `y` agree. This applies `TauCeti.ButcherTableau.isStage_unique` with the weight
`d = (2 + √3, 2 - √3)`, for which the quadratic form of `A⁻¹` is `3 ∑ i, d i ξ i ²`, so `α = 3`;
the weight `d = (1, 1)` gives only `h μ < 0` (`gaussLegendre_A_inv_quadratic_lower_bound_iff`). -/
theorem gaussLegendre_isStage_unique {f : ℝ → F → F} {μ t h : ℝ} {y : F} {k k' : Fin 2 → F}
    (hf : ∀ i u v, ⟪f (t + gaussLegendre.c i * h) u - f (t + gaussLegendre.c i * h) v, u - v⟫_ℝ ≤
      μ * ‖u - v‖ ^ 2)
    (hh : 0 ≤ h) (hμ : h * μ < 3)
    (hk : gaussLegendre.IsStage f t y h k) (hk' : gaussLegendre.IsStage f t y h k') : k = k' := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h32 : √3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  refine isStage_unique _ isUnit_det_gaussLegendre_A (d := ![2 + √3, 2 - √3])
    (Fin.forall_fin_two.mpr
      ⟨add_pos_of_pos_of_nonneg two_pos (Real.sqrt_nonneg 3), sub_pos.mpr h32⟩) (fun ξ ↦ ?_)
    (fun i ↦ hf i _ _) hh hμ hk hk'
  simp only [gaussLegendre_A_inv, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact le_of_eq (by linear_combination (-4 * ξ 0 * ξ 1) * h3)

end TauCeti.Examples.ButcherTableau
