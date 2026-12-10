/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import TauCeti.Geometry.Euclidean.SphericalCode.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The kissing number of the plane

The kissing number of `ℝ²` is `6`: the six points `2 (cos (jπ/3), sin (jπ/3))`, `j = 0, …, 5`,
form a kissing configuration, and no kissing configuration in `ℝ²` has more points.

The upper bound is the linear programming bound of Delsarte, Goethals and Seidel in the plane,
where the zonal polynomials are the Chebyshev polynomials `T_k`. Its positivity input is that the
Chebyshev kernel is positive semidefinite on the unit circle: for unit vectors `x_1, …, x_N` of
`ℝ²` and every `k`, `∑_{i, j} T_k(⟪x_i, x_j⟫) ≥ 0`. In the plane this needs no harmonic analysis:
writing `x_i = (cos θ_i, sin θ_i)`, one has `T_k(⟪x_i, x_j⟫) = cos (k (θ_i - θ_j))`, and the double
sum is `(∑_i cos (k θ_i))² + (∑_i sin (k θ_i))²`.

The polynomial
`h(t) = (t + 1)(t + 1/2)²(t - 1/2) = 3/8 + 3/4 T_1 + 5/8 T_2 + 3/8 T_3 + 1/8 T_4`
has nonnegative Chebyshev coefficients and is `≤ 0` on `[-1, 1/2]`. For a spherical code `C` in
`ℝ²` with bound `1/2` and `N` points, summing `h(⟪x, y⟫)` over `x, y ∈ C` therefore gives
`3/8 N² ≤ ∑_{x, y} h(⟪x, y⟫) ≤ N h(1) = 9/4 N`, so `N ≤ 6`. Halving a kissing configuration gives
such a code.

## Main statements

* `TauCeti.sum_sum_chebyshevT_eval_inner_nonneg`: the Chebyshev kernel `T_k(⟪x, y⟫)` is positive
  semidefinite on the unit circle of `ℝ²`.
* `TauCeti.IsSphericalCode.card_le_six`: a spherical code in `ℝ²` with bound at most `1/2` has at
  most `6` points.
* `TauCeti.isGreatest_card_kissingConfiguration_two`: the kissing number of `ℝ²` is `6`.

## References

* Henry Cohn, *Packing, coding, and ground states*, lecture notes (PCMI 2014), arXiv:1603.05202:
  Lecture 1, §4 (the kissing number of the plane) and Lecture 4, Theorem 4.1 (the linear
  programming bound).
* P. Delsarte, J.-M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geometriae
  Dedicata 6 (1977), 363–388.
-/

public section

open Polynomial Real
open scoped InnerProductSpace

namespace TauCeti

/-- A unit vector of `ℝ²` is `(cos θ, sin θ)` for some angle `θ`. -/
private theorem exists_eq_cos_sin {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ θ : ℝ, x 0 = cos θ ∧ x 1 = sin θ := by
  set z := Complex.orthonormalBasisOneI.repr.symm x
  have hz : ‖z‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hx]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz0, hz, div_one]
    simp [z]
  · rw [Complex.sin_arg, hz, div_one]
    simp [z]

/-- The inner product of two vectors of `ℝ²` in coordinates. -/
private theorem inner_eq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **The Chebyshev kernel is positive semidefinite on the unit circle.** For a finite set `C` of
unit vectors of `ℝ²` and every integer `k`, `∑_{x, y ∈ C} T_k(⟪x, y⟫) ≥ 0`, where `T_k` is the
Chebyshev polynomial of the first kind. -/
theorem sum_sum_chebyshevT_eval_inner_nonneg {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hC : ∀ x ∈ C, ‖x‖ = 1) (k : ℤ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, (Chebyshev.T ℝ k).eval ⟪x, y⟫_ℝ := by
  choose! θ hθ using fun x hx ↦ exists_eq_cos_sin (hC x hx)
  -- In angles, `T_k(⟪x, y⟫) = cos (k θ_x) cos (k θ_y) + sin (k θ_x) sin (k θ_y)`.
  have key : ∀ x ∈ C, ∀ y ∈ C, (Chebyshev.T ℝ k).eval ⟪x, y⟫_ℝ =
      cos (k * θ x) * cos (k * θ y) + sin (k * θ x) * sin (k * θ y) := by
    intro x hx y hy
    rw [inner_eq_fin_two, (hθ x hx).1, (hθ x hx).2, (hθ y hy).1, (hθ y hy).2, ← cos_sub,
      Chebyshev.T_real_cos, mul_sub, cos_sub]
  calc (0 : ℝ) ≤ (∑ x ∈ C, cos (k * θ x)) ^ 2 + (∑ x ∈ C, sin (k * θ x)) ^ 2 := by positivity
    _ = ∑ x ∈ C, ∑ y ∈ C, (Chebyshev.T ℝ k).eval ⟪x, y⟫_ℝ := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy ↦ (key x hx y hy).symm

/-- The planar linear programming polynomial in the Chebyshev basis:
`(t + 1)(t + 1/2)²(t - 1/2) = 3/8 + 3/4 T_1(t) + 5/8 T_2(t) + 3/8 T_3(t) + 1/8 T_4(t)`. -/
private theorem planar_polynomial_eq (t : ℝ) :
    (t + 1) * (t + 1 / 2) ^ 2 * (t - 1 / 2) =
      3 / 8 + 3 / 4 * (Chebyshev.T ℝ 1).eval t + 5 / 8 * (Chebyshev.T ℝ 2).eval t +
        3 / 8 * (Chebyshev.T ℝ 3).eval t + 1 / 8 * (Chebyshev.T ℝ 4).eval t := by
  have h3 : Chebyshev.T ℝ 3 = 2 * X * Chebyshev.T ℝ 2 - Chebyshev.T ℝ 1 :=
    Chebyshev.T_add_two ℝ 1
  have h4 : Chebyshev.T ℝ 4 = 2 * X * Chebyshev.T ℝ 3 - Chebyshev.T ℝ 2 :=
    Chebyshev.T_add_two ℝ 2
  rw [h4, h3]
  simp only [Chebyshev.T_one, Chebyshev.T_two, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat,
    eval_one]
  ring

/-- **The planar linear programming bound.** A spherical code in `ℝ²` with inner-product bound
`s ≤ 1/2`, that is, whose distinct points are at angular distance at least `π/3`, has at most `6`
points. -/
theorem IsSphericalCode.card_le_six {C : Finset (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    (hC : IsSphericalCode C s) (hs : s ≤ 1 / 2) : C.card ≤ 6 := by
  set h : ℝ → ℝ := fun t ↦ (t + 1) * (t + 1 / 2) ^ 2 * (t - 1 / 2)
  have hunit : ∀ x ∈ C, ‖x‖ = 1 := fun x hx ↦ hC.norm_eq_one hx
  -- Lower bound: `∑_{x, y} h(⟪x, y⟫) ≥ 3/8 N²`, by the positivity of the Chebyshev kernel.
  have hlow : 3 / 8 * ((C.card : ℝ) * C.card) ≤ ∑ x ∈ C, ∑ y ∈ C, h ⟪x, y⟫_ℝ := by
    have hS (k : ℤ) := sum_sum_chebyshevT_eval_inner_nonneg hunit k
    simp only [h, planar_polynomial_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    linarith [hS 1, hS 2, hS 3, hS 4]
  -- Upper bound: `∑_{x, y} h(⟪x, y⟫) ≤ N h(1) = 9/4 N`, since `h ≤ 0` on `[-1, 1/2]`.
  have hup : ∑ x ∈ C, ∑ y ∈ C, h ⟪x, y⟫_ℝ ≤ 9 / 4 * C.card := by
    have hrow : ∀ x ∈ C, ∑ y ∈ C, h ⟪x, y⟫_ℝ ≤ 9 / 4 := by
      intro x hx
      rw [← Finset.add_sum_erase C _ hx, real_inner_self_eq_norm_sq, hunit x hx]
      have hneg : ∑ y ∈ C.erase x, h ⟪x, y⟫_ℝ ≤ 0 := by
        refine Finset.sum_nonpos fun y hy ↦ ?_
        obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
        have h₁ := neg_one_le_real_inner_of_norm_eq_one (hunit x hx) (hunit y hy)
        have h₂ := hC.inner_le hx hy (Ne.symm hyx)
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
      norm_num [h]
      linarith
    calc ∑ x ∈ C, ∑ y ∈ C, h ⟪x, y⟫_ℝ ≤ ∑ _x ∈ C, (9 / 4 : ℝ) := Finset.sum_le_sum hrow
      _ = 9 / 4 * C.card := by simp [mul_comm]
  have : (C.card : ℝ) ≤ 6 := by nlinarith [(Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)]
  exact_mod_cast this

/-- The vertices of the regular hexagon inscribed in the unit circle,
`(cos (jπ/3), sin (jπ/3))` for `j = 0, …, 5`. -/
private noncomputable def hexagon (j : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  !₂[![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] j, ![0, √3 / 2, √3 / 2, 0, -√3 / 2, -√3 / 2] j]

private theorem norm_hexagon (j : Fin 6) : ‖hexagon j‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> norm_num [hexagon, h3, div_pow]

private theorem inner_hexagon_le {i j : Fin 6} (hij : i ≠ j) :
    ⟪hexagon i, hexagon j⟫_ℝ ≤ 1 / 2 := by
  rw [inner_eq_fin_two]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | norm_num [hexagon, div_mul_div_comm, neg_mul, mul_neg, neg_div, h3]

/-- The regular hexagon inscribed in the unit circle is a spherical code in `ℝ²` with bound `1/2`
and `6` points. -/
private theorem exists_isSphericalCode_card_eq_six :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 2)), IsSphericalCode C (1 / 2) ∧ C.card = 6 := by
  have hinj : Function.Injective hexagon := by
    intro i j hij
    by_contra hne
    have := inner_hexagon_le hne
    rw [← hij, real_inner_self_eq_norm_sq, norm_hexagon] at this
    norm_num at this
  refine ⟨Finset.univ.image hexagon, isSphericalCode_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [norm_hexagon]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact inner_hexagon_le (hinj.ne_iff.mp hij)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **The kissing number of the plane is `6`.** Some kissing configuration in `ℝ²` has `6` points,
the vertices of a regular hexagon of circumradius `2`, and no kissing configuration in `ℝ²` has
more. -/
theorem isGreatest_card_kissingConfiguration_two :
    IsGreatest {k : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin 2)),
      IsKissingConfiguration C ∧ C.card = k} 6 := by
  have hinj (c : ℝ) (hc : c ≠ 0) :
      Function.Injective (c • · : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    smul_right_injective _ hc
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hcard⟩ := exists_isSphericalCode_card_eq_six
    refine ⟨C.image ((2 : ℝ) • ·), ?_, ?_⟩
    · have hid : (((2 : ℝ)⁻¹ • ·) ∘ ((2 : ℝ) • ·) : EuclideanSpace ℝ (Fin 2) → _) = id := by
        ext1 x
        simp [smul_smul]
      rwa [isKissingConfiguration_iff_isSphericalCode_image, Finset.image_image, hid,
        Finset.image_id]
    · rw [Finset.card_image_of_injective _ (hinj 2 two_ne_zero), hcard]
  · rintro _ ⟨C, hC, rfl⟩
    have hD := isKissingConfiguration_iff_isSphericalCode_image.mp hC
    rw [← Finset.card_image_of_injective C (hinj _ (inv_ne_zero two_ne_zero))]
    exact hD.card_le_six le_rfl

end TauCeti
