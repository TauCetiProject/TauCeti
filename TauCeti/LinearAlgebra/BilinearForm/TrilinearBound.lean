/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A diagonal bound for a symmetric trilinear form controls all of its values

Let `Q` be a positive semidefinite symmetric bilinear form on a real vector space and `T` a
trilinear form, symmetric in its three arguments. If `|T u u u| ≤ M * √(Q u u) ^ 3` for every
`u`, then the same constant works with three independent arguments:
`|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`. No inner product is assumed, and `Q` may be
degenerate (the bound then forces `T d u v = 0` whenever `Q d d = 0`).

For an inner product space this is the classical fact that a symmetric multilinear form attains
its norm on the diagonal (A. Nemirovski, *Interior Point Polynomial Time Methods in Convex
Programming*, lecture notes, 1996, §2.2, item 0, and the exercises of §2.3). The proof here is
a finite computation. For `Q`-unit vectors `d` and `h`, the value `T d h h` is a convex
combination of three values of `T` on the diagonal, at `Q`-unit vectors of the plane spanned by
`h` and a `Q`-orthogonal vector, chosen at angles `2π / 3` from one another. The other cases
follow by scaling, by the vanishing of `T` on null vectors of `Q`, and by polarization.

## Main results

* `TauCeti.abs_trilinear_apply_le_mul_sqrt_mul_apply_self`: the bound
  `|T d u u| ≤ M * √(Q d d) * Q u u`.
* `TauCeti.abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt`: the bound
  `|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`.
-/

public section

namespace TauCeti

open Set

/-! ### Three unit vectors of a plane -/

/-- The weight of a unit vector with first coordinate `a`. -/
private noncomputable def weight (a : ℝ) : ℝ := (4 * a ^ 2 - 1) ^ 2 / 9

/-- The cubic `a³ A + 3 a² b B + 3 a b² C + b³ D`, the value at `(a, b)` of a symmetric trilinear
form with coefficients `A, B, C, D` on a plane. -/
private noncomputable def cubic (A B C D a b : ℝ) : ℝ :=
  a ^ 3 * A + 3 * a ^ 2 * b * B + 3 * a * b ^ 2 * C + b ^ 3 * D

private theorem weighted {x y : ℝ} (h : x ^ 2 + 3 * y ^ 2 = 1) (A B C D : ℝ) :
    weight x * cubic A B C D x y +
    weight ((-x - 3 * y) / 2) * cubic A B C D ((-x - 3 * y) / 2) ((x - y) / 2) +
    weight ((-x + 3 * y) / 2) * cubic A B C D ((-x + 3 * y) / 2) ((-x - y) / 2) =
    (4 * x ^ 3 - 3 * x) * A + y * (4 * x ^ 2 - 1) * B := by
  unfold weight cubic
  grind

private theorem sum_weight {x y : ℝ} (h : x ^ 2 + 3 * y ^ 2 = 1) :
    weight x + weight ((-x - 3 * y) / 2) + weight ((-x + 3 * y) / 2) = 1 := by
  unfold weight
  linear_combination (2 * (x ^ 2 + 3 * y ^ 2) + 2 / 3) * h

private theorem abs_le_of_forall_cubic {A B C D M x y : ℝ} (h : x ^ 2 + 3 * y ^ 2 = 1)
    (hp : ∀ a b : ℝ, a ^ 2 + 3 * b ^ 2 = 1 → |cubic A B C D a b| ≤ M) :
    |(4 * x ^ 3 - 3 * x) * A + y * (4 * x ^ 2 - 1) * B| ≤ M := by
  have hw (a b : ℝ) (hu : a ^ 2 + 3 * b ^ 2 = 1) :
      |weight a * cubic A B C D a b| ≤ weight a * M := by
    have ha : 0 ≤ weight a := by unfold weight; positivity
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hp _ _ hu) ha
  rw [← weighted h A B C D]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (hw x y h) (hw _ _ ?_)) (hw _ _ ?_)).trans ?_
  · linear_combination h
  · linear_combination h
  · rw [← add_mul, ← add_mul, sum_weight h, one_mul]

/-- Every `c ∈ (-1, 1)` is `4 x ^ 3 - 3 x` for a point `(x, y)` of the ellipse
`x ^ 2 + 3 y ^ 2 = 1` with `y (4 x ^ 2 - 1) ≠ 0`; the three unit vectors of the plane at angle
`2π / 3` from `(x, y)` have the coordinates of `weighted`. -/
private theorem exists_coordinates {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    ∃ x y : ℝ, x ^ 2 + 3 * y ^ 2 = 1 ∧ 4 * x ^ 3 - 3 * x = c ∧ y * (4 * x ^ 2 - 1) ≠ 0 := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (f := fun a : ℝ ↦ 4 * a ^ 3 - 3 * a)
    (show (1 : ℝ) / 2 ≤ 1 by norm_num) (by fun_prop) (show c ∈ _ from
      ⟨by norm_num; linarith, by norm_num; linarith⟩)
  change 4 * x ^ 3 - 3 * x = c at he
  have hl : 0 ≤ (1 - x ^ 2) / 3 := by nlinarith [hx.1, hx.2]
  have hy : x ^ 2 + 3 * (√((1 - x ^ 2) / 3)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hl]
    ring
  refine ⟨x, √((1 - x ^ 2) / 3), hy, he, fun hzero ↦ ?_⟩
  have hsq : 3 * (√((1 - x ^ 2) / 3) * (4 * x ^ 2 - 1)) ^ 2 = 1 - c ^ 2 := by
    rw [← he]
    linear_combination (4 * x ^ 2 - 1) ^ 2 * hy
  rw [hzero] at hsq
  nlinarith

/-! ### The trilinear form -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {Q : LinearMap.BilinForm ℝ E} {T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ}

/-- The core of the argument: for `Q`-unit vectors `d` and `h` with `|Q d h| < 1`, the value
`T d h h` is a weighted average of values of `T` on three `Q`-unit vectors of the plane spanned
by `h` and the `Q`-orthogonal complement of `h` in the span of `d` and `h`. -/
private theorem abs_apply_le_of_abs_lt_one (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, Q u u = 1 → |T u u u| ≤ M) {d h : E} (hd : Q d d = 1) (hh : Q h h = 1)
    (hc : -1 < Q d h) (hc' : Q d h < 1) : |T d h h| ≤ M := by
  have sym : ∀ u v, Q u v = Q v u := hQ.isSymm.eq
  obtain ⟨x, y, hxy, hxc, hne⟩ := exists_coordinates hc hc'
  set c := Q d h
  set s := y * (4 * x ^ 2 - 1) with hs
  set v := s⁻¹ • (d - c • h) with hv
  have hvh : Q v h = 0 := by simp [v, c, hh]
  have hvv : Q v v = 3 := by
    simp only [v, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hd,
      hh, sym h d]
    field_simp
    rw [hs, ← hxc]
    grind
  have decomp : d = c • h + s • v := by
    rw [hv, smul_inv_smul₀ hne, add_sub_cancel]
  have hb : |(4 * x ^ 3 - 3 * x) * T h h h + y * (4 * x ^ 2 - 1) * T v h h| ≤ M := by
    refine abs_le_of_forall_cubic (C := T h v v) (D := T v v v) hxy fun a b hab ↦ ?_
    have hu : Q (a • h + b • v) (a • h + b • v) = 1 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hh,
        hvv, sym h v, hvh]
      linear_combination hab
    have he : T (a • h + b • v) (a • h + b • v) (a • h + b • v) =
        cubic (T h h h) (T v h h) (T h v v) (T v v v) a b := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hr h h v, hl h v h, hr v v h, hl v h v, cubic]
      ring
    rw [← he]
    exact diag _ hu
  rw [decomp, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul]
  rwa [hxc] at hb

/-- If `T` is controlled on the diagonal, then `T d h h = 0` whenever `Q d d = 0`. -/
private theorem apply_eq_zero_of_apply_self_eq_zero (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) {d : E} (h : E) (hd : Q d d = 0) :
    T d h h = 0 := by
  have sym : ∀ u v, Q u v = Q v u := hQ.isSymm.eq
  have hQh (t : ℝ) : Q (h + t • d) (h + t • d) = Q h h + 2 * t * Q d h := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      sym h d, hd]
    ring
  have hz : Q d h = 0 := by
    by_contra hn
    have hi := hQ.isNonneg.nonneg (h + (-(Q h h + 1) / (2 * Q d h)) • d)
    rw [hQh, show 2 * (-(Q h h + 1) / (2 * Q d h)) * Q d h = -(Q h h + 1) by field_simp] at hi
    linarith
  have hdiag (t : ℝ) : |T (h + t • d) (h + t • d) (h + t • d)| ≤ M * √(Q h h) ^ 3 := by
    simpa only [hQh, hz, mul_zero, add_zero] using diag (h + t • d)
  have hddd : T d d d = 0 := by simpa [hd] using diag d
  by_contra hn
  set t := (2 * (M * √(Q h h) ^ 3) + 1) / (6 * T d h h) with ht
  have hi := sub_le_sub (abs_le.mp (hdiag t)).2 (abs_le.mp (hdiag (-t))).1
  have he : T (h + t • d) (h + t • d) (h + t • d) -
      T (h + -t • d) (h + -t • d) (h + -t • d) = 6 * t * T d h h := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hr h h d, hl h d h, hddd]
    ring
  rw [he, show 6 * t * T d h h = 2 * (M * √(Q h h) ^ 3) + 1 by rw [ht]; field_simp] at hi
  linarith

/-- For `Q`-unit vectors `d` and `h`, `|T d h h| ≤ M`. The cases `|Q d h| = 1` are those in which
`d + h` or `d - h` is a null vector of `Q`, where `T` vanishes. -/
private theorem abs_apply_le_of_apply_self_eq_one (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) {d h : E} (hd : Q d d = 1) (hh : Q h h = 1) :
    |T d h h| ≤ M := by
  have sym : ∀ u v, Q u v = Q v u := hQ.isSymm.eq
  have hdiag : ∀ u, Q u u = 1 → |T u u u| ≤ M := fun u hu ↦ by simpa [hu] using diag u
  have hadd : Q (d + h) (d + h) = 2 + 2 * Q d h := by
    simp only [map_add, LinearMap.add_apply, hd, hh, sym h d]
    ring
  have hsub : Q (d - h) (d - h) = 2 - 2 * Q d h := by
    simp only [map_sub, LinearMap.sub_apply, hd, hh, sym h d]
    ring
  have hsum := hQ.isNonneg.nonneg (d + h)
  have hdif := hQ.isNonneg.nonneg (d - h)
  rw [hadd] at hsum
  rw [hsub] at hdif
  rcases hsum.eq_or_lt with he | he
  · have hz := apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag h (d := d + h) (by linarith)
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply] at hz
    rw [eq_neg_of_add_eq_zero_left hz, abs_neg]
    exact hdiag h hh
  rcases hdif.eq_or_lt with he' | he'
  · have hz := apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag h (d := d - h) (by linarith)
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at hz
    rw [sub_eq_zero.mp hz]
    exact hdiag h hh
  exact abs_apply_le_of_abs_lt_one hQ hl hr hdiag hd hh (by linarith) (by linarith)

private theorem normalize {u : E} {a : ℝ} (ha : 0 < a) (ha2 : a ^ 2 = Q u u) :
    Q (a⁻¹ • u) (a⁻¹ • u) = 1 := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← ha2]
  field_simp

/-- **A diagonal bound on a symmetric trilinear form** `T` controlled by a positive semidefinite
symmetric bilinear form `Q` gives the mixed bound
`|T d u u| ≤ M * √(Q d d) * Q u u`. -/
theorem abs_trilinear_apply_le_mul_sqrt_mul_apply_self (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) (d u : E) :
    |T d u u| ≤ M * √(Q d d) * Q u u := by
  have null (a b : E) (h : Q a a = 0) : T a b b = 0 :=
    apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag b h
  rcases (hQ.isNonneg.nonneg d).eq_or_lt with hd | hd
  · simp [null d u hd.symm, ← hd]
  rcases (hQ.isNonneg.nonneg u).eq_or_lt with hu | hu
  · have hz : T d u u = 0 := by
      have h1 := null u (d + u) hu.symm
      simp only [map_add, LinearMap.add_apply] at h1
      linarith [null u d hu.symm, null u u hu.symm, hl d u u, hr u d u]
    simp [hz, ← hu]
  have ha := Real.sqrt_pos.mpr hd
  have hb := Real.sqrt_pos.mpr hu
  have hi := abs_apply_le_of_apply_self_eq_one hQ hl hr diag
    (normalize ha (Real.sq_sqrt hd.le)) (normalize hb (Real.sq_sqrt hu.le))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha,
    abs_of_pos hb] at hi
  field_simp at hi
  rw [Real.sq_sqrt hu.le] at hi
  linarith

/-- **A diagonal bound on a symmetric trilinear form** `T` controlled by a positive semidefinite
symmetric bilinear form `Q`, namely `|T u u u| ≤ M * √(Q u u) ^ 3` for every `u`, holds for
independent arguments with the same constant:
`|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`. -/
theorem abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) (d u v : E) :
    |T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v) := by
  have ident (a b c : E) : 4 * T a b c = T a (b + c) (b + c) - T a (b - c) (b - c) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hr a c b]
    ring
  have null (a b : E) (h : Q a a = 0) : T a b b = 0 :=
    apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag b h
  have hz (a b c : E) (h : Q a a = 0) : T a b c = 0 := by
    have he := ident a b c
    rw [null a _ h, null a _ h] at he
    linarith
  rcases (hQ.isNonneg.nonneg u).eq_or_lt with hu | hu
  · simp [hl d u v, hz u d v hu.symm, ← hu]
  rcases (hQ.isNonneg.nonneg v).eq_or_lt with hv | hv
  · simp [hr d u v, hl d v u, hz v d u hv.symm, ← hv]
  have bound (b c : E) (hb : Q b b = 1) (hc : Q c c = 1) : |T d b c| ≤ M * √(Q d d) := by
    have hp : Q (b + c) (b + c) + Q (b - c) (b - c) = 4 := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hb, hc]
      ring
    have hi := (abs_sub _ _).trans (add_le_add
      (abs_trilinear_apply_le_mul_sqrt_mul_apply_self hQ hl hr diag d (b + c))
      (abs_trilinear_apply_le_mul_sqrt_mul_apply_self hQ hl hr diag d (b - c)))
    rw [← ident, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add, hp] at hi
    linarith
  have ha := Real.sqrt_pos.mpr hu
  have hb := Real.sqrt_pos.mpr hv
  have hi := bound _ _ (normalize ha (Real.sq_sqrt hu.le)) (normalize hb (Real.sq_sqrt hv.le))
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha,
    abs_of_pos hb] at hi
  field_simp at hi
  linarith

end TauCeti
