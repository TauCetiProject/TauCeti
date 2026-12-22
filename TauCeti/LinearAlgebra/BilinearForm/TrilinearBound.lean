/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# A diagonal bound for a symmetric trilinear form controls all of its values

Let `Q` be a bilinear form on a real vector space and `T` a trilinear form, symmetric in its three
arguments. If `|T u u u| ≤ M * √(Q u u) ^ 3` for every `u`, then the same constant works with three
independent arguments: `|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`. Here `√x = 0` for `x ≤ 0`.
No inner product is assumed, `Q` need not be symmetric or positive semidefinite, and `Q` may be
degenerate (the bound then forces `T d u v = 0` whenever `Q d d = 0`).

For a continuous symmetric trilinear form on a real inner product space this gives the classical
fact that, for a nonzero space, its norm is the supremum of its absolute value on the diagonal unit
sphere (A. Nemirovski,
*Interior Point Polynomial Time Methods in Convex Programming*, lecture notes, 1996, §2.2, item 0,
and the exercises of §2.3). The proof here is an elementary computation. Suppose first that `Q` is
symmetric and positive semidefinite. For `Q`-unit vectors `d` and `h` with `|Q d h| < 1`, the value
`T d h h` is a convex combination of three values of `T` on the diagonal. They are taken at three
`Q`-unit vectors of the span of `h` and a `Q`-orthogonal vector, which are at angles `2π / 3`
from one another for the Euclidean structure that `Q` induces on that span. The other cases
follow by scaling, by the vanishing of `T` on null vectors of `Q`, and by polarization. If there is
a vector `u` with `Q u u < 0`, the diagonal bound forces `T = 0`, because a cubic in one variable
that vanishes on an interval with nonempty interior has zero coefficients. Since only the values
`Q u u` enter, `Q` is replaced by its symmetrization.

## Main results

* `TauCeti.abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt`: the bound
  `|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`.
-/

public section

namespace TauCeti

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

/-- The coefficients of a cubic that vanishes at the four points `0`, `t`, `-t`, `2 t`, `t ≠ 0`,
all vanish. -/
private theorem eq_zero_of_cubic_eq_zero {A B C D t : ℝ} (ht : t ≠ 0) (h0 : cubic A B C D 1 0 = 0)
    (h1 : cubic A B C D 1 t = 0) (h2 : cubic A B C D 1 (-t) = 0)
    (h3 : cubic A B C D 1 (2 * t) = 0) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  simp only [cubic] at h0 h1 h2 h3
  have hA : A = 0 := by linear_combination h0
  have hC : C = 0 := by
    have : t ^ 2 * C = 0 := by linear_combination (h1 + h2 - 2 * h0) / 6
    simpa [ht] using this
  have hD : D = 0 := by
    have : t ^ 3 * D = 0 := by linear_combination (h3 - 2 * h1 + h0) / 6 - t ^ 2 * hC
    simpa [ht] using this
  refine ⟨hA, ?_, hC, hD⟩
  have : t * B = 0 := by
    linear_combination h1 / 3 - hA / 3 - t ^ 2 * hC - t ^ 3 / 3 * hD
  simpa [ht] using this

/-- Every `c ∈ (-1, 1)` is `4 x ^ 3 - 3 x` for a point `(x, y)` of the ellipse
`x ^ 2 + 3 y ^ 2 = 1` with `y (4 x ^ 2 - 1) ≠ 0`. In the coordinates `(a, √3 b)` the ellipse is the
unit circle, and `(x, y)` and its rotations through `2π / 3` and `-2π / 3` are the three points of
`weighted`. -/
private theorem exists_coordinates {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    ∃ x y : ℝ, x ^ 2 + 3 * y ^ 2 = 1 ∧ 4 * x ^ 3 - 3 * x = c ∧ y * (4 * x ^ 2 - 1) ≠ 0 := by
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (f := fun a : ℝ ↦ 4 * a ^ 3 - 3 * a)
    (show (1 : ℝ) / 2 ≤ 1 by norm_num) (by fun_prop) (show c ∈ _ from
      ⟨by norm_num; linarith, by norm_num; linarith⟩)
  beta_reduce at he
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

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {Q : LinearMap.BilinForm ℝ E} {T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ}

/-- The diagonal of `T` on the span of `x` and `y` is the cubic with coefficients
`T x x x`, `T y x x`, `T x y y`, `T y y y`. -/
private theorem apply_smul_add_smul (hl : ∀ u v w, T u v w = T v u w)
    (hr : ∀ u v w, T u v w = T u w v) (x y : E) (a b : ℝ) :
    T (a • x + b • y) (a • x + b • y) (a • x + b • y) =
      cubic (T x x x) (T y x x) (T x y y) (T y y y) a b := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hr x x y, hl x y x, hr y y x, hl y x y, cubic]
  ring

/-- Polarization: `T a b c` is determined by the values `T a z z`. -/
private theorem four_mul_apply (hr : ∀ u v w, T u v w = T u w v) (a b c : E) :
    4 * T a b c = T a (b + c) (b + c) - T a (b - c) (b - c) := by
  have hs : LinearMap.BilinForm.IsSymm (T a) := ⟨hr a⟩
  rw [sub_eq_add_neg b, hs.apply_add_self, hs.apply_add_self]
  simp only [map_neg, LinearMap.neg_apply]
  ring

/-- The core of the argument: for `Q`-unit vectors `d` and `h` with `|Q d h| < 1`, the value
`T d h h` is a weighted average of values of `T` on three `Q`-unit vectors of the span of `h` and
the `Q`-orthogonal complement of `h` in the span of `d` and `h`. -/
private theorem abs_apply_le_of_abs_lt_one (hQ : Q.IsSymm)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, Q u u = 1 → |T u u u| ≤ M) {d h : E} (hd : Q d d = 1) (hh : Q h h = 1)
    (hc : -1 < Q d h) (hc' : Q d h < 1) : |T d h h| ≤ M := by
  have sym : ∀ u v, Q u v = Q v u := hQ.eq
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
    rw [← apply_smul_add_smul hl hr]
    exact diag _ hu
  rw [decomp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rwa [hxc] at hb

/-- If `Q` is positive semidefinite and `T` is controlled on the diagonal, then `T d = 0` for
every null vector `d` of `Q`. -/
private theorem apply_eq_zero_of_apply_self_eq_zero (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) {d : E} (hd : Q d d = 0) : T d = 0 := by
  refine LinearMap.BilinForm.ext_of_isSymm ⟨hr d⟩ LinearMap.BilinForm.isSymm_zero fun h ↦ ?_
  have sym : ∀ u v, Q u v = Q v u := hQ.isSymm.eq
  have hQh (t : ℝ) : Q (h + t • d) (h + t • d) = Q h h + 2 * t * Q d h := by
    rw [hQ.isSymm.apply_add_self]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sym h d, hd]
    ring
  have hz : Q d h = 0 := by
    have hker := (Q.apply_apply_same_eq_zero_iff hQ.isNonneg.nonneg
      (LinearMap.BilinForm.isSymm_iff.mp hQ.isSymm)).mp hd
    exact congr($(LinearMap.mem_ker.mp hker) h)
  have hdiag (t : ℝ) : |T (h + t • d) (h + t • d) (h + t • d)| ≤ M * √(Q h h) ^ 3 := by
    simpa only [hQh, hz, mul_zero, add_zero] using diag (h + t • d)
  have hddd : T d d d = 0 := by simpa [hd] using diag d
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  by_contra hn
  set t := (2 * (M * √(Q h h) ^ 3) + 1) / (6 * T d h h) with ht
  have hi := sub_le_sub (abs_le.mp (hdiag t)).2 (abs_le.mp (hdiag (-t))).1
  have he : T (h + t • d) (h + t • d) (h + t • d) -
      T (h + -t • d) (h + -t • d) (h + -t • d) = 6 * t * T d h h := by
    have hcub (s : ℝ) := apply_smul_add_smul hl hr h d 1 s
    simp only [one_smul] at hcub
    rw [hcub, hcub, hddd, cubic, cubic]
    ring
  rw [he, show 6 * t * T d h h = 2 * (M * √(Q h h) ^ 3) + 1 by rw [ht]; field_simp] at hi
  linarith

/-- For `Q`-unit vectors `d` and `h`, `|T d h h| ≤ M`. The cases `|Q d h| = 1` are those in which
`d + h` or `d - h` is a null vector of `Q`, where `T` vanishes. -/
private theorem abs_apply_le_of_apply_self_eq_one (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) {d h : E} (hd : Q d d = 1) (hh : Q h h = 1) :
    |T d h h| ≤ M := by
  have hdiag : ∀ u, Q u u = 1 → |T u u u| ≤ M := fun u hu ↦ by simpa [hu] using diag u
  have hadd : Q (d + h) (d + h) = 2 + 2 * Q d h := by
    rw [hQ.isSymm.apply_add_self, hd, hh]
    ring
  have hsub : Q (d - h) (d - h) = 2 - 2 * Q d h := by
    rw [sub_eq_add_neg, hQ.isSymm.apply_add_self]
    simp only [map_neg, LinearMap.neg_apply, neg_neg, hd, hh]
    ring
  have hsum := hQ.isNonneg.nonneg (d + h)
  have hdif := hQ.isNonneg.nonneg (d - h)
  rw [hadd] at hsum
  rw [hsub] at hdif
  rcases hsum.eq_or_lt with he | he
  · have hz : T (d + h) h h = 0 := by
      simp [apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag (d := d + h) (by linarith)]
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply] at hz
    rw [eq_neg_of_add_eq_zero_left hz, abs_neg]
    exact hdiag h hh
  rcases hdif.eq_or_lt with he' | he'
  · have hz : T (d - h) h h = 0 := by
      simp [apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag (d := d - h) (by linarith)]
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at hz
    rw [sub_eq_zero.mp hz]
    exact hdiag h hh
  exact abs_apply_le_of_abs_lt_one hQ.isSymm hl hr hdiag hd hh (by linarith) (by linarith)

/-- Rescaling: a bound at `Q`-unit vectors for a function of degree one in its first argument and
degree `k` in its second gives the homogeneous bound at all vectors of positive `Q`-value. -/
private theorem abs_le_of_forall_unit {F : E → E → ℝ} {N : ℝ} {k : ℕ}
    (hF : ∀ (a b : ℝ) u v, F (a • u) (b • v) = a * b ^ k * F u v)
    (h : ∀ u v, Q u u = 1 → Q v v = 1 → |F u v| ≤ N) {u v : E} (hu : 0 < Q u u)
    (hv : 0 < Q v v) : |F u v| ≤ N * √(Q u u) * √(Q v v) ^ k := by
  have ha := Real.sqrt_pos.mpr hu
  have hb := Real.sqrt_pos.mpr hv
  have hi : |F ((√(Q u u))⁻¹ • u) ((√(Q v v))⁻¹ • v)| ≤ N :=
    h _ _ (QuadraticMap.map_inv_sqrt_smul_eq_one (Q := Q.toQuadraticMap) hu)
      (QuadraticMap.map_inv_sqrt_smul_eq_one (Q := Q.toQuadraticMap) hv)
  rw [hF, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr ha) (pow_pos (inv_pos.mpr hb) k)), inv_pow,
    ← mul_inv, inv_mul_le_iff₀ (mul_pos ha (pow_pos hb k))] at hi
  exact hi.trans_eq (by ring)

/-- The mixed bound `|T d u u| ≤ M * √(Q d d) * Q u u`. -/
private theorem abs_apply_self_le (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) (d u : E) :
    |T d u u| ≤ M * √(Q d d) * Q u u := by
  rcases (hQ.isNonneg.nonneg d).eq_or_lt with hd | hd
  · simp [apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag hd.symm, ← hd]
  rcases (hQ.isNonneg.nonneg u).eq_or_lt with hu | hu
  · have hz : T d u u = 0 := by
      rw [hl d u u]
      simp [apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag hu.symm]
    simp [hz, ← hu]
  have hi := abs_le_of_forall_unit (F := fun a b ↦ T a b b) (N := M) (k := 2)
    (fun a b x y ↦ by simp [sq, mul_assoc, mul_left_comm])
    (fun _ _ hx hy ↦ abs_apply_le_of_apply_self_eq_one hQ hl hr diag hx hy) hd hu
  rwa [Real.sq_sqrt hu.le] at hi

/-- The bound for a positive semidefinite symmetric `Q`. -/
private theorem abs_apply_le_of_isPosSemidef (hQ : Q.IsPosSemidef)
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) (d u v : E) :
    |T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v) := by
  have hz (a b c : E) (h : Q a a = 0) : T a b c = 0 := by
    simp [apply_eq_zero_of_apply_self_eq_zero hQ hl hr diag h]
  rcases (hQ.isNonneg.nonneg u).eq_or_lt with hu | hu
  · simp [hl d u v, hz u d v hu.symm, ← hu]
  rcases (hQ.isNonneg.nonneg v).eq_or_lt with hv | hv
  · simp [hr d u v, hl d v u, hz v d u hv.symm, ← hv]
  have bound (b c : E) (hb : Q b b = 1) (hc : Q c c = 1) : |T d b c| ≤ M * √(Q d d) := by
    have hp : Q (b + c) (b + c) + Q (b - c) (b - c) = 4 := by
      rw [sub_eq_add_neg, hQ.isSymm.apply_add_self, hQ.isSymm.apply_add_self]
      simp only [map_neg, LinearMap.neg_apply, neg_neg, hb, hc]
      ring
    have hi := (abs_sub _ _).trans (add_le_add (abs_apply_self_le hQ hl hr diag d (b + c))
      (abs_apply_self_le hQ hl hr diag d (b - c)))
    rw [← four_mul_apply hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← mul_add,
      hp] at hi
    linarith
  simpa using abs_le_of_forall_unit (F := fun a b ↦ T d a b) (k := 1)
    (fun a b x y ↦ by simp [mul_assoc, mul_left_comm]) bound hu hv

/-- If `T` is controlled on the diagonal by a bilinear form `Q` with `Q u₀ u₀ < 0` for some `u₀`,
then `T = 0`: on the line `u₀ + s w`, `Q (u₀ + s w) (u₀ + s w) < 0` for `s` in a nonempty open
interval, so `T` vanishes on the diagonal there, and the cubic
`s ↦ T (u₀ + s w) (u₀ + s w) (u₀ + s w)` has zero coefficients. -/
private theorem apply_eq_zero_of_apply_self_lt_zero
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) {u₀ : E} (hu₀ : Q u₀ u₀ < 0) (a b c : E) :
    T a b c = 0 := by
  have hww (w : E) : T w w w = 0 := by
    have hcont : Continuous fun s : ℝ ↦ Q (u₀ + s • w) (u₀ + s • w) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.continuousAt (x := 0)).eventually_lt (continuousAt_const (y := (0 : ℝ)))
        (by simpa using hu₀))
    have hvan (s : ℝ) (hs : |s| ≤ ε / 2) :
        cubic (T u₀ u₀ u₀) (T w u₀ u₀) (T u₀ w w) (T w w w) 1 s = 0 := by
      have hneg := hball (y := s) (by rw [Real.dist_eq, sub_zero]; linarith)
      have hq : Q ((1 : ℝ) • u₀ + s • w) ((1 : ℝ) • u₀ + s • w) ≤ 0 := by simpa using hneg.le
      have := diag ((1 : ℝ) • u₀ + s • w)
      rw [apply_smul_add_smul hl hr, Real.sqrt_eq_zero_of_nonpos hq] at this
      simpa using this
    have hpos : 0 < ε / 4 := by positivity
    exact (eq_zero_of_cubic_eq_zero hpos.ne' (hvan 0 (by rw [abs_zero]; positivity))
      (hvan _ (by rw [abs_of_pos hpos]; linarith))
      (hvan _ (by rw [abs_neg, abs_of_pos hpos]; linarith))
      (hvan _ (by rw [abs_of_pos (by positivity)]; linarith))).2.2.2
  have hcub (x y : E) (s : ℝ) : cubic (T x x x) (T y x x) (T x y y) (T y y y) 1 s = 0 := by
    have := hww ((1 : ℝ) • x + s • y)
    rwa [apply_smul_add_smul hl hr] at this
  have hC (x y : E) : T x y y = 0 :=
    (eq_zero_of_cubic_eq_zero one_ne_zero (hcub x y 0) (hcub x y 1) (hcub x y (-1))
      (hcub x y _)).2.2.1
  have := four_mul_apply hr a b c
  rw [hC a, hC a] at this
  linarith

end AddCommGroup

/-- **A diagonal bound on a symmetric trilinear form.** Let `T` be a trilinear form on a real
vector space, symmetric in its three arguments, and `Q` a bilinear form with
`|T u u u| ≤ M * √(Q u u) ^ 3` for every `u`. Then the bound holds for independent arguments with
the same constant: `|T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v)`. Here `√x = 0` for
`x ≤ 0`. -/
theorem abs_trilinear_apply_le_mul_sqrt_mul_sqrt_mul_sqrt {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {Q : LinearMap.BilinForm ℝ E} {T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {M : ℝ}
    (hl : ∀ u v w, T u v w = T v u w) (hr : ∀ u v w, T u v w = T u w v)
    (diag : ∀ u, |T u u u| ≤ M * √(Q u u) ^ 3) (d u v : E) :
    |T d u v| ≤ M * √(Q d d) * √(Q u u) * √(Q v v) := by
  let : AddCommGroup E := Module.addCommMonoidToAddCommGroup ℝ
  by_cases hnn : ∀ x, 0 ≤ Q x x
  · -- only the diagonal of `Q` matters, so replace `Q` by its symmetrization
    set Q' : LinearMap.BilinForm ℝ E := QuadraticMap.associatedHom ℝ Q.toQuadraticMap
    have hQ' (x : E) : Q' x x = Q x x := by
      simpa using QuadraticMap.associated_eq_self_apply ℝ Q.toQuadraticMap x
    have hpsd : Q'.IsPosSemidef :=
      ⟨LinearMap.BilinForm.isSymm_iff.mpr (QuadraticForm.associated_isSymm ℝ Q.toQuadraticMap),
        ⟨fun x ↦ by rw [hQ']; exact hnn x⟩⟩
    simpa only [hQ'] using
      abs_apply_le_of_isPosSemidef hpsd hl hr (by simpa only [hQ'] using diag) d u v
  · obtain ⟨u₀, hu₀⟩ := not_forall.mp hnn
    rw [apply_eq_zero_of_apply_self_lt_zero hl hr diag (not_le.mp hu₀), abs_zero]
    rcases le_or_gt 0 M with hM | hM
    · positivity
    · have hd : √(Q d d) = 0 := by
        by_contra hne
        have hpos : 0 < √(Q d d) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
        linarith [(abs_nonneg _).trans (diag d), mul_neg_of_neg_of_pos hM (pow_pos hpos 3)]
      simp [hd]

end TauCeti
