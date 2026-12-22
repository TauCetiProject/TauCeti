/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Hyperbolic perpendicular bisectors and distance dominance

For two points `p` and `q` of the upper half-plane, the points equidistant from them in the
hyperbolic metric are cut out by the equation `q.im * |z - p|² = p.im * |z - q|²` in the plane.
For distinct centres, the perpendicular bisector has zero invariant area. This is proved in
`TauCeti.Analysis.Complex.UpperHalfPlane.Bisector.Geometry` by identifying the equidistant locus
with a geodesic line.

Likewise, the points at least as close to `p` as to `q` (the distance-dominance, or Voronoi,
region of `p` relative to `q`) are cut out by the weak inequality
`q.im * |z - p|² ≤ p.im * |z - q|²` in the plane. This is the planar form of the defining
inequalities of a Dirichlet domain.

A height estimate also shows that low competing centres impose no constraint on or above the
hyperbola `(z.re - p.re)² + p.im² / 2 = z.im²`, and in particular high in a horizontal strip
about `p`.

These planar characterizations describe the equality and dominance regions that occur in
Dirichlet domains.

## Main results

* `TauCeti.UpperHalfPlane.dist_eq_dist_iff`: the planar equation of the hyperbolic perpendicular
  bisector.
* `TauCeti.UpperHalfPlane.dist_le_dist_iff`: the planar inequality for the region of points at
  least as close to `p` as to `q`; `dist_le_dist_iff_re_im` writes it in coordinates.
* `TauCeti.UpperHalfPlane.dist_le_dist_of_im_le_half`: low centres impose no constraint on or
  above the hyperbola `(z.re - p.re)² + p.im² / 2 = z.im²`.
* `TauCeti.UpperHalfPlane.dist_lt_dist_of_im_lt_half`: strictly lower centres are strictly
  farther away on or above that hyperbola.
* `TauCeti.UpperHalfPlane.re_sub_sq_add_im_sq_div_two_le_im_sq`: high points of a horizontal
  strip about `p` lie on or above that hyperbola.

## References

* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91,
  Springer, 1983, §9.4.
* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §3.2.
-/

public section

open UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A point is hyperbolically at least as close to `p` as to `q` exactly when
`q.im * |z - p|² ≤ p.im * |z - q|²` in the plane. This is the planar form of a defining
inequality of a Dirichlet domain; compare Beardon, §9.4, and Katok, §3.2. -/
theorem dist_le_dist_iff {z p q : ℍ} :
    dist z p ≤ dist z q ↔ q.im * dist (z : ℂ) p ^ 2 ≤ p.im * dist (z : ℂ) q ^ 2 := by
  have hz := z.im_pos
  have hcosh : dist z p ≤ dist z q ↔ Real.cosh (dist z p) ≤ Real.cosh (dist z q) := by
    rw [Real.cosh_le_cosh]
    simp only [abs_of_nonneg dist_nonneg]
  rw [hcosh, cosh_dist, cosh_dist, add_le_add_iff_left,
    div_le_div_iff₀ (by positivity : 0 < 2 * z.im * p.im)
      (by positivity : 0 < 2 * z.im * q.im)]
  constructor <;> intro h <;> nlinarith [h]

/-- A point is hyperbolically equidistant from `p` and `q` exactly when
`q.im * |z - p|² = p.im * |z - q|²` in the plane. -/
theorem dist_eq_dist_iff {z p q : ℍ} :
    dist z p = dist z q ↔ q.im * dist (z : ℂ) p ^ 2 = p.im * dist (z : ℂ) q ^ 2 := by
  rw [le_antisymm_iff, dist_le_dist_iff, dist_le_dist_iff, ← le_antisymm_iff]

/-- A point is hyperbolically at least as close to `p` as to `q` exactly when
`q.im * |z - p|² ≤ p.im * |z - q|²`, with both squared Euclidean distances in coordinates. -/
theorem dist_le_dist_iff_re_im {z p q : ℍ} :
    dist z p ≤ dist z q ↔ q.im * ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) ≤
      p.im * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2) := by
  rw [dist_le_dist_iff]
  simp [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, ← sq]

/-- If `(z.re - p.re)² + p.im² / 2 ≤ z.im²`, the excess of `p.im * |z - q|²` over
`q.im * |z - p|²` is at least `(p.im - 2 * q.im) * (z.im² - p.im * q.im / 2)`. -/
private theorem sub_two_mul_im_mul_le_of_re_sub_sq_add_im_sq_div_two_le {z p q : ℍ}
    (hz : (z.re - p.re) ^ 2 + p.im ^ 2 / 2 ≤ z.im ^ 2) :
    (p.im - 2 * q.im) * (z.im ^ 2 - p.im * q.im / 2) ≤
      p.im * ((z.re - q.re) ^ 2 + (z.im - q.im) ^ 2) -
        q.im * ((z.re - p.re) ^ 2 + (z.im - p.im) ^ 2) := by
  nlinarith [mul_le_mul_of_nonneg_left hz q.im_pos.le,
    mul_nonneg p.im_pos.le (sq_nonneg (z.re - q.re))]

/-- Points above height `p.im + r` in the strip of horizontal half-width `r` about `p` satisfy
`(z.re - p.re)² + p.im² / 2 ≤ z.im²`, the hypothesis of `dist_le_dist_of_im_le_half` and
`dist_lt_dist_of_im_lt_half`. -/
theorem re_sub_sq_add_im_sq_div_two_le_im_sq {z p : ℍ} {r : ℝ}
    (hzre : |z.re - p.re| ≤ r) (hzim : p.im + r ≤ z.im) :
    (z.re - p.re) ^ 2 + p.im ^ 2 / 2 ≤ z.im ^ 2 := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hzre
  nlinarith [sq_le_sq' (abs_le.mp hzre).1 (abs_le.mp hzre).2, p.im_pos,
    mul_self_le_mul_self (add_nonneg p.im_pos.le hr) hzim]

/-- Points `z` with `(z.re - p.re)² + p.im² / 2 ≤ z.im²` are at least as close to `p` as to any
point whose height is at most `p.im / 2`. By `re_sub_sq_add_im_sq_div_two_le_im_sq`, this covers
the points above height `p.im + r` in the strip of horizontal half-width `r` about `p`. The
hypothesis is sharp: when it fails, `z` is strictly closer to the point with real part `z.re` and
height `p.im / 2`. -/
theorem dist_le_dist_of_im_le_half {z p q : ℍ}
    (hz : (z.re - p.re) ^ 2 + p.im ^ 2 / 2 ≤ z.im ^ 2) (hq : q.im ≤ p.im / 2) :
    dist z p ≤ dist z q := by
  have hy : 0 ≤ z.im ^ 2 - p.im * q.im / 2 := by
    nlinarith [sq_nonneg (z.re - p.re), mul_le_mul_of_nonneg_left hq p.im_pos.le]
  rw [dist_le_dist_iff_re_im]
  linarith [sub_two_mul_im_mul_le_of_re_sub_sq_add_im_sq_div_two_le (q := q) hz,
    mul_nonneg (by linarith : 0 ≤ p.im - 2 * q.im) hy]

/-- Points `z` with `(z.re - p.re)² + p.im² / 2 ≤ z.im²` are strictly closer to `p` than to any
point whose height is less than `p.im / 2`. -/
theorem dist_lt_dist_of_im_lt_half {z p q : ℍ}
    (hz : (z.re - p.re) ^ 2 + p.im ^ 2 / 2 ≤ z.im ^ 2) (hq : q.im < p.im / 2) :
    dist z p < dist z q := by
  have hy : 0 < z.im ^ 2 - p.im * q.im / 2 := by
    nlinarith [sq_nonneg (z.re - p.re), mul_lt_mul_of_pos_left hq p.im_pos]
  rw [← not_le, dist_le_dist_iff_re_im, not_le]
  linarith [sub_two_mul_im_mul_le_of_re_sub_sq_add_im_sq_div_two_le (q := q) hz,
    mul_pos (by linarith : 0 < p.im - 2 * q.im) hy]

end TauCeti.UpperHalfPlane
