/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.SpecialFunctions.Spheroidal.Coordinates
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Focal distances and coordinate surfaces of the spheroidal coordinates

Let `r₊` and `r₋` be the distances of a point `x` of space to the foci `(0, 0, c)` and
`(0, 0, -c)`. At `x = prolateMap c (ξ, η, φ)` with `|η| ≤ 1 ≤ |ξ|` they are `|c| |ξ - η|` and
`|c| |ξ + η|`. Hence, for `c > 0`, the prolate coordinates of `x` are `ξ = (r₊ + r₋) / (2c)`,
`η = (r₋ - r₊) / (2c)` and the polar angle `φ` of `(x 0, x 1)` in `[0, 2π)`. These formulas
define a map `TauCeti.prolateMapInv c`, which is a right inverse of `TauCeti.prolateMap c` on all
of space, the `z`-axis included, and a left inverse on `(1, ∞) × (-1, 1) × [0, 2π)`.

The coordinate surfaces are confocal quadrics of revolution about the `z`-axis. With
`ρ² = (x 0)² + (x 1)²` and `z = x 2` they are, for `c ≠ 0`,

* in prolate coordinates the spheroid `ρ² / (c² (ξ² - 1)) + z² / (c² ξ²) = 1` for `|ξ| > 1`, and
  one sheet of the two-sheeted hyperboloid `z² / (c² η²) - ρ² / (c² (1 - η²)) = 1` for
  `0 < |η| < 1`;
* in oblate coordinates the spheroid `ρ² / (c² (ξ² + 1)) + z² / (c² ξ²) = 1` for `ξ ≠ 0`, and the
  half `0 ≤ c η z` of the one-sheeted hyperboloid `ρ² / (c² (1 - η²)) - z² / (c² η²) = 1` for
  `0 < |η| < 1`.

The surfaces here include their points on the `z`-axis and, for the oblate hyperboloids, on the
focal circle: the coordinate that varies runs over the closed range `[-1, 1]`, `[1, ∞)` or
`[0, ∞)`.

## Main definitions

* `TauCeti.prolateMapInv`: the prolate coordinates of a point, from its distances to the foci.

## Main statements

* `TauCeti.prolateMap_sq_add_sq`, `TauCeti.oblateMap_sq_add_sq`: the squared distance `ρ²` to the
  `z`-axis in the coordinates.
* `TauCeti.dist_prolateMap_focus`, `TauCeti.dist_prolateMap_neg_focus`: the distances to the foci
  in prolate coordinates.
* `TauCeti.prolateMapInv_neg_fst`, `TauCeti.prolateMapInv_neg_snd_fst`: the effect of exchanging
  the foci.
* `TauCeti.prolateMapInv_mem`, `TauCeti.prolateMap_prolateMapInv`,
  `TauCeti.prolateMapInv_prolateMap`: the range of `prolateMapInv c`, and that it inverts
  `prolateMap c`.
* `TauCeti.prolateMap_spheroid_iff`, `TauCeti.prolateMap_hyperboloid_iff`,
  `TauCeti.oblateMap_spheroid_iff`, `TauCeti.oblateMap_hyperboloid_iff`: under the stated bounds
  on the coordinates, the point with coordinates `(ξ', η', φ')` lies on the quadric of parameter
  `ξ` (respectively `η`) exactly when `|ξ'| = |ξ|` (respectively `|η'| = |η|`).
* `TauCeti.prolateMap_image_spheroid`, `TauCeti.prolateMap_image_hyperboloid`,
  `TauCeti.oblateMap_image_spheroid`, `TauCeti.oblateMap_image_hyperboloid`: the coordinate
  surfaces as images.
* `TauCeti.prolateMapInv_fst_eq_iff`, `TauCeti.prolateMapInv_snd_fst_eq_iff`: the prolate
  coordinate surfaces as level sets of the focal-distance formulas.

## References

* NIST *Digital Library of Mathematical Functions*, Release 1.2.8 (2026-09-15), Chapter 30
  (H. Volkmer), <https://dlmf.nist.gov/30>: §30.13(i), §30.14(i).
* N. N. Lebedev, *Special Functions and Their Applications*, revised English edition, translated
  and edited by R. A. Silverman, Prentice-Hall, 1965, §8.6, pp. 213-215.
-/

public section

noncomputable section

open Set Real

namespace TauCeti

/-! ### The distance to the axis -/

/-- The squared distance of `prolateMap c (ξ, η, φ)` to the `z`-axis is `c² (ξ² - 1) (1 - η²)`,
when the radicand `(ξ² - 1) (1 - η²)` is nonnegative. -/
theorem prolateMap_sq_add_sq (c : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : 0 ≤ (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) :
    prolateMap c p 0 ^ 2 + prolateMap c p 1 ^ 2 =
      c ^ 2 * ((p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) := by
  simp only [prolateMap_apply_zero, prolateMap_apply_one, mul_pow, sq_sqrt hp]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]

/-- The squared distance of `oblateMap c (ξ, η, φ)` to the `z`-axis is `c² (ξ² + 1) (1 - η²)`,
when `|η| ≤ 1`. -/
theorem oblateMap_sq_add_sq (c : ℝ) {p : ℝ × ℝ × ℝ} (hp : |p.2.1| ≤ 1) :
    oblateMap c p 0 ^ 2 + oblateMap c p 1 ^ 2 =
      c ^ 2 * ((p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2)) := by
  have hq : 0 ≤ (p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hp))
  simp only [oblateMap_apply_zero, oblateMap_apply_one, mul_pow, sq_sqrt hq]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]

/-- Where the radicand `(ξ² - 1) (1 - η²)` is nonpositive, `prolateMap c (ξ, η, φ)` lies on the
`z`-axis. -/
private theorem prolateMap_sq_add_sq_of_nonpos (c : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2) ≤ 0) :
    prolateMap c p 0 ^ 2 + prolateMap c p 1 ^ 2 = 0 := by
  simp [sqrt_eq_zero'.2 hp]

/-- The radicand of the prolate coordinates is nonnegative for `|η| ≤ 1 ≤ |ξ|`. -/
private theorem prolate_radicand_nonneg {ξ η : ℝ} (hξ : 1 ≤ |ξ|) (hη : |η| ≤ 1) :
    0 ≤ (ξ ^ 2 - 1) * (1 - η ^ 2) :=
  mul_nonneg (sub_nonneg.2 ((one_le_sq_iff_one_le_abs _).2 hξ))
    (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hη))

/-- A point `(u, v)` of the plane with `u² + v² = c² q` is `c √q (cos φ, sin φ)` for some
`φ ∈ [0, 2π)`. -/
private theorem exists_mul_sqrt_mul_cos_eq {c q u v : ℝ}
    (h : u ^ 2 + v ^ 2 = c ^ 2 * q) :
    ∃ φ ∈ Ico 0 (2 * π), c * √q * cos φ = u ∧ c * √q * sin φ = v := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_pow two_ne_zero, zero_mul] at h
    obtain ⟨hu, hv⟩ := (add_eq_zero_iff_of_nonneg_left (sq_nonneg u) (sq_nonneg v)).1 h
    exact ⟨0, left_mem_Ico.2 two_pi_pos, by simp [pow_eq_zero_iff two_ne_zero |>.1 hu],
      by simp [pow_eq_zero_iff two_ne_zero |>.1 hv]⟩
  obtain ⟨φ, hφ, hu, hv⟩ :=
    Real.exists_mem_Ico_sqrt_mul_cos_eq_and_sqrt_mul_sin_eq 0 (u / c) (v / c)
  have hq : (u / c) ^ 2 + (v / c) ^ 2 = q := by
    rw [div_pow, div_pow, ← add_div, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  rw [hq] at hu hv
  rw [zero_add] at hφ
  exact ⟨φ, hφ, by rw [mul_assoc, hu, mul_div_cancel₀ _ hc],
    by rw [mul_assoc, hv, mul_div_cancel₀ _ hc]⟩

/-! ### The focal distances -/

/-- The distance of a point of space to the point `(0, 0, a)` of the `z`-axis. -/
private theorem dist_axis (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    dist x !₂[0, 0, a] = √(x 0 ^ 2 + x 1 ^ 2 + (x 2 - a) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- The distance of `prolateMap c (ξ, η, φ)` to the focus `(0, 0, c)` is `|c| |ξ - η|`, when the
radicand `(ξ² - 1) (1 - η²)` is nonnegative, in particular for `|η| ≤ 1 ≤ |ξ|`. -/
theorem dist_prolateMap_focus (c : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : 0 ≤ (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) :
    dist (prolateMap c p) !₂[0, 0, c] = |c| * |p.1 - p.2.1| := by
  rw [dist_axis, prolateMap_sq_add_sq c hp, prolateMap_apply_two, ← abs_mul,
    ← sqrt_sq_eq_abs]
  ring_nf

/-- The distance of `prolateMap c (ξ, η, φ)` to the focus `(0, 0, -c)` is `|c| |ξ + η|`, when the
radicand `(ξ² - 1) (1 - η²)` is nonnegative, in particular for `|η| ≤ 1 ≤ |ξ|`. -/
theorem dist_prolateMap_neg_focus (c : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : 0 ≤ (p.1 ^ 2 - 1) * (1 - p.2.1 ^ 2)) :
    dist (prolateMap c p) !₂[0, 0, -c] = |c| * |p.1 + p.2.1| := by
  rw [dist_axis, prolateMap_sq_add_sq c hp, prolateMap_apply_two, ← abs_mul,
    ← sqrt_sq_eq_abs]
  ring_nf

/-! ### The inverse of the prolate coordinates -/

/-- The prolate coordinates of a point `x` of space with respect to the foci `(0, 0, ±c)`, for
`c > 0`: `ξ = (r₊ + r₋) / (2c)` and `η = (r₋ - r₊) / (2c)`, where `r₊` and `r₋` are the distances
of `x` to `(0, 0, c)` and `(0, 0, -c)`, and `φ ∈ [0, 2π)` is the polar angle of `(x 0, x 1)`,
which is `0` on the `z`-axis. -/
def prolateMapInv (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ((dist x !₂[0, 0, c] + dist x !₂[0, 0, -c]) / (2 * c),
    (dist x !₂[0, 0, -c] - dist x !₂[0, 0, c]) / (2 * c),
    toIcoMod two_pi_pos 0 (Complex.arg ⟨x 0, x 1⟩))

/-- The coordinate `ξ` of a point is the sum of its focal distances divided by `2c`. -/
theorem prolateMapInv_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv c x).1 = (dist x !₂[0, 0, c] + dist x !₂[0, 0, -c]) / (2 * c) := (rfl)

/-- The coordinate `η` of a point is the difference of its focal distances divided by `2c`. -/
theorem prolateMapInv_snd_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv c x).2.1 = (dist x !₂[0, 0, -c] - dist x !₂[0, 0, c]) / (2 * c) := (rfl)

/-- The coordinate `φ` of a point is the polar angle of `(x 0, x 1)` in `[0, 2π)`. -/
theorem prolateMapInv_snd_snd (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv c x).2.2 = toIcoMod two_pi_pos 0 (Complex.arg ⟨x 0, x 1⟩) := (rfl)

/-- Exchanging the foci changes the sign of the coordinate `ξ` given by the focal distances. -/
@[simp]
theorem prolateMapInv_neg_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv (-c) x).1 = -(prolateMapInv c x).1 := by
  rw [prolateMapInv_fst, prolateMapInv_fst, neg_neg, mul_neg, div_neg, add_comm]

/-- Exchanging the foci does not change the coordinate `η` given by the focal distances. -/
@[simp]
theorem prolateMapInv_neg_snd_fst (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv (-c) x).2.1 = (prolateMapInv c x).2.1 := by
  rw [prolateMapInv_snd_fst, prolateMapInv_snd_fst, neg_neg, mul_neg, div_neg, ← neg_div, neg_sub]

/-- The coordinates given by the focal distances lie in `[1, ∞) × [-1, 1] × [0, 2π)`. -/
theorem prolateMapInv_mem {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 3)) :
    prolateMapInv c x ∈ Ici (1 : ℝ) ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ico 0 (2 * π) := by
  have hc2 : 0 < 2 * c := by positivity
  have hfoci : dist (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, -c] = 2 * c := by
    rw [dist_axis, ← sqrt_sq hc2.le]
    simp [two_mul]
  have hsum := dist_triangle_left (!₂[0, 0, c] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, -c] x
  have hdiff := abs_le.1
    (abs_dist_sub_le (!₂[0, 0, -c] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, c] x)
  rw [dist_comm !₂[0, 0, -c] !₂[0, 0, c], hfoci, dist_comm _ x, dist_comm _ x] at hdiff
  rw [hfoci] at hsum
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_Ici, prolateMapInv_fst, le_div_iff₀ hc2]; linarith
  · rw [prolateMapInv_snd_fst, le_div_iff₀ hc2]; linarith
  · rw [prolateMapInv_snd_fst, div_le_iff₀ hc2]; linarith
  · simpa only [prolateMapInv_snd_snd, zero_add] using
      toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg ⟨x 0, x 1⟩)

/-- The focal-distance formulas invert the prolate coordinates: for `c > 0`, every point of
space, on the `z`-axis or not, is the point with the coordinates `prolateMapInv c x`. -/
theorem prolateMap_prolateMapInv {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 3)) :
    prolateMap c (prolateMapInv c x) = x := by
  have hp2 : dist x !₂[0, 0, c] ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 - c) ^ 2 := by
    rw [dist_axis, sq_sqrt (by positivity)]
  have hm2 : dist x !₂[0, 0, -c] ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 - -c) ^ 2 := by
    rw [dist_axis, sq_sqrt (by positivity)]
  have hz : c * (prolateMapInv c x).1 * (prolateMapInv c x).2.1 = x 2 := by
    rw [prolateMapInv_fst, prolateMapInv_snd_fst]
    field_simp
    linear_combination hm2 - hp2
  have hρ : c * √(((prolateMapInv c x).1 ^ 2 - 1) * (1 - (prolateMapInv c x).2.1 ^ 2)) =
      ‖(⟨x 0, x 1⟩ : ℂ)‖ := by
    have hrad : c ^ 2 * (((prolateMapInv c x).1 ^ 2 - 1) * (1 - (prolateMapInv c x).2.1 ^ 2)) =
        x 0 ^ 2 + x 1 ^ 2 := by
      have hsum : 2 * c ^ 2 * ((prolateMapInv c x).1 ^ 2 + (prolateMapInv c x).2.1 ^ 2) =
          dist x !₂[0, 0, c] ^ 2 + dist x !₂[0, 0, -c] ^ 2 := by
        rw [prolateMapInv_fst, prolateMapInv_snd_fst]
        field_simp
        ring
      linear_combination (1 / 2 : ℝ) * hsum + (1 / 2 : ℝ) * hp2 + (1 / 2 : ℝ) * hm2 -
        (c * (prolateMapInv c x).1 * (prolateMapInv c x).2.1 + x 2) * hz
    rw [← sqrt_sq hc.le, ← sqrt_mul (sq_nonneg c), sqrt_sq hc.le, hrad, Complex.norm_def,
      Complex.normSq_mk, sq, sq]
  have hφ : ((prolateMapInv c x).2.2 : Real.Angle) = Complex.arg ⟨x 0, x 1⟩ := by
    rw [prolateMapInv_snd_snd, Real.Angle.coe_toIcoMod]
  have h0 : prolateMap c (prolateMapInv c x) 0 = x 0 := by
    rw [prolateMap_apply_zero, hρ, ← Real.Angle.cos_coe, hφ, Real.Angle.cos_coe,
      Complex.norm_mul_cos_arg]
  have h1 : prolateMap c (prolateMapInv c x) 1 = x 1 := by
    rw [prolateMap_apply_one, hρ, ← Real.Angle.sin_coe, hφ, Real.Angle.sin_coe,
      Complex.norm_mul_sin_arg]
  ext i; fin_cases i
  exacts [h0, h1, (prolateMap_apply_two c _).trans hz]

/-- The focal-distance formulas recover the coordinates `(ξ, η, φ)` in
`(1, ∞) × (-1, 1) × [0, 2π)` from the point `prolateMap c (ξ, η, φ)`, for `c > 0`. -/
theorem prolateMapInv_prolateMap {c : ℝ} (hc : 0 < c) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ico 0 (2 * π)) :
    prolateMapInv c (prolateMap c p) = p := by
  obtain ⟨hξ, hη, -⟩ := id hp
  rw [mem_Ioi] at hξ
  have hrad := prolate_radicand_nonneg (hξ.le.trans (le_abs_self _)) (abs_lt.2 hη).le
  have hp1 : dist (prolateMap c p) !₂[0, 0, c] = c * (p.1 - p.2.1) := by
    rw [dist_prolateMap_focus c hrad, abs_of_pos hc, abs_of_pos (by linarith [hη.2])]
  have hm1 : dist (prolateMap c p) !₂[0, 0, -c] = c * (p.1 + p.2.1) := by
    rw [dist_prolateMap_neg_focus c hrad, abs_of_pos hc, abs_of_pos (by linarith [hη.1])]
  have h1 : (prolateMapInv c (prolateMap c p)).1 = p.1 := by
    rw [prolateMapInv_fst, hp1, hm1]; field_simp; ring
  have h2 : (prolateMapInv c (prolateMap c p)).2.1 = p.2.1 := by
    rw [prolateMapInv_snd_fst, hp1, hm1]; field_simp; ring
  refine (prolateMap_bijOn hc.ne').injOn ⟨?_, ?_, (prolateMapInv_mem hc _).2.2⟩ hp
    (prolateMap_prolateMapInv hc _)
  · rwa [h1]
  · rwa [h2]

/-! ### Steps shared by the prolate and the oblate surfaces -/

/-- If `(c ξ' η')² / (c² t²) = 1`, then `ξ'² η'² = t²`: the axial point of coordinates `(ξ', η')`
lies on a quadric of parameter `t`. -/
private theorem sq_mul_sq_eq_of_div_eq_one {c t ξ' η' : ℝ}
    (h : (c * ξ' * η') ^ 2 / (c ^ 2 * t ^ 2) = 1) : ξ' ^ 2 * η' ^ 2 = t ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h
  have ht : t ≠ 0 := by rintro rfl; simp at h
  rw [div_eq_one_iff_eq (by positivity), mul_assoc, mul_pow, mul_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hc) h

/-- With `A = ξ'²`, `E = η'²` and `B = ξ²`, the points of coordinates `(ξ', η')` on the spheroid
of parameter `ξ` are those with `A = B`. The prolate case is `a = -1` and the oblate case is
`a = 1`. -/
private theorem spheroid_eq_one_iff {a c ξ ξ' η' : ℝ} (hc : c ≠ 0) (hξ : ξ ≠ 0)
    (ha : ξ ^ 2 + a ≠ 0) (hne : ξ ^ 2 + a * η' ^ 2 ≠ 0) :
    c ^ 2 * ((ξ' ^ 2 + a) * (1 - η' ^ 2)) / (c ^ 2 * (ξ ^ 2 + a)) +
      (c * ξ' * η') ^ 2 / (c ^ 2 * ξ ^ 2) = 1 ↔ |ξ'| = |ξ| := by
  have key : c ^ 2 * ((ξ' ^ 2 + a) * (1 - η' ^ 2)) / (c ^ 2 * (ξ ^ 2 + a)) +
      (c * ξ' * η') ^ 2 / (c ^ 2 * ξ ^ 2) - 1 =
        (ξ' ^ 2 - ξ ^ 2) * ((ξ ^ 2 + a * η' ^ 2) / ((ξ ^ 2 + a) * ξ ^ 2)) := by
    field_simp
    ring
  rw [← sub_eq_zero, key, mul_eq_zero,
    or_iff_left (div_ne_zero hne (mul_ne_zero ha (pow_ne_zero 2 hξ))), sub_eq_zero,
    sq_eq_sq_iff_abs_eq_abs]

/-- The equation of a hyperboloid of parameter `η` at the point of coordinates `(ξ', η')`,
factored. The prolate case is `a = -1` and the oblate case is `a = 1`. -/
private theorem hyperboloid_sub_eq {a c η ξ' η' : ℝ} (ha : a ^ 2 = 1) (hc : c ≠ 0) (hη : η ≠ 0)
    (hη₁ : 1 - η ^ 2 ≠ 0) :
    a * (c ^ 2 * ((ξ' ^ 2 + a) * (1 - η' ^ 2)) / (c ^ 2 * (1 - η ^ 2)) -
      (c * ξ' * η') ^ 2 / (c ^ 2 * η ^ 2)) - 1 =
        (η' ^ 2 - η ^ 2) * -((a * ξ' ^ 2 + η ^ 2) / ((1 - η ^ 2) * η ^ 2)) := by
  field_simp
  linear_combination (1 - η' ^ 2) * η ^ 2 * ha

/-- If `x = (u, v, c ξ η)` with `u² + v² = c² (ξ² - 1) (1 - η²)`, then `x` has prolate
coordinates `(ξ, η, φ)` for some `φ ∈ [0, 2π)`. -/
private theorem exists_prolateMap_eq {c ξ η : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 = c ^ 2 * ((ξ ^ 2 - 1) * (1 - η ^ 2))) (hz : c * ξ * η = x 2) :
    ∃ φ ∈ Ico 0 (2 * π), prolateMap c (ξ, η, φ) = x := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_mul_sqrt_mul_cos_eq h
  refine ⟨φ, hφ, ?_⟩
  ext i; fin_cases i
  exacts [(prolateMap_apply_zero c _).trans h0, (prolateMap_apply_one c _).trans h1,
    (prolateMap_apply_two c _).trans hz]

/-- If `x = (u, v, c ξ η)` with `u² + v² = c² (ξ² + 1) (1 - η²)`, then `x` has oblate
coordinates `(ξ, η, φ)` for some `φ ∈ [0, 2π)`. -/
private theorem exists_oblateMap_eq {c ξ η : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 = c ^ 2 * ((ξ ^ 2 + 1) * (1 - η ^ 2))) (hz : c * ξ * η = x 2) :
    ∃ φ ∈ Ico 0 (2 * π), oblateMap c (ξ, η, φ) = x := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_mul_sqrt_mul_cos_eq h
  refine ⟨φ, hφ, ?_⟩
  ext i; fin_cases i
  exacts [(oblateMap_apply_zero c _).trans h0, (oblateMap_apply_one c _).trans h1,
    (oblateMap_apply_two c _).trans hz]

/-- On a spheroid `q / s + z² / (c² ξ²) = 1` with `q ≥ 0` and `s > 0`, the coordinate
`η = z / (c ξ)` satisfies `|η| ≤ 1` and `q = s (1 - η²)`. -/
private theorem abs_le_one_and_eq_of_spheroid {c ξ q s z : ℝ} (hq : 0 ≤ q) (hs : 0 < s)
    (h : q / s + z ^ 2 / (c ^ 2 * ξ ^ 2) = 1) :
    |z / (c * ξ)| ≤ 1 ∧ q = s * (1 - (z / (c * ξ)) ^ 2) := by
  rw [← mul_pow, ← div_pow] at h
  refine ⟨(sq_le_one_iff_abs_le_one _).1 (by linarith [div_nonneg hq hs.le]), ?_⟩
  rw [← h, add_sub_cancel_right, mul_div_cancel₀ _ hs.ne']

/-! ### Prolate coordinate surfaces -/

/-- Let `c ≠ 0`, `|ξ| > 1` and `|η'| ≤ 1`. The point with prolate coordinates
`(ξ', η', φ')` lies on the spheroid `ρ² / (c² (ξ² - 1)) + z² / (c² ξ²) = 1`, whose foci are
`(0, 0, ±c)`, exactly when `|ξ'| = |ξ|`. -/
theorem prolateMap_spheroid_iff {c ξ : ℝ} (hc : c ≠ 0) (hξ : 1 < |ξ|) {p : ℝ × ℝ × ℝ}
    (hp : |p.2.1| ≤ 1) :
    (prolateMap c p 0 ^ 2 + prolateMap c p 1 ^ 2) / (c ^ 2 * (ξ ^ 2 - 1)) +
      prolateMap c p 2 ^ 2 / (c ^ 2 * ξ ^ 2) = 1 ↔ |p.1| = |ξ| := by
  have hξ1 : 1 < ξ ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 hξ
  have hη1 : p.2.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hp
  rcases lt_or_ge |p.1| 1 with hp₁ | hp₁
  · -- for `|ξ'| < 1` the point lies on the axis between the foci, and neither side holds
    have hp1 : p.1 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hp₁
    rw [prolateMap_sq_add_sq_of_nonpos c
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), prolateMap_apply_two, zero_div,
      zero_add]
    refine iff_of_false (fun h ↦ ?_) (hp₁.trans hξ).ne
    have hmul := sq_mul_sq_eq_of_div_eq_one h
    linarith [mul_le_of_le_one_right (sq_nonneg p.1) hη1]
  rw [prolateMap_sq_add_sq c (prolate_radicand_nonneg hp₁ hp), prolateMap_apply_two]
  simp only [sub_eq_add_neg _ (1 : ℝ)]
  exact spheroid_eq_one_iff hc (abs_pos.1 (one_pos.trans hξ)) (by linarith) (by linarith)

/-- Let `c ≠ 0`, `0 < |η| < 1` and `|ξ'| ≥ 1`. The point with prolate coordinates
`(ξ', η', φ')` lies on the two-sheeted hyperboloid `z² / (c² η²) - ρ² / (c² (1 - η²)) = 1`, whose
foci are `(0, 0, ±c)`, exactly when `|η'| = |η|`. -/
theorem prolateMap_hyperboloid_iff {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0) (hη₁ : |η| < 1)
    {p : ℝ × ℝ × ℝ} (hp : 1 ≤ |p.1|) :
    prolateMap c p 2 ^ 2 / (c ^ 2 * η ^ 2) -
      (prolateMap c p 0 ^ 2 + prolateMap c p 1 ^ 2) / (c ^ 2 * (1 - η ^ 2)) = 1 ↔
        |p.2.1| = |η| := by
  have hη1 : η ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hη₁
  have hξ1 : 1 ≤ p.1 ^ 2 := (one_le_sq_iff_one_le_abs _).2 hp
  rcases lt_or_ge 1 |p.2.1| with hp₂ | hp₂
  · -- for `|η'| > 1` the point lies on the axis outside the foci, and neither side holds
    have hp2 : 1 < p.2.1 ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 hp₂
    rw [prolateMap_sq_add_sq_of_nonpos c
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)), prolateMap_apply_two, zero_div,
      sub_zero]
    refine iff_of_false (fun h ↦ ?_) (hη₁.trans hp₂).ne'
    have hmul := sq_mul_sq_eq_of_div_eq_one h
    linarith [le_mul_of_one_le_left (sq_nonneg p.2.1) hξ1]
  have key := hyperboloid_sub_eq (a := -1) (ξ' := p.1) (η' := p.2.1) (by norm_num) hc hη
    (by linarith)
  have hne : -((-1 * p.1 ^ 2 + η ^ 2) / ((1 - η ^ 2) * η ^ 2)) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (by linarith) (mul_ne_zero (by linarith) (pow_ne_zero 2 hη)))
  rw [neg_one_mul, neg_sub, ← sub_eq_add_neg] at key
  rw [prolateMap_sq_add_sq c (prolate_radicand_nonneg hp hp₂), prolateMap_apply_two,
    ← sub_eq_zero, key, mul_eq_zero, or_iff_left hne, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-- For `c ≠ 0` and `|ξ| > 1`, the prolate coordinate surface of parameter `ξ`, with `η` in
`[-1, 1]`, is the spheroid `ρ² / (c² (ξ² - 1)) + z² / (c² ξ²) = 1`. -/
theorem prolateMap_image_spheroid {c ξ : ℝ} (hc : c ≠ 0) (hξ : 1 < |ξ|) :
    prolateMap c '' ({ξ} ×ˢ Icc (-1) 1 ×ˢ Ico 0 (2 * π)) =
      {x | (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (ξ ^ 2 - 1)) + x 2 ^ 2 / (c ^ 2 * ξ ^ 2) = 1} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
    rw [mem_singleton_iff] at hp₁
    exact (prolateMap_spheroid_iff hc hξ (abs_le.2 hp₂)).2 (by rw [hp₁])
  · intro h
    have hs : 0 < c ^ 2 * (ξ ^ 2 - 1) :=
      mul_pos (by positivity) (sub_pos.2 ((one_lt_sq_iff_one_lt_abs _).2 hξ))
    obtain ⟨hη, hq⟩ := abs_le_one_and_eq_of_spheroid (by positivity) hs h
    obtain ⟨φ, hφ, hx⟩ := exists_prolateMap_eq (hq.trans (mul_assoc _ _ _))
      (mul_div_cancel₀ _ (mul_ne_zero hc (abs_pos.1 (one_pos.trans hξ))))
    exact ⟨(ξ, _, φ), ⟨rfl, abs_le.1 hη, hφ⟩, hx⟩

/-- For `c ≠ 0` and `0 < |η| < 1`, the prolate coordinate surface of parameter `η`, with `ξ` in
`[1, ∞)`, is the sheet `0 < c η z` of the two-sheeted hyperboloid
`z² / (c² η²) - ρ² / (c² (1 - η²)) = 1`. -/
theorem prolateMap_image_hyperboloid {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0) (hη₁ : |η| < 1) :
    prolateMap c '' (Ici 1 ×ˢ {η} ×ˢ Ico 0 (2 * π)) =
      {x | x 2 ^ 2 / (c ^ 2 * η ^ 2) - (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (1 - η ^ 2)) = 1 ∧
        0 < c * η * x 2} := by
  have hcη : c * η ≠ 0 := mul_ne_zero hc hη
  ext x
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
    rw [mem_Ici] at hp₁
    rw [mem_singleton_iff] at hp₂
    refine ⟨(prolateMap_hyperboloid_iff hc hη hη₁ (hp₁.trans (le_abs_self _))).2 (by rw [hp₂]), ?_⟩
    rw [prolateMap_apply_two, hp₂]
    have : 0 < p.1 := one_pos.trans_le hp₁
    have : 0 < p.1 * (c * η) ^ 2 := by positivity
    linarith
  · rintro ⟨h, hpos⟩
    have hs : 0 < c ^ 2 * (1 - η ^ 2) :=
      mul_pos (by positivity) (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hη₁))
    have hξ0 : 0 < x 2 / (c * η) :=
      div_pos_iff.2 (mul_pos_iff.1 (mul_comm (c * η) (x 2) ▸ hpos))
    rw [← mul_pow, ← div_pow] at h
    have hξ : 1 ≤ x 2 / (c * η) := by
      rw [← one_le_sq_iff₀ hξ0.le]
      linarith [div_nonneg (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2) hs.le]
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hs.ne'] at h
    obtain ⟨φ, hφ, hx⟩ := exists_prolateMap_eq (h.symm.trans (mul_left_comm _ _ _))
      (by rw [mul_right_comm, mul_div_cancel₀ _ hcη])
    exact ⟨(_, η, φ), ⟨hξ, rfl, hφ⟩, hx⟩

/-- For `c > 0` and `ξ > 1`, the points whose focal distances have the sum `2cξ` form the
spheroid `ρ² / (c² (ξ² - 1)) + z² / (c² ξ²) = 1`. -/
theorem prolateMapInv_fst_eq_iff {c ξ : ℝ} (hc : 0 < c) (hξ : 1 < ξ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv c x).1 = ξ ↔
      (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (ξ ^ 2 - 1)) + x 2 ^ 2 / (c ^ 2 * ξ ^ 2) = 1 := by
  obtain ⟨h₁, h₂, -⟩ := prolateMapInv_mem hc x
  rw [mem_Ici] at h₁
  have h := prolateMap_spheroid_iff hc.ne' (hξ.trans_le (le_abs_self ξ)) (abs_le.2 h₂)
  rw [prolateMap_prolateMapInv hc] at h
  rw [h, abs_of_pos (one_pos.trans_le h₁), abs_of_pos (one_pos.trans hξ)]

/-- For `0 < |η| < 1`, the points `x` with `r₋ - r₊ = 2cη` form the sheet `0 < η z` of the
two-sheeted hyperboloid `z² / (c² η²) - ρ² / (c² (1 - η²)) = 1`. Here `c` may have either sign;
for `c = 0` there are no such points. -/
theorem prolateMapInv_snd_fst_eq_iff {c η : ℝ} (hη : η ≠ 0) (hη₁ : |η| < 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (prolateMapInv c x).2.1 = η ↔
      x 2 ^ 2 / (c ^ 2 * η ^ 2) - (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (1 - η ^ 2)) = 1 ∧
        0 < η * x 2 := by
  wlog hc : 0 < c generalizing c
  · rcases (not_lt.1 hc).lt_or_eq with hc | rfl
    · have h := this (neg_pos.2 hc)
      rwa [prolateMapInv_neg_snd_fst, neg_sq] at h
    · simp [prolateMapInv_snd_fst, hη.symm]
  have h₁ := (prolateMapInv_mem hc x).1
  rw [mem_Ici] at h₁
  have h := prolateMap_hyperboloid_iff hc.ne' hη hη₁ (h₁.trans (le_abs_self _))
  have hz := prolateMap_apply_two c (prolateMapInv c x)
  rw [prolateMap_prolateMapInv hc] at h hz
  have hcξ : 0 < c * (prolateMapInv c x).1 := mul_pos hc (one_pos.trans_le h₁)
  rw [h, hz, mul_left_comm, mul_pos_iff_of_pos_left hcξ]
  refine ⟨fun h ↦ ⟨by rw [h], by rw [h]; exact mul_self_pos.2 hη⟩, fun ⟨h, hpos⟩ ↦ ?_⟩
  rcases abs_eq_abs.1 h with h | h
  · exact h
  · rw [h] at hpos
    linarith [mul_self_pos.2 hη]

/-! ### Oblate coordinate surfaces -/

/-- Let `c ≠ 0`, `ξ ≠ 0` and `|η'| ≤ 1`. The point with oblate coordinates `(ξ', η', φ')` lies on
the spheroid `ρ² / (c² (ξ² + 1)) + z² / (c² ξ²) = 1`, whose focal circle is `ρ = |c|`, `z = 0`,
exactly when `|ξ'| = |ξ|`. -/
theorem oblateMap_spheroid_iff {c ξ : ℝ} (hc : c ≠ 0) (hξ : ξ ≠ 0) {p : ℝ × ℝ × ℝ}
    (hp : |p.2.1| ≤ 1) :
    (oblateMap c p 0 ^ 2 + oblateMap c p 1 ^ 2) / (c ^ 2 * (ξ ^ 2 + 1)) +
      oblateMap c p 2 ^ 2 / (c ^ 2 * ξ ^ 2) = 1 ↔ |p.1| = |ξ| := by
  rw [oblateMap_sq_add_sq c hp, oblateMap_apply_two]
  exact spheroid_eq_one_iff hc hξ (by positivity) (by positivity)

/-- Let `c ≠ 0` and `0 < |η| < 1`. The point with oblate coordinates `(ξ', η', φ')` lies on the
one-sheeted hyperboloid `ρ² / (c² (1 - η²)) - z² / (c² η²) = 1`, whose focal circle is `ρ = |c|`,
`z = 0`, exactly when `|η'| = |η|`. -/
theorem oblateMap_hyperboloid_iff {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0) (hη₁ : |η| < 1)
    (p : ℝ × ℝ × ℝ) :
    (oblateMap c p 0 ^ 2 + oblateMap c p 1 ^ 2) / (c ^ 2 * (1 - η ^ 2)) -
      oblateMap c p 2 ^ 2 / (c ^ 2 * η ^ 2) = 1 ↔ |p.2.1| = |η| := by
  have hη1 : 1 - η ^ 2 ≠ 0 := (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hη₁)).ne'
  rcases lt_or_ge 1 |p.2.1| with hp | hp
  · -- for `|η'| > 1` the point lies on the axis, and neither side holds
    have hrad : (p.1 ^ 2 + 1) * (1 - p.2.1 ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.2 ((one_lt_sq_iff_one_lt_abs _).2 hp).le)
    have hρ : oblateMap c p 0 ^ 2 + oblateMap c p 1 ^ 2 = 0 := by simp [sqrt_eq_zero'.2 hrad]
    rw [hρ, zero_div, zero_sub]
    have : 0 ≤ oblateMap c p 2 ^ 2 / (c ^ 2 * η ^ 2) := by positivity
    exact iff_of_false (by linarith) (hη₁.trans hp).ne'
  have key := hyperboloid_sub_eq (a := 1) (ξ' := p.1) (η' := p.2.1) (one_pow 2) hc hη hη1
  have hne : -((1 * p.1 ^ 2 + η ^ 2) / ((1 - η ^ 2) * η ^ 2)) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (by positivity) (mul_ne_zero hη1 (pow_ne_zero 2 hη)))
  rw [one_mul] at key
  rw [oblateMap_sq_add_sq c hp, oblateMap_apply_two, ← sub_eq_zero, key, mul_eq_zero,
    or_iff_left hne, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-- For `c ≠ 0` and `ξ ≠ 0`, the oblate coordinate surface of parameter `ξ`, with `η` in
`[-1, 1]`, is the spheroid `ρ² / (c² (ξ² + 1)) + z² / (c² ξ²) = 1`. -/
theorem oblateMap_image_spheroid {c ξ : ℝ} (hc : c ≠ 0) (hξ : ξ ≠ 0) :
    oblateMap c '' ({ξ} ×ˢ Icc (-1) 1 ×ˢ Ico 0 (2 * π)) =
      {x | (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (ξ ^ 2 + 1)) + x 2 ^ 2 / (c ^ 2 * ξ ^ 2) = 1} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
    rw [mem_singleton_iff] at hp₁
    exact (oblateMap_spheroid_iff hc hξ (abs_le.2 hp₂)).2 (by rw [hp₁])
  · intro h
    obtain ⟨hη, hq⟩ := abs_le_one_and_eq_of_spheroid (by positivity) (by positivity) h
    obtain ⟨φ, hφ, hx⟩ := exists_oblateMap_eq (hq.trans (mul_assoc _ _ _))
      (mul_div_cancel₀ _ (mul_ne_zero hc hξ))
    exact ⟨(ξ, _, φ), ⟨rfl, abs_le.1 hη, hφ⟩, hx⟩

/-- For `c ≠ 0` and `0 < |η| < 1`, the oblate coordinate surface of parameter `η`, with `ξ` in
`[0, ∞)`, is the half `0 ≤ c η z` of the one-sheeted hyperboloid
`ρ² / (c² (1 - η²)) - z² / (c² η²) = 1`. -/
theorem oblateMap_image_hyperboloid {c η : ℝ} (hc : c ≠ 0) (hη : η ≠ 0) (hη₁ : |η| < 1) :
    oblateMap c '' (Ici 0 ×ˢ {η} ×ˢ Ico 0 (2 * π)) =
      {x | (x 0 ^ 2 + x 1 ^ 2) / (c ^ 2 * (1 - η ^ 2)) - x 2 ^ 2 / (c ^ 2 * η ^ 2) = 1 ∧
        0 ≤ c * η * x 2} := by
  have hcη : c * η ≠ 0 := mul_ne_zero hc hη
  ext x
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
    rw [mem_Ici] at hp₁
    rw [mem_singleton_iff] at hp₂
    refine ⟨(oblateMap_hyperboloid_iff hc hη hη₁ p).2 (by rw [hp₂]), ?_⟩
    rw [oblateMap_apply_two, hp₂]
    have : 0 ≤ p.1 * (c * η) ^ 2 := by positivity
    linarith
  · rintro ⟨h, hpos⟩
    have hs : 0 < c ^ 2 * (1 - η ^ 2) :=
      mul_pos (by positivity) (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hη₁))
    have hξ : 0 ≤ x 2 / (c * η) :=
      div_nonneg_iff.2 (mul_nonneg_iff.1 (mul_comm (c * η) (x 2) ▸ hpos))
    rw [← mul_pow, ← div_pow, sub_eq_iff_eq_add', div_eq_iff hs.ne'] at h
    obtain ⟨φ, hφ, hx⟩ := exists_oblateMap_eq (h.trans (mul_left_comm _ _ _))
      (by rw [mul_right_comm, mul_div_cancel₀ _ hcη])
    exact ⟨(_, η, φ), ⟨hξ, rfl, hφ⟩, hx⟩

/-! ### Numerical checks -/

/-- The point `prolateMap 2 (3/2, 1/2, 0)` has focal distances `2` and `4`. -/
example : dist (prolateMap 2 (3 / 2, 1 / 2, 0)) !₂[0, 0, 2] = 2 ∧
    dist (prolateMap 2 (3 / 2, 1 / 2, 0)) !₂[0, 0, -2] = 4 := by
  rw [dist_prolateMap_focus, dist_prolateMap_neg_focus] <;> norm_num [abs_of_pos]

end TauCeti
