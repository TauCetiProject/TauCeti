/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.KernelAngles
import TauCeti.Combinatorics.Tiling.Lozenge.IncompleteBeta

/-!
# Sine weights of a slope

For a slope `(s, t)` in the open slope triangle, `s > 0`, `t > 0`, `s + t < 1`, the sine weights are
the type weights

`w(s, t) = (sin πs, sin πt, sin π(1 − s − t))`

(`TauCeti.lozengeSineWeights`). By the law of sines these are, up to a common factor, the sides of a
triangle with angles `πs`, `πt`, `π(1 − s − t)`. So they are liquid
(`TauCeti.isLiquidWeights_lozengeSineWeights`), and the angles opposite `w₁` and `w₂` are `πs` and
`πt` (`TauCeti.lozengeTriangleAngle_lozengeSineWeights_zero`,
`TauCeti.lozengeTriangleAngle_lozengeSineWeights_one`). Hence every interior slope is the slope of
a determinantal lozenge measure.

The angles are those of any triangle with sides the sines of its angles
(`TauCeti.lozengeTriangleAngle_sin_of_add_add_eq_pi`).

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2.
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 6.1 and Corollary 6.3.
-/

public section

noncomputable section

open Real

namespace TauCeti

/-- The **sine weights** `(sin πs, sin πt, sin π(1 − s − t))` of a slope `(s, t)`. -/
def lozengeSineWeights (s t : ℝ) : Fin 3 → ℝ :=
  ![sin (π * s), sin (π * t), sin (π * (1 - s - t))]

theorem lozengeSineWeights_def (s t : ℝ) :
    lozengeSineWeights s t = ![sin (π * s), sin (π * t), sin (π * (1 - s - t))] :=
  (rfl)

@[simp] theorem lozengeSineWeights_zero (s t : ℝ) : lozengeSineWeights s t 0 = sin (π * s) :=
  (rfl)

@[simp] theorem lozengeSineWeights_one (s t : ℝ) : lozengeSineWeights s t 1 = sin (π * t) :=
  (rfl)

@[simp] theorem lozengeSineWeights_two (s t : ℝ) :
    lozengeSineWeights s t 2 = sin (π * (1 - s - t)) :=
  (rfl)

variable {s t : ℝ}

/-- The sine weights of an interior slope are liquid. -/
theorem isLiquidWeights_lozengeSineWeights (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    IsLiquidWeights (lozengeSineWeights s t 0) (lozengeSineWeights s t 1)
      (lozengeSineWeights s t 2) := by
  rw [lozengeSineWeights_zero, lozengeSineWeights_one, lozengeSineWeights_two]
  exact isLiquidWeights_of_eq_mul_norm (im_complexSlope_pos hs ht hst)
    (sin_pi_mul_one_sub_sub_pos hs ht hst) (sin_pi_mul_eq_mul_norm_one_sub_complexSlope hs ht hst)
    (sin_pi_mul_eq_mul_norm_complexSlope hs ht hst)

/-- The angle opposite the first sine weight is `πs`, for an interior slope `(s, t)` and for
`s = 0`. -/
theorem lozengeTriangleAngle_lozengeSineWeights_zero (hs : 0 ≤ s) (ht : 0 < t)
    (hst : s + t < 1) :
    lozengeTriangleAngle (lozengeSineWeights s t 0) (lozengeSineWeights s t 1)
      (lozengeSineWeights s t 2) = π * s := by
  rw [lozengeSineWeights_zero, lozengeSineWeights_one, lozengeSineWeights_two]
  exact lozengeTriangleAngle_sin_of_add_add_eq_pi (mul_nonneg pi_pos.le hs) (mul_pos pi_pos ht)
    (mul_pos pi_pos (by linarith)) (by ring)

/-- The angle opposite the second sine weight is `πt`, for an interior slope `(s, t)` and for
`t = 0`. -/
theorem lozengeTriangleAngle_lozengeSineWeights_one (hs : 0 < s) (ht : 0 ≤ t)
    (hst : s + t < 1) :
    lozengeTriangleAngle (lozengeSineWeights s t 1) (lozengeSineWeights s t 0)
      (lozengeSineWeights s t 2) = π * t := by
  rw [lozengeSineWeights_zero, lozengeSineWeights_one, lozengeSineWeights_two]
  exact lozengeTriangleAngle_sin_of_add_add_eq_pi (mul_nonneg pi_pos.le ht) (mul_pos pi_pos hs)
    (mul_pos pi_pos (by linarith)) (by ring)

/-- The angle opposite the third sine weight is `π(1 − s − t)`, for an interior slope `(s, t)` and
for `s + t = 1`. -/
theorem lozengeTriangleAngle_lozengeSineWeights_two (hs : 0 < s) (ht : 0 < t)
    (hst : s + t ≤ 1) :
    lozengeTriangleAngle (lozengeSineWeights s t 2) (lozengeSineWeights s t 0)
      (lozengeSineWeights s t 1) = π * (1 - s - t) := by
  rw [lozengeSineWeights_zero, lozengeSineWeights_one, lozengeSineWeights_two]
  exact lozengeTriangleAngle_sin_of_add_add_eq_pi (mul_nonneg pi_pos.le (by linarith))
    (mul_pos pi_pos hs) (mul_pos pi_pos ht) (by ring)

end TauCeti
