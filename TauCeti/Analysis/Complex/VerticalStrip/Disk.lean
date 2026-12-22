/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# The unit strip in the unit disc, centred at a point of the real segment

For `0 < θ < 1` and `a = exp (π i θ)`, the map

`stripToDisk θ z = (exp (π i z) - a) / (exp (π i z) - conj a)`

is the composition of `z ↦ exp (π i z)`, which sends the closed strip `0 ≤ re z ≤ 1` into the
closed upper half-plane and its two boundary lines into the real axis, with the Möbius
transformation `w ↦ (w - a) / (w - conj a)` of the upper half-plane into the disc that sends `a`
to `0`. Consequently `stripToDisk θ` is holomorphic at every point of the closed strip, takes
values in the closed unit disc there, sends `θ` to the centre `0`, and sends both boundary lines
into the unit circle.

Through this map the normalized arc length of the circle becomes the harmonic measure of the
strip seen from `θ`, so averages over the circle of data transported from the two boundary lines
control the values at `θ` of bounded holomorphic functions on the strip. This is the change of
variables behind the logarithmic boundary estimates for the complex interpolation method.

## Main statements

* `TauCeti.Complex.HadamardThreeLines.stripToDisk_self`: `θ` is sent to `0`.
* `TauCeti.Complex.HadamardThreeLines.differentiableAt_stripToDisk`: holomorphy at every point of
  the closed strip.
* `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_le_one`: the closed strip is sent into the
  closed unit disc.
* `TauCeti.Complex.HadamardThreeLines.div_one_sub_stripToDisk`: the Möbius factor is inverted by
  `w ↦ (a - conj a * w) / (1 - w)`, which recovers `exp (π i z)` from `stripToDisk θ z`.
* `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_mul_I`,
  `TauCeti.Complex.HadamardThreeLines.norm_stripToDisk_one_add_mul_I`: the two boundary lines are
  sent into the unit circle.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3 and §4.5 (p. 99).
-/

public section

open Complex Complex.HadamardThreeLines Set
open scoped ComplexConjugate Real

namespace TauCeti.Complex.HadamardThreeLines

variable {θ : ℝ} {z : ℂ}

/-- The map `z ↦ (exp (π i z) - a) / (exp (π i z) - conj a)` with `a = exp (π i θ)`. For
`0 < θ < 1` it sends the closed strip `0 ≤ re z ≤ 1` into the closed unit disc, its two boundary
lines into the unit circle and `θ` to `0`. -/
noncomputable def stripToDisk (θ : ℝ) (z : ℂ) : ℂ :=
  (exp (π * I * z) - exp (π * I * θ)) / (exp (π * I * z) - conj (exp (π * I * θ)))

theorem stripToDisk_def (θ : ℝ) (z : ℂ) :
    stripToDisk θ z =
      (exp (π * I * z) - exp (π * I * θ)) / (exp (π * I * z) - conj (exp (π * I * θ))) := by
  rw [stripToDisk]

/-- The point `θ` is sent to the centre of the disc. -/
@[simp]
theorem stripToDisk_self (θ : ℝ) : stripToDisk θ θ = 0 := by
  simp [stripToDisk_def]

/-- The centre `exp (π i θ)` of the Möbius factor lies in the open upper half-plane. -/
theorem exp_pi_mul_I_mul_ofReal_im_pos (hθ : θ ∈ Ioo 0 1) :
    0 < (exp (π * I * θ)).im :=
  TauCeti.exp_pi_mul_I_mul_im_pos (by simpa using hθ)

/-- The denominator of `stripToDisk θ` does not vanish on the closed strip. -/
theorem exp_pi_mul_I_mul_sub_conj_ne_zero (hθ : θ ∈ Ioo 0 1)
    (hz : z ∈ verticalClosedStrip 0 1) : exp (π * I * z) - conj (exp (π * I * θ)) ≠ 0 :=
  TauCeti.sub_conj_ne_zero_of_im_nonneg
    (TauCeti.exp_pi_mul_I_mul_im_nonneg (mem_verticalClosedStrip_iff.mp hz))
    (exp_pi_mul_I_mul_ofReal_im_pos hθ)

/-- The Möbius factor of `stripToDisk θ` is inverted by `w ↦ (a - conj a * w) / (1 - w)`, with
`a = exp (π i θ)`: on the closed strip this recovers `exp (π i z)` from `stripToDisk θ z`. -/
theorem div_one_sub_stripToDisk (hθ : θ ∈ Ioo 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    (exp (π * I * θ) - conj (exp (π * I * θ)) * stripToDisk θ z) / (1 - stripToDisk θ z) =
      exp (π * I * z) := by
  have hpos := exp_pi_mul_I_mul_ofReal_im_pos hθ
  have h := TauCeti.moebius_inv_moebius (a := (1 : ℂ)) (b := -exp (π * I * θ)) (c := 1)
      (d := -conj (exp (π * I * θ)))
      (by
        convert TauCeti.sub_conj_ne_zero_of_im_nonneg hpos.le hpos using 1
        ring)
      (by simpa only [one_mul, sub_eq_add_neg] using exp_pi_mul_I_mul_sub_conj_ne_zero hθ hz)
  simp only [one_mul, ← sub_eq_add_neg] at h
  rw [stripToDisk_def]
  convert h using 1
  congr 1 <;> ring

/-- `stripToDisk θ` is holomorphic at every point of the closed strip. -/
theorem differentiableAt_stripToDisk (hθ : θ ∈ Ioo 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    DifferentiableAt ℂ (stripToDisk θ) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => exp (π * I * w)) z := by fun_prop
  rw [funext (stripToDisk_def θ)]
  exact (hd.sub_const _).div (hd.sub_const _) (exp_pi_mul_I_mul_sub_conj_ne_zero hθ hz)

/-- `stripToDisk θ` sends the closed strip into the closed unit disc. -/
theorem norm_stripToDisk_le_one (hθ : θ ∈ Icc 0 1) (hz : z ∈ verticalClosedStrip 0 1) :
    ‖stripToDisk θ z‖ ≤ 1 := by
  rw [stripToDisk_def]
  exact TauCeti.norm_sub_div_sub_conj_le_one
    (TauCeti.exp_pi_mul_I_mul_im_nonneg (mem_verticalClosedStrip_iff.mp hz))
    (TauCeti.exp_pi_mul_I_mul_im_nonneg (by simpa using hθ))

/-- On the boundary lines of the strip, `stripToDisk θ` takes values on the unit circle. -/
private theorem norm_stripToDisk_of_re_eq (hθ : θ ∈ Ioo 0 1) (hz : z.re = 0 ∨ z.re = 1) :
    ‖stripToDisk θ z‖ = 1 := by
  rw [stripToDisk_def]
  exact TauCeti.norm_sub_div_sub_conj_of_im_eq_zero (TauCeti.exp_pi_mul_I_mul_im_eq_zero hz)
    (exp_pi_mul_I_mul_ofReal_im_pos hθ).ne'

/-- `stripToDisk θ` sends the line `re z = 0` into the unit circle. -/
@[simp]
theorem norm_stripToDisk_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) : ‖stripToDisk θ (t * I)‖ = 1 :=
  norm_stripToDisk_of_re_eq hθ (.inl (by simp))

/-- `stripToDisk θ` sends the line `re z = 1` into the unit circle. -/
@[simp]
theorem norm_stripToDisk_one_add_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    ‖stripToDisk θ (1 + t * I)‖ = 1 :=
  norm_stripToDisk_of_re_eq hθ (.inr (by simp))

end TauCeti.Complex.HadamardThreeLines
