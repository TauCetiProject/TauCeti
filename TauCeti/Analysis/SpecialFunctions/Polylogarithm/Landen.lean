/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy

/-!
# Landen's identity for the dilogarithm

For every `w` off the cut `[1, ∞)`, that is with `1 - w` in the slit plane, the principal
dilogarithm satisfies Landen's identity

`Li₂(w) + Li₂(w / (w - 1)) = -Log(1 - w)² / 2`.

The Möbius map `w ↦ w / (w - 1)` is an involution of `ℂ ∖ [1, ∞)`: it fixes `0`, and
`1 - w / (w - 1) = (1 - w)⁻¹`, so both dilogarithms are evaluated on their principal domain. The
identity rewrites dilogarithms of arguments of the form `w / (w - 1)`; for instance it turns the
`Li₂(x)` and `Li₂(y)` terms of Abel's five-term identity at `x = Z / (Z - 1)` back into `Li₂(Z)`.

The hypothesis cannot be dropped. At `w = 1` the left side is `Li₂(1) + Li₂(0) = π² / 6`, since
division by zero is zero, while the right side is `0`. For real `w > 1` both arguments lie on the
cut, where `TauCeti.Polylog.polylog` takes its lower boundary values, and the imaginary parts of
the two sides are `-π log (w² / (w - 1))` and `-π log (w - 1)`.

## Main results

* `TauCeti.Polylog.polylog_two_add_polylog_two_div_sub_one`: Landen's identity on
  `ℂ ∖ [1, ∞)`.

## Implementation notes

On the open, star-convex domain `{w | 1 - w ∈ slitPlane}` the defect
`Li₂(w) + Li₂(w / (w - 1)) + Log(1 - w)² / 2` has derivative zero, by Euler's recursion
`w Li₂'(w) = -Log(1 - w)` and `Log((1 - w)⁻¹) = -Log(1 - w)`; at `w = 0` the derivative is read
from `Li₂'(0) = 1`. The defect vanishes at `w = 0`.

## References

* Leonard Lewin, *Polylogarithms and associated functions*, North-Holland (1981), Chapter 1.
* Don Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer (2007), Part I §1, pp. 6–7.
-/

public section

open Complex (slitPlane slitPlane_ne_zero)

namespace TauCeti.Polylog

/-- On `{w | 1 - w ∈ slitPlane}`, the point `w / (w - 1)` lies in the same domain:
`1 - w / (w - 1) = (1 - w)⁻¹`. -/
private lemma one_sub_div_sub_one {w : ℂ} (hw : 1 - w ∈ slitPlane) :
    1 - w / (w - 1) = (1 - w)⁻¹ := by
  have h : w - 1 ≠ 0 := fun h ↦ slitPlane_ne_zero hw (by linear_combination -h)
  have h' : 1 - w ≠ 0 := slitPlane_ne_zero hw
  field_simp
  ring

/-- The defect of Landen's identity has derivative zero on `{w | 1 - w ∈ slitPlane}`. -/
private lemma hasDerivAt_landen_defect {w : ℂ} (hw : 1 - w ∈ slitPlane) :
    HasDerivAt (fun v : ℂ ↦ polylog 2 v + polylog 2 (v / (v - 1)) +
      Complex.log (1 - v) ^ 2 / 2) 0 w := by
  have hw1 : w - 1 ≠ 0 := fun h ↦ slitPlane_ne_zero hw (by linear_combination -h)
  have hu : 1 - w / (w - 1) ∈ slitPlane := by
    rw [one_sub_div_sub_one hw]
    exact Complex.inv_mem_slitPlane_iff.mpr hw
  have hD : ∀ z : ℂ, 1 - z ∈ slitPlane → HasDerivAt (polylog 2) (deriv (polylog 2) z) z :=
    fun z hz ↦ (differentiableAt_polylog 2 hz).hasDerivAt
  -- Off `0`, Euler's recursion `z Li₂'(z) = Li₁(z)` gives `Li₂'(z) = -Log(1 - z) / z`.
  have hD' : ∀ z : ℂ, 1 - z ∈ slitPlane → z ≠ 0 →
      deriv (polylog 2) z = -Complex.log (1 - z) / z := fun z hz hz0 ↦ by
    simpa using deriv_polylog 2 hz hz0
  have h1w : HasDerivAt (fun v : ℂ ↦ 1 - v) (0 - 1) w :=
    (hasDerivAt_const w 1).sub (hasDerivAt_id' w)
  have h := ((hD w hw).add ((hD _ hu).comp w ((hasDerivAt_id' w).div
    ((hasDerivAt_id' w).sub_const 1) hw1))).add
    ((((Complex.hasDerivAt_log hw).comp w h1w).pow 2).div_const 2)
  refine h.congr_deriv ?_
  -- It remains to show that the derivative computed by the chain rule vanishes.
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [(hasDerivAt_polylog_zero 2).deriv]
  rw [hD' w hw hw0, hD' _ hu (div_ne_zero hw0 hw1), one_sub_div_sub_one hw,
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hw)]
  have hw1' : 1 - w ≠ 0 := slitPlane_ne_zero hw
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **Landen's identity** for the dilogarithm. For every `w` off the cut `[1, ∞)`,
`Li₂(w) + Li₂(w / (w - 1)) = -Log(1 - w)² / 2`, with Mathlib's principal logarithm. -/
theorem polylog_two_add_polylog_two_div_sub_one {w : ℂ} (hw : 1 - w ∈ slitPlane) :
    polylog 2 w + polylog 2 (w / (w - 1)) = -(Complex.log (1 - w) ^ 2 / 2) := by
  let F : ℂ → ℂ := fun v ↦ polylog 2 v + polylog 2 (v / (v - 1)) + Complex.log (1 - v) ^ 2 / 2
  have hF : ∀ v ∈ {v : ℂ | 1 - v ∈ slitPlane}, HasDerivAt F 0 v := fun v hv ↦
    hasDerivAt_landen_defect hv
  have hconst := Complex.isOpen_setOf_one_sub_mem_slitPlane.is_const_of_deriv_eq_zero
    Complex.isPreconnected_setOf_one_sub_mem_slitPlane
    (fun v hv ↦ (hF v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ (hF v hv).deriv) (x := w) (y := 0) hw (by simp)
  have h0 : F 0 = 0 := by simp [F]
  rw [h0] at hconst
  simp only [F] at hconst
  linear_combination hconst

end TauCeti.Polylog
