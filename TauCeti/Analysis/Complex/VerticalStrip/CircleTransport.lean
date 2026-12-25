/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.Disk
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Basic

/-!
# Boundary data of the strip as a function on the unit circle

For `0 < θ < 1` the map `TauCeti.Complex.HadamardThreeLines.stripToDisk θ` sends the two boundary
lines `re z = 0` and `re z = 1` of the strip injectively onto two open arcs of the unit circle.
The arcs are separated by the two points `1` and `exp (2 π i θ)`, where the lines go off to
`im z = -∞` and `im z = +∞`. Given functions `h₀` and `h₁` on the real line, this file builds the
function `TauCeti.Complex.HadamardThreeLines.stripBoundaryToDisk θ h₀ h₁` on `ℂ` whose values on
the circle are

`h₀ t` at `stripToDisk θ (t i)`, `h₁ t` at `stripToDisk θ (1 + t i)`,

and `max (⨆ h₀) (⨆ h₁)` at the two separating points. It reads the parameter `t` off the inverse
`w ↦ (a - conj a * w) / (1 - w)`, `a = exp (π i θ)`, of the Möbius factor of `stripToDisk θ`
(`TauCeti.Complex.HadamardThreeLines.div_one_sub_stripToDisk`), which sends the two arcs to the
positive and the negative real axis, where it equals `exp (-π t)` and `-exp (-π t)`.

Boundary norms of holomorphic functions on the strip are naturally given on the two lines, while
the harmonic majorant bound for the complex interpolation method averages over the circle. With
the value `max (⨆ h₀) (⨆ h₁)` at the two separating points, upper semicontinuous `h₀` and `h₁` that
are bounded above give an upper semicontinuous function on `ℂ`
(`TauCeti.Complex.HadamardThreeLines.upperSemicontinuous_stripBoundaryToDisk`), which is what
approximation from above by continuous circle data needs.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3.
-/

public section

noncomputable section

open Complex Complex.HadamardThreeLines Set Filter
open scoped ComplexConjugate Real Topology

namespace TauCeti.Complex.HadamardThreeLines

variable {θ : ℝ} {h₀ h₁ : ℝ → ℝ}

/-- The real part of `(a - conj a * w) / (1 - w)`, `a = exp (π i θ)`, the inverse of the Möbius
factor of `stripToDisk θ`. On the two arcs of the circle it is `exp (-π t)` and `-exp (-π t)`. -/
private def halfPlaneCoord (θ : ℝ) (w : ℂ) : ℝ :=
  ((exp (π * I * θ) - conj (exp (π * I * θ)) * w) / (1 - w)).re

/-- Functions `h₀` and `h₁` on the two boundary lines of the strip, transported to the unit circle
by `stripToDisk θ`: the value at `stripToDisk θ (t i)` is `h₀ t`
(`TauCeti.Complex.HadamardThreeLines.stripBoundaryToDisk_stripToDisk_mul_I`), the value at
`stripToDisk θ (1 + t i)` is `h₁ t`
(`TauCeti.Complex.HadamardThreeLines.stripBoundaryToDisk_stripToDisk_one_add_mul_I`), and at the
two points `1` and `exp (2 π i θ)` of the circle that separate these arcs the value is
`max (⨆ t, h₀ t) (⨆ t, h₁ t)`. Only the values on the unit circle are meaningful. -/
def stripBoundaryToDisk (θ : ℝ) (h₀ h₁ : ℝ → ℝ) (w : ℂ) : ℝ :=
  if 0 < halfPlaneCoord θ w then h₀ (-Real.log (halfPlaneCoord θ w) / π)
  else if halfPlaneCoord θ w < 0 then h₁ (-Real.log (halfPlaneCoord θ w) / π)
  else max (⨆ t, h₀ t) (⨆ t, h₁ t)

private theorem stripBoundaryToDisk_of_pos {w : ℂ} (hw : 0 < halfPlaneCoord θ w) :
    stripBoundaryToDisk θ h₀ h₁ w = h₀ (-Real.log (halfPlaneCoord θ w) / π) := by
  rw [stripBoundaryToDisk, ite_eq_left hw]

private theorem stripBoundaryToDisk_of_neg {w : ℂ} (hw : halfPlaneCoord θ w < 0) :
    stripBoundaryToDisk θ h₀ h₁ w = h₁ (-Real.log (halfPlaneCoord θ w) / π) := by
  rw [stripBoundaryToDisk, ite_eq_right (lt_asymm hw), ite_eq_left hw]

private theorem stripBoundaryToDisk_of_eq_zero {w : ℂ} (hw : halfPlaneCoord θ w = 0) :
    stripBoundaryToDisk θ h₀ h₁ w = max (⨆ t, h₀ t) (⨆ t, h₁ t) := by
  rw [stripBoundaryToDisk, ite_eq_right hw.not_gt, ite_eq_right hw.not_lt]

private theorem halfPlaneCoord_stripToDisk (hθ : θ ∈ Ioo 0 1) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    halfPlaneCoord θ (stripToDisk θ z) = (exp (π * I * z)).re := by
  rw [halfPlaneCoord, div_one_sub_stripToDisk hθ hz]

/-- On the line `re z = 0`, the transported function takes the value of `h₀`. -/
@[simp]
theorem stripBoundaryToDisk_stripToDisk_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripBoundaryToDisk θ h₀ h₁ (stripToDisk θ (t * I)) = h₀ t := by
  have hexp : exp (π * I * (t * I)) = (Real.exp (-(π * t)) : ℂ) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (↑π * ↑t) * I_sq
  have hx : halfPlaneCoord θ (stripToDisk θ (t * I)) = Real.exp (-(π * t)) := by
    rw [halfPlaneCoord_stripToDisk hθ (by simp [mem_verticalClosedStrip_iff]), hexp, ofReal_re]
  rw [stripBoundaryToDisk_of_pos (hx ▸ Real.exp_pos _), hx, Real.log_exp, neg_neg,
    mul_div_cancel_left₀ t Real.pi_ne_zero]

/-- On the line `re z = 1`, the transported function takes the value of `h₁`. -/
@[simp]
theorem stripBoundaryToDisk_stripToDisk_one_add_mul_I (hθ : θ ∈ Ioo 0 1) (t : ℝ) :
    stripBoundaryToDisk θ h₀ h₁ (stripToDisk θ (1 + t * I)) = h₁ t := by
  have hexp : exp (π * I * (1 + t * I)) = (-Real.exp (-(π * t)) : ℂ) := by
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I, ofReal_exp, neg_one_mul]
    congr 2
    push_cast
    linear_combination (↑π * ↑t) * I_sq
  have hx : halfPlaneCoord θ (stripToDisk θ (1 + t * I)) = -Real.exp (-(π * t)) := by
    rw [halfPlaneCoord_stripToDisk hθ (by simp [mem_verticalClosedStrip_iff]), hexp, neg_re,
      ofReal_re]
  have hneg : -Real.exp (-(π * t)) < 0 := neg_lt_zero.2 (Real.exp_pos _)
  rw [stripBoundaryToDisk_of_neg (hx ▸ hneg), hx, Real.log_neg_eq_log, Real.log_exp, neg_neg,
    mul_div_cancel_left₀ t Real.pi_ne_zero]

/-- At the point `1` of the circle, the transported function takes the value
`max (⨆ t, h₀ t) (⨆ t, h₁ t)`. -/
@[simp]
theorem stripBoundaryToDisk_one :
    stripBoundaryToDisk θ h₀ h₁ 1 = max (⨆ t, h₀ t) (⨆ t, h₁ t) := by
  simp [stripBoundaryToDisk, halfPlaneCoord]

/-- At the point `exp (2 π i θ)` of the circle, the transported function takes the value
`max (⨆ t, h₀ t) (⨆ t, h₁ t)`. -/
@[simp]
theorem stripBoundaryToDisk_exp_two_pi_mul_I_mul :
    stripBoundaryToDisk θ h₀ h₁ (exp (2 * π * I * θ)) = max (⨆ t, h₀ t) (⨆ t, h₁ t) := by
  have h0 : exp (π * I * θ) - conj (exp (π * I * θ)) * exp (2 * π * I * θ) = 0 := by
    rw [← exp_conj, ← exp_add, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I, sub_eq_zero]
    congr 1
    ring
  simp [stripBoundaryToDisk, halfPlaneCoord, h0]

/-- If `h₀` and `h₁` are bounded above, so is the transported function, by
`max (⨆ t, h₀ t) (⨆ t, h₁ t)`. -/
theorem stripBoundaryToDisk_le (hb₀ : BddAbove (range h₀)) (hb₁ : BddAbove (range h₁)) (w : ℂ) :
    stripBoundaryToDisk θ h₀ h₁ w ≤ max (⨆ t, h₀ t) (⨆ t, h₁ t) := by
  rcases lt_trichotomy 0 (halfPlaneCoord θ w) with hx | hx | hx
  · exact (stripBoundaryToDisk_of_pos hx).trans_le (le_max_of_le_left (le_ciSup hb₀ _))
  · exact (stripBoundaryToDisk_of_eq_zero hx.symm).le
  · exact (stripBoundaryToDisk_of_neg hx).trans_le (le_max_of_le_right (le_ciSup hb₁ _))

/-- A common lower bound `m` of `h₀` and `h₁` is a lower bound of the transported function, if
`h₀` is bounded above (so that `m ≤ ⨆ t, h₀ t` at the two separating points). -/
theorem le_stripBoundaryToDisk (hb₀ : BddAbove (range h₀)) {m : ℝ} (hm₀ : ∀ t, m ≤ h₀ t)
    (hm₁ : ∀ t, m ≤ h₁ t) (w : ℂ) : m ≤ stripBoundaryToDisk θ h₀ h₁ w := by
  rcases lt_trichotomy 0 (halfPlaneCoord θ w) with hx | hx | hx
  · exact (hm₀ _).trans_eq (stripBoundaryToDisk_of_pos hx).symm
  · rw [stripBoundaryToDisk_of_eq_zero hx.symm]
    exact le_max_of_le_left ((hm₀ 0).trans (le_ciSup hb₀ 0))
  · exact (hm₁ _).trans_eq (stripBoundaryToDisk_of_neg hx).symm

/-- Upper semicontinuous functions `h₀` and `h₁` that are bounded above transport to an upper
semicontinuous function on `ℂ`. Away from the two separating points the transported function is
locally a composition of `h₀` or `h₁` with a continuous parameter, and at these points it takes
its largest value. -/
theorem upperSemicontinuous_stripBoundaryToDisk (hc₀ : UpperSemicontinuous h₀)
    (hc₁ : UpperSemicontinuous h₁) (hb₀ : BddAbove (range h₀)) (hb₁ : BddAbove (range h₁)) :
    UpperSemicontinuous (stripBoundaryToDisk θ h₀ h₁) := by
  intro w y hy
  -- Away from the zeros of the coordinate, it is continuous at `w`.
  have hc (hx : halfPlaneCoord θ w ≠ 0) : ContinuousAt (halfPlaneCoord θ) w := by
    have h1 : (1 : ℂ) - w ≠ 0 := fun h ↦ hx (by simp [halfPlaneCoord, h])
    exact continuous_re.continuousAt.comp ((continuousAt_const.sub (continuousAt_const.mul
      continuousAt_id)).div (continuousAt_const.sub continuousAt_id) h1)
  -- Near a point where the coordinate `x` is nonzero, the function is `h (-log x / π)` for one of
  -- `h = h₀` and `h = h₁`, and this composition with a continuous parameter is upper
  -- semicontinuous.
  have hloc {h : ℝ → ℝ} (hh : UpperSemicontinuous h) (hx : halfPlaneCoord θ w ≠ 0)
      (hw : stripBoundaryToDisk θ h₀ h₁ w = h (-Real.log (halfPlaneCoord θ w) / π))
      (hev : ∀ᶠ v in 𝓝 w, stripBoundaryToDisk θ h₀ h₁ v =
        h (-Real.log (halfPlaneCoord θ v) / π)) :
      ∀ᶠ v in 𝓝 w, stripBoundaryToDisk θ h₀ h₁ v < y := by
    rw [hw] at hy
    filter_upwards [(hh _).comp (((Real.continuousAt_log hx).comp (hc hx)).neg.div_const π) y hy,
      hev] with v hv hv'
    rwa [hv']
  rcases lt_trichotomy 0 (halfPlaneCoord θ w) with hx | hx | hx
  · refine hloc hc₀ hx.ne' (stripBoundaryToDisk_of_pos hx) ?_
    filter_upwards [(hc hx.ne').eventually (lt_mem_nhds hx)] with v hv
    exact stripBoundaryToDisk_of_pos hv
  · -- At a separating point the function takes its largest value.
    rw [stripBoundaryToDisk_of_eq_zero hx.symm] at hy
    exact Eventually.of_forall fun v ↦ (stripBoundaryToDisk_le hb₀ hb₁ v).trans_lt hy
  · refine hloc hc₁ hx.ne (stripBoundaryToDisk_of_neg hx) ?_
    filter_upwards [(hc hx.ne).eventually (gt_mem_nhds hx)] with v hv
    exact stripBoundaryToDisk_of_neg hv

end TauCeti.Complex.HadamardThreeLines
