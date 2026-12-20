/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.LinearCombination

/-!
# Shock speeds of a convex flux and the Lax condition

A jump between two states `a ≠ b` of the scalar conservation law `∂ₜu + ∂ₓf(u) = 0` moves with
speed `s` when the Rankine–Hugoniot condition `f b - f a = s (b - a)` holds, so `s` is the slope
of the chord of `f` between the two states. For a flux that is convex between the states the
monotonicity of chord slopes places `s` between the characteristic speeds `f'(a) ≤ s ≤ f'(b)`
at the smaller state `a` and the larger state `b`, and between the chord slopes `slope f a k`
and `slope f k b` through any intermediate state `k`; strict convexity makes all of these
inequalities strict.

For the jump from the left state `uL` to the right state `uR` this gives the scalar *Lax
condition* `f'(uR) < s < f'(uL)`: for a strictly convex flux differentiable at the two states, a
jump satisfying the Rankine–Hugoniot condition satisfies the Lax condition exactly when it is
compressive, `uR < uL`.

## Main statements

* `TauCeti.eq_slope_of_sub_eq_mul_sub`: the Rankine–Hugoniot speed is the chord slope.
* `ConvexOn.deriv_le_of_sub_eq_mul_sub`, `ConvexOn.le_deriv_of_sub_eq_mul_sub`:
  `f'(a) ≤ s ≤ f'(b)` for `a < b` and a convex flux.
* `ConvexOn.slope_le_of_sub_eq_mul_sub`, `ConvexOn.le_slope_of_sub_eq_mul_sub`:
  `slope f a k ≤ s ≤ slope f k b` for `a < k < b`, the chord form of Oleinik's condition.
* `StrictConvexOn.deriv_lt_of_sub_eq_mul_sub`,
  `StrictConvexOn.lt_deriv_of_sub_eq_mul_sub`,
  `StrictConvexOn.slope_lt_of_sub_eq_mul_sub`,
  `StrictConvexOn.lt_slope_of_sub_eq_mul_sub`: the strict versions.
* `StrictConvexOn.lax_iff_of_sub_eq_mul_sub`: for a strictly convex flux, a jump from
  `uL` to `uR` satisfying the Rankine–Hugoniot condition satisfies `f'(uR) < s < f'(uL)` exactly
  when `uR < uL`.

## Provenance

Adapted from `rankineHugoniotSpeed_eq_slope`, `deriv_right_le_rankineHugoniotSpeed`,
`RankineHugoniot.slope_right_le`, `RankineHugoniot.laxShock_iff_right_lt_left` and the related
lemmas of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/Scalar/ConvexShock.lean`, Apache-2.0. PDEAtlas defines a
Rankine–Hugoniot predicate, a speed and a Lax predicate and states the compressive and expansive
cases separately for a flux convex on all of `ℝ`; here the condition is the bare equation, the
flux need only be convex on a set containing the two states, and both orientations are one
statement about the smaller and the larger state.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1 and §3.4.3.
* O. A. Oleinik, *Discontinuous solutions of non-linear differential equations*, Amer. Math. Soc.
  Transl. (2) 26 (1963), 95–172.
-/

public section

variable {S : Set ℝ} {f : ℝ → ℝ} {a b k s : ℝ}

namespace TauCeti

/-- The speed of a jump between distinct states satisfying the Rankine–Hugoniot condition
`f b - f a = s (b - a)` is the slope of the chord of the flux between the two states. -/
theorem eq_slope_of_sub_eq_mul_sub (h : f b - f a = s * (b - a)) (hab : a ≠ b) :
    s = slope f a b := by
  rw [slope_def_field, h, mul_div_cancel_right₀ _ (sub_ne_zero.2 hab.symm)]

end TauCeti

open TauCeti

/-- For a flux convex on a set containing the states `a < b`, the speed of a jump between them
is at least the characteristic speed `f'(a)` of the smaller state. -/
theorem ConvexOn.deriv_le_of_sub_eq_mul_sub (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (h : f b - f a = s * (b - a)) (hd : DifferentiableAt ℝ f a) :
    deriv f a ≤ s :=
  eq_slope_of_sub_eq_mul_sub h hab.ne ▸ hf.deriv_le_slope ha hb hab hd

/-- For a flux convex on a set containing the states `a < b`, the speed of a jump between them
is at most the characteristic speed `f'(b)` of the larger state. -/
theorem ConvexOn.le_deriv_of_sub_eq_mul_sub (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (h : f b - f a = s * (b - a)) (hd : DifferentiableAt ℝ f b) :
    s ≤ deriv f b :=
  eq_slope_of_sub_eq_mul_sub h hab.ne ▸ hf.slope_le_deriv ha hb hab hd

/-- For a flux convex on a set containing the states `a < b`, the speed of a jump between them
is at least the chord slope from `a` to any intermediate state `k`. -/
theorem ConvexOn.slope_le_of_sub_eq_mul_sub (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S)
    (hak : a < k) (hkb : k < b) (h : f b - f a = s * (b - a)) :
    slope f a k ≤ s := by
  rw [eq_slope_of_sub_eq_mul_sub h (hak.trans hkb).ne, slope_def_field, slope_def_field]
  exact hf.secant_mono_aux2 ha hb hak hkb

/-- For a flux convex on a set containing the states `a < b`, the speed of a jump between them
is at most the chord slope from any intermediate state `k` to `b`. -/
theorem ConvexOn.le_slope_of_sub_eq_mul_sub (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S)
    (hak : a < k) (hkb : k < b) (h : f b - f a = s * (b - a)) :
    s ≤ slope f k b := by
  rw [eq_slope_of_sub_eq_mul_sub h (hak.trans hkb).ne, slope_def_field, slope_def_field]
  exact hf.secant_mono_aux3 ha hb hak hkb

/-- For a flux strictly convex on a set containing the states `a < b`, the speed of a jump
between them is greater than the characteristic speed `f'(a)` of the smaller state. -/
theorem StrictConvexOn.deriv_lt_of_sub_eq_mul_sub (hf : StrictConvexOn ℝ S f) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a < b) (h : f b - f a = s * (b - a)) (hd : DifferentiableAt ℝ f a) :
    deriv f a < s :=
  eq_slope_of_sub_eq_mul_sub h hab.ne ▸ hf.deriv_lt_slope ha hb hab hd

/-- For a flux strictly convex on a set containing the states `a < b`, the speed of a jump
between them is less than the characteristic speed `f'(b)` of the larger state. -/
theorem StrictConvexOn.lt_deriv_of_sub_eq_mul_sub (hf : StrictConvexOn ℝ S f) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a < b) (h : f b - f a = s * (b - a)) (hd : DifferentiableAt ℝ f b) :
    s < deriv f b :=
  eq_slope_of_sub_eq_mul_sub h hab.ne ▸ hf.slope_lt_deriv ha hb hab hd

/-- For a flux strictly convex on a set containing the states `a < b`, the speed of a jump
between them is greater than the chord slope from `a` to any intermediate state `k`. -/
theorem StrictConvexOn.slope_lt_of_sub_eq_mul_sub (hf : StrictConvexOn ℝ S f) (ha : a ∈ S)
    (hb : b ∈ S) (hak : a < k) (hkb : k < b) (h : f b - f a = s * (b - a)) :
    slope f a k < s := by
  rw [eq_slope_of_sub_eq_mul_sub h (hak.trans hkb).ne, slope_def_field, slope_def_field]
  exact hf.secant_strict_mono_aux2 ha hb hak hkb

/-- For a flux strictly convex on a set containing the states `a < b`, the speed of a jump
between them is less than the chord slope from any intermediate state `k` to `b`. -/
theorem StrictConvexOn.lt_slope_of_sub_eq_mul_sub (hf : StrictConvexOn ℝ S f) (ha : a ∈ S)
    (hb : b ∈ S) (hak : a < k) (hkb : k < b) (h : f b - f a = s * (b - a)) :
    s < slope f k b := by
  rw [eq_slope_of_sub_eq_mul_sub h (hak.trans hkb).ne, slope_def_field, slope_def_field]
  exact hf.secant_strict_mono_aux3 ha hb hak hkb

/-- **The Lax condition for a strictly convex flux.** Let the flux be strictly convex on a set
containing the states `uL` and `uR` and differentiable at both. A jump from the left state `uL`
to the right state `uR` with speed `s` satisfying the Rankine–Hugoniot condition
`f uL - f uR = s (uL - uR)` satisfies the Lax condition `f'(uR) < s < f'(uL)` exactly when it is
compressive, `uR < uL`. -/
theorem StrictConvexOn.lax_iff_of_sub_eq_mul_sub {uL uR : ℝ} (hf : StrictConvexOn ℝ S f)
    (hL : uL ∈ S) (hR : uR ∈ S) (h : f uL - f uR = s * (uL - uR))
    (hdL : DifferentiableAt ℝ f uL) (hdR : DifferentiableAt ℝ f uR) :
    deriv f uR < s ∧ s < deriv f uL ↔ uR < uL := by
  refine ⟨fun hs ↦ ?_, fun hlt ↦
    ⟨hf.deriv_lt_of_sub_eq_mul_sub hR hL hlt h hdR, hf.lt_deriv_of_sub_eq_mul_sub hR hL hlt h hdL⟩⟩
  rcases lt_trichotomy uR uL with hlt | rfl | hlt
  · exact hlt
  · exact absurd (hs.1.trans hs.2) (lt_irrefl _)
  · have h' : f uR - f uL = s * (uR - uL) := by linear_combination -h
    exact absurd ((hf.deriv_lt_of_sub_eq_mul_sub hL hR hlt h' hdL).trans hs.2) (lt_irrefl _)
