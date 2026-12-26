/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5, OpenAI gpt-6.1-sol
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# The Cayley transform of the closed upper half-plane

The Cayley transform `z ↦ (z - i) / (z + i)` carries the open upper half-plane bijectively onto the
open unit disc, and the *closed* upper half-plane `{z | 0 ≤ z.im}` bijectively onto the closed unit
disc with the point `1` removed; the missing point `1` is the limit of the transform at infinity.

This file records these facts for the transform as a map `ℂ → ℂ`, so that a statement about maps
continuous on the closed unit disc and holomorphic inside it can be transported to the closed upper
half-plane. The open-half-plane restriction, centred at an arbitrary point of `ℍ`, is
`UpperHalfPlane.discCoordinate`. On the real boundary, translation and dilation identify the
map centred at any nonreal `z` with the usual Cayley transform, and its inverse coordinate is
`x ↦ z.re + z.im * inverseCayleyCoord x`.

## Main statements

* `TauCeti.norm_sub_I_lt_norm_add_I_iff`: a point is closer to `i` than to `-i` exactly when it
  lies in the open upper half-plane.
* `TauCeti.im_pos_of_norm_sub_I_lt_one`: a point at distance less than `1` from `i` lies in the
  open upper half-plane.
* `TauCeti.norm_sub_I_div_add_I_le_one_iff` and `TauCeti.norm_sub_I_div_add_I_lt_one_iff`: the
  transform lands in the closed (open) unit disc exactly at points of the closed (open) upper
  half-plane.
* `TauCeti.injOn_sub_I_div_add_I`: the transform is injective off its pole `-i`.
* `TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I`: the difference of two values of the transform.
* `TauCeti.continuousAt_sub_I_div_add_I` and `TauCeti.norm_sub_I_div_norm_add_I_ofReal`:
  continuity and unit norm at real boundary points.
* `TauCeti.one_sub_conj_mul_sub_I_div_add_I_ne_zero`: the denominator of a standard disc
  automorphism does not vanish at a real boundary point in Cayley coordinates.
* `TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet`: the transform is a bijection from the open
  upper half-plane onto the open unit disc.
* `TauCeti.bijOn_I_mul_one_add_div_one_sub_ball`: its inverse `w ↦ i (1 + w) / (1 - w)` is a
  bijection from the open unit disc onto the open upper half-plane.
* `TauCeti.bijOn_sub_I_div_add_I_im_nonneg`: the transform is a bijection from the closed upper
  half-plane onto the closed unit disc minus `1`.
* `TauCeti.bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff`: its inverse is a bijection from the
  closed unit disc minus `1` onto the closed upper half-plane.
* `TauCeti.neg_inv_I_mul_one_sub_div_one_add`,
  `TauCeti.I_mul_one_sub_div_one_add_mem_setOf_im_nonneg_inter_ball`: the inverse transform is
  `ζ ↦ i (1 - ζ) / (1 + ζ)` followed by `z ↦ -z⁻¹`, and the former sends the part of the closed
  unit disc in the right half-plane into the half-disc `{0 ≤ im w} ∩ B(0, 1)`.
* `TauCeti.differentiableOn_sub_I_div_add_I`: the transform is holomorphic away from its pole.
* `TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg`: in particular, it is holomorphic on a
  neighbourhood of the closed upper half-plane.
* `TauCeti.differentiableOn_inv_add_I` and `TauCeti.differentiableOn_inv_add_I_im_nonneg`: the
  same for `z ↦ 1 / (z + i)`.
* `TauCeti.hasDerivAt_I_mul_one_add_div_one_sub`: the derivative of the inverse transform.
* `DifferentiableOn.comp_I_mul_one_add_div_one_sub`: a function holomorphic on the upper half-plane
  transports to a function holomorphic on the unit disc.
* `TauCeti.logDeriv_deriv_I_mul_one_add_div_one_sub`: its pre-Schwarzian.
* `TauCeti.cayley_simple_fraction`: transport of a real-boundary simple fraction.
* `TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub`: the inverse identity.
* `TauCeti.sub_ofReal_div_one_sub_ofReal_mul_sub_I_div_add_I`: in Cayley coordinates, a real disc
  automorphism `w ↦ (w - r) / (1 - r w)` is a dilation of the upper half-plane.
* `TauCeti.sub_I_div_add_I_I_mul_one_add_div_one_sub`: the other inverse identity, away from
  `w = 1`.
* `TauCeti.I_mul_one_add_div_one_sub_add_I_ne_zero`: the inverse transform keeps `z + i` away
  from `0`.
* `TauCeti.I_mul_one_add_div_one_sub_add_I` and `TauCeti.one_sub_sub_I_div_add_I`: the
  denominators `z + i` and `1 - w` of the transform and its inverse, at each other's values.
* `TauCeti.re_I_mul_one_add_div_one_sub_mul_norm_one_sub_sq`: the real part of the inverse
  transform, `re (i (1 + w) / (1 - w)) ‖1 - w‖² = -2 im w`.
* `TauCeti.boundaryCayley`: the boundary Cayley map from `ℝ` to `Circle`.
* `TauCeti.cayleyAngle`: the angle `θ = π + 2 arctan x`, with `e^{iθ} = (x - i) / (x + i)`
  (`TauCeti.exp_cayleyAngle` in `Circle`, `TauCeti.exp_cayleyAngle_mul_I` in `ℂ`), derivative
  `2 / (1 + x ^ 2)` (`TauCeti.hasDerivAt_cayleyAngle`), range `(0, 2π)`
  (`TauCeti.range_cayleyAngle`) and chordal distances in
  `TauCeti.norm_exp_cayleyAngle_mul_I_sub_sq`.
* `TauCeti.I_mul_one_add_div_one_sub_ofReal_mul_sub_I_div_add_I` and
  `TauCeti.re_I_mul_one_add_div_one_sub_ofReal_mul_sub_I_div_add_I`: the inverse transform on the
  radius `r ↦ r (x - i) / (x + i)` of the disc, in closed form, and its real part in terms of its
  imaginary part.
* `TauCeti.tendsto_sub_I_div_add_I_cobounded`: the transform tends to `1` at infinity.
* `TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsNE_one`: its inverse tends to infinity at `1`,
  within the closed upper half-plane when approached from the closed disc
  (`TauCeti.tendsto_I_mul_one_add_div_one_sub_nhdsWithin_closedBall_sdiff_one`).
* `TauCeti.im_I_mul_sub_div_add`, `TauCeti.norm_mul_I_sub_div_add_I_le_one`,
  `TauCeti.mul_I_sub_I_mul_sub_div_add_div_add_I` and
  `TauCeti.I_mul_sub_mul_I_sub_div_add_I_div_add`: for a point `ζ` of the unit circle, the
  rotated transform `z ↦ i (ζ - z) / (ζ + z)` carries the closed unit disc minus `-ζ` onto the
  closed upper half-plane, with inverse `w ↦ ζ (i - w) / (w + i)`.
* `TauCeti.contDiffAt_I_mul_sub_div_add` and `TauCeti.contDiffAt_mul_I_sub_div_add_I`: these
  two maps are analytic away from their poles `-ζ` and `-i`.
* `TauCeti.re_sub_div_add_neg`: `(z - ζ) / (z + ζ)` lies in the open left half-plane for
  `‖z‖ < ‖ζ‖`.
* `Complex.inverseCayleyCoord`: the inverse transform `w ↦ i (1 + w) / (1 - w)` read as a real
  number, which inverts the transform (`Complex.inverseCayleyCoord_cayley`,
  `Complex.cayley_inverseCayleyCoord`) and agrees with the complex expression on the unit circle
  (`Complex.ofReal_inverseCayleyCoord`), where it is `w ↦ -Im w / (1 - Re w)`
  (`Complex.inverseCayleyCoord_eq_neg_im_div`).

The real inverse coordinate API is adapted from Kitware DKPS
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SpectralMeasure/Construction.lean`
(Jon Crall and Claude Opus 5; copyright (c) 2026 Kitware, Inc.; Apache-2.0).

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Ch. 3 §3.
-/

public section

open Bornology Complex Filter Metric Set Topology
open scoped ComplexConjugate ContDiff

namespace TauCeti

/-- The denominator of the Cayley transform does not vanish on the closed upper half-plane. -/
theorem add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [add_im, I_im, zero_im] at this
  linarith

/-- The squared distances from `z` to `-i` and to `i` differ by `4 * z.im`. -/
theorem norm_add_I_sq (z : ℂ) : ‖z + I‖ ^ 2 = ‖z - I‖ ^ 2 + 4 * z.im := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
  ring

/-- The distance from `i` to `conj z` is the distance from `z` to `-i`. -/
theorem norm_I_sub_conj (z : ℂ) : ‖I - conj z‖ = ‖z + I‖ := by
  rw [← RCLike.norm_conj, map_sub, conj_conj, conj_I, ← norm_neg]
  congr 1
  ring

/-- On the closed upper half-plane, the denominator of the Cayley transform has norm at least
`1`. -/
theorem one_le_norm_add_I_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ :=
  calc (1 : ℝ) ≤ (z + I).im := by simp; linarith
    _ ≤ |(z + I).im| := le_abs_self _
    _ ≤ ‖z + I‖ := abs_im_le_norm _

/-- At a real point `x`, the squared norm of the denominator of the Cayley transform is
`1 + x²`. -/
theorem norm_ofReal_add_I_sq (x : ℝ) : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- A point is closer to `i` than to `-i` exactly when it lies in the open upper half-plane. -/
theorem norm_sub_I_lt_norm_add_I_iff {z : ℂ} : ‖z - I‖ < ‖z + I‖ ↔ 0 < z.im := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_I_sq]
  constructor <;> intro h <;> linarith

/-- A point at distance less than `1` from `i` lies in the open upper half-plane. -/
theorem im_pos_of_norm_sub_I_lt_one {z : ℂ} (hz : ‖z - I‖ < 1) : 0 < z.im := by
  have h := (abs_im_le_norm (z - I)).trans_lt hz
  rw [sub_im, I_im] at h
  linarith [neg_abs_le (z.im - 1)]

/-- The Cayley transform lies in the closed unit disc exactly on the closed upper half-plane. -/
theorem norm_sub_I_div_add_I_le_one_iff {z : ℂ} (hz : z + I ≠ 0) :
    ‖(z - I) / (z + I)‖ ≤ 1 ↔ 0 ≤ z.im := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr hz), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_I_sq]
  constructor <;> intro h <;> linarith

/-- The Cayley transform lies in the open unit disc exactly on the open upper half-plane. -/
theorem norm_sub_I_div_add_I_lt_one_iff {z : ℂ} (hz : z + I ≠ 0) :
    ‖(z - I) / (z + I)‖ < 1 ↔ 0 < z.im := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_I_sq]
  constructor <;> intro h <;> linarith

/-- The Cayley transform is continuous at every real point. -/
theorem continuousAt_sub_I_div_add_I (x : ℝ) :
    ContinuousAt (fun z : ℂ => (z - I) / (z + I)) (x : ℂ) :=
  (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
    (add_I_ne_zero_of_im_nonneg (by simp))

/-- The Cayley transform of a real point lies on the unit circle. -/
@[simp] theorem norm_sub_I_div_norm_add_I_ofReal (x : ℝ) :
    ‖(x : ℂ) - I‖ / ‖(x : ℂ) + I‖ = 1 := by
  rw [← norm_div]
  have hx : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  refine le_antisymm ((norm_sub_I_div_add_I_le_one_iff hx).mpr (by simp)) (not_lt.mp fun h => ?_)
  simpa using (norm_sub_I_div_add_I_lt_one_iff hx).mp h

/-- The denominator of a standard disc automorphism does not vanish at the Cayley transform of a
real point. -/
theorem one_sub_conj_mul_sub_I_div_add_I_ne_zero (c : Complex.UnitDisc) (x : ℝ) :
    1 - (starRingEnd ℂ) (c : ℂ) * (((x : ℂ) - I) / ((x : ℂ) + I)) ≠ 0 := by
  intro h
  have hnorm : ‖(c : ℂ)‖ * ‖((x : ℂ) - I) / ((x : ℂ) + I)‖ = 1 := by
    have := congrArg norm (sub_eq_zero.mp h)
    simpa [norm_mul] using this.symm
  rw [norm_div, norm_sub_I_div_norm_add_I_ofReal x, mul_one] at hnorm
  exact (ne_of_lt c.norm_lt_one) hnorm

/-- The closed-disc criterion in the normal form used by `simp` after `norm_div`. -/
@[simp] theorem norm_sub_I_div_norm_add_I_le_one_iff {z : ℂ} (hz : z + I ≠ 0) :
    ‖z - I‖ / ‖z + I‖ ≤ 1 ↔ 0 ≤ z.im := by
  simpa only [norm_div] using norm_sub_I_div_add_I_le_one_iff hz

/-- The open-disc criterion in the normal form used by `simp` after `norm_div`. -/
@[simp] theorem norm_sub_I_div_norm_add_I_lt_one_iff {z : ℂ} (hz : z + I ≠ 0) :
    ‖z - I‖ / ‖z + I‖ < 1 ↔ 0 < z.im := by
  simpa only [norm_div] using norm_sub_I_div_add_I_lt_one_iff hz

/-- The Cayley transform is injective wherever its denominator does not vanish. -/
theorem injOn_sub_I_div_add_I :
    InjOn (fun z : ℂ => (z - I) / (z + I)) {z | z + I ≠ 0} := by
  intro z hz w hw h
  simp only [mem_ofPred_eq] at hz hw
  rw [div_eq_div_iff hz hw] at h
  have h2 : (2 * I) * (z - w) = 0 := by linear_combination h
  simpa [sub_eq_zero, I_ne_zero] using h2

/-- The Cayley transform has the difference quotient `2 * i / ((s + i) * (t + i))`. -/
theorem sub_I_div_add_I_sub_sub_I_div_add_I {s t : ℂ} (hs : s + I ≠ 0) (ht : t + I ≠ 0) :
    (s - I) / (s + I) - (t - I) / (t + I) = 2 * I * (s - t) / ((s + I) * (t + I)) := by
  rw [div_sub_div _ _ hs ht]
  ring

/-- The denominator `z + i` of the Cayley transform at `z = i (1 + w) / (1 - w)` is
`2 i / (1 - w)`. -/
theorem I_mul_one_add_div_one_sub_add_I {w : ℂ} (hw : w ≠ 1) :
    I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by
  have : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp
  ring

/-- The denominator `1 - w` of the inverse Cayley transform at `w = (z - i) / (z + i)` is
`2 i / (z + i)`. -/
theorem one_sub_sub_I_div_add_I {z : ℂ} (hz : z + I ≠ 0) :
    1 - (z - I) / (z + I) = 2 * I / (z + I) := by
  field_simp
  ring

/-- Away from `w = 1`, the value `i (1 + w) / (1 - w)` of the inverse Cayley transform keeps the
denominator `z + i` of the transform away from `0`. -/
theorem I_mul_one_add_div_one_sub_add_I_ne_zero {w : ℂ} (hw : w ≠ 1) :
    I * (1 + w) / (1 - w) + I ≠ 0 := by
  rw [I_mul_one_add_div_one_sub_add_I hw]
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (sub_ne_zero.mpr hw.symm)

/-- The inverse Cayley transform `w ↦ i (1 + w) / (1 - w)` is a right inverse of the transform
away from `w = 1`. -/
theorem sub_I_div_add_I_I_mul_one_add_div_one_sub {w : ℂ} (hw : w ≠ 1) :
    (I * (1 + w) / (1 - w) - I) / (I * (1 + w) / (1 - w) + I) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hnum : I * (1 + w) / (1 - w) - I = 2 * I * w / (1 - w) := by
    field_simp
    ring
  rw [I_mul_one_add_div_one_sub_add_I hw, hnum]
  field_simp

/-- The inverse Cayley transform takes the Cayley image of a point back to that point. -/
theorem I_mul_one_add_sub_I_div_add_I_div_one_sub {z : ℂ} (hz : z + I ≠ 0) :
    I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I)) = z := by
  field_simp
  ring

/-- In the Cayley coordinate `w = (z - i) / (z + i)` of the upper half-plane, the real disc
automorphism `w ↦ (w - r) / (1 - r w)` with `-1 < r < 1` is the dilation `z ↦ l z` by
`l = (1 - r) / (1 + r)`. -/
theorem sub_ofReal_div_one_sub_ofReal_mul_sub_I_div_add_I {z : ℂ} (hz : 0 < z.im) {r : ℝ}
    (hr₀ : -1 < r) (hr₁ : r < 1) :
    ((z - I) / (z + I) - r) / (1 - r * ((z - I) / (z + I))) =
      (z * ((1 - r) / (1 + r) : ℝ) - I) / (z * ((1 - r) / (1 + r) : ℝ) + I) := by
  have hI : z + I ≠ 0 := add_I_ne_zero_of_im_nonneg hz.le
  have hr : (1 + r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
  have hden : z + I - r * (z - I) ≠ 0 := fun h => by
    have := congrArg im h
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_im, zero_im] at this
    nlinarith
  have hnum : (z - I) / (z + I) - r = (z - I - r * (z + I)) / (z + I) := by
    field_simp
  have hden' : 1 - r * ((z - I) / (z + I)) = (z + I - r * (z - I)) / (z + I) := by
    field_simp
  have hle : z * ((1 - r) / (1 + r) : ℝ) + I ≠ 0 := fun h => by
    have := congrArg im h
    simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, I_im, zero_im] at this
    nlinarith [mul_pos hz (div_pos (by linarith : 0 < 1 - r) (by linarith : 0 < 1 + r))]
  rw [hnum, hden', div_div_div_cancel_right₀ hI, div_eq_div_iff hden hle]
  push_cast
  field_simp
  ring

/-- The real part of the inverse Cayley transform `i (1 + w) / (1 - w)`, weighted by
`‖1 - w‖²`, is `-2 im w`: the identity `re (i (1 + w) / (1 - w)) ‖1 - w‖² = -2 im w`. At the pole
`w = 1` both sides vanish, by the convention `x / 0 = 0`. -/
theorem re_I_mul_one_add_div_one_sub_mul_norm_one_sub_sq (w : ℂ) :
    (I * (1 + w) / (1 - w)).re * ‖1 - w‖ ^ 2 = -2 * w.im := by
  rcases eq_or_ne w 1 with rfl | h1
  · simp
  have hn0 : normSq (1 - w) ≠ 0 := normSq_eq_zero.not.mpr (sub_ne_zero.mpr h1.symm)
  rw [Complex.sq_norm, div_re]
  simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
  field_simp
  ring

/-- **The Cayley transform of the open upper half-plane.** The map `z ↦ (z - i) / (z + i)` is a
bijection from the open upper half-plane onto the open unit disc. -/
theorem bijOn_sub_I_div_add_I_upperHalfPlaneSet :
    BijOn (fun z : ℂ => (z - I) / (z + I)) UpperHalfPlane.upperHalfPlaneSet
      (ball 0 1) := by
  refine ⟨fun z hz => ?_, injOn_sub_I_div_add_I.mono fun z hz => ?_, fun w hw => ?_⟩
  · exact mem_ball_zero_iff.mpr
      ((norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg (le_of_lt hz))).mpr hz)
  · exact add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  · have hw1 : w ≠ 1 := by
      rintro rfl
      simp at hw
    refine ⟨_, ?_, sub_I_div_add_I_I_mul_one_add_div_one_sub hw1⟩
    rw [UpperHalfPlane.upperHalfPlaneSet, mem_ofPred_eq,
      ← norm_sub_I_div_add_I_lt_one_iff (I_mul_one_add_div_one_sub_add_I_ne_zero hw1),
      sub_I_div_add_I_I_mul_one_add_div_one_sub hw1]
    exact mem_ball_zero_iff.mp hw

/-- **The inverse Cayley transform.** The map `w ↦ i (1 + w) / (1 - w)` is a bijection from the
open unit disc onto the open upper half-plane; it inverts `z ↦ (z - i) / (z + i)`. -/
theorem bijOn_I_mul_one_add_div_one_sub_ball :
    BijOn (fun w : ℂ => I * (1 + w) / (1 - w)) (ball 0 1)
      UpperHalfPlane.upperHalfPlaneSet := by
  refine bijOn_sub_I_div_add_I_upperHalfPlaneSet.symm ⟨fun w hw => ?_, fun z hz => ?_⟩
  · refine sub_I_div_add_I_I_mul_one_add_div_one_sub ?_
    rintro rfl
    simp at hw
  · have hz' := add_I_ne_zero_of_im_nonneg (le_of_lt hz)
    exact I_mul_one_add_sub_I_div_add_I_div_one_sub hz'

/-- **The Cayley transform of the closed upper half-plane.** The map `z ↦ (z - i) / (z + i)` is a
bijection from the closed upper half-plane onto the closed unit disc with the point `1` removed. -/
theorem bijOn_sub_I_div_add_I_im_nonneg :
    BijOn (fun z : ℂ => (z - I) / (z + I)) {z | 0 ≤ z.im} (closedBall 0 1 \ {1}) := by
  refine ⟨fun z hz => ⟨?_, ?_⟩, injOn_sub_I_div_add_I.mono fun z hz =>
    add_I_ne_zero_of_im_nonneg hz, fun w hw => ?_⟩
  · exact mem_closedBall_zero_iff.mpr ((norm_sub_I_div_add_I_le_one_iff
      (add_I_ne_zero_of_im_nonneg hz)).mpr hz)
  · rw [mem_singleton_iff, div_eq_one_iff_eq (add_I_ne_zero_of_im_nonneg hz)]
    intro h
    have := congrArg Complex.im h
    simp only [sub_im, add_im, I_im] at this
    linarith
  · refine ⟨_, ?_, sub_I_div_add_I_I_mul_one_add_div_one_sub hw.2⟩
    rw [mem_ofPred_eq, ← norm_sub_I_div_add_I_le_one_iff
      (I_mul_one_add_div_one_sub_add_I_ne_zero hw.2),
      sub_I_div_add_I_I_mul_one_add_div_one_sub hw.2]
    exact mem_closedBall_zero_iff.mp hw.1

/-- **The inverse Cayley transform on the closed disc.** The map `w ↦ i (1 + w) / (1 - w)` is a
bijection from the closed unit disc with the point `1` removed onto the closed upper half-plane;
it inverts `z ↦ (z - i) / (z + i)`. -/
theorem bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff :
    BijOn (fun w : ℂ => I * (1 + w) / (1 - w)) (closedBall 0 1 \ {1}) {z | 0 ≤ z.im} :=
  bijOn_sub_I_div_add_I_im_nonneg.symm ⟨fun _ hw => sub_I_div_add_I_I_mul_one_add_div_one_sub hw.2,
    fun _ hz => I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hz)⟩

/-- The inverse Cayley transform `ζ ↦ i (1 + ζ) / (1 - ζ)` is `ζ ↦ i (1 - ζ) / (1 + ζ)` followed
by `z ↦ -z⁻¹`. -/
theorem neg_inv_I_mul_one_sub_div_one_add {ζ : ℂ} (h1 : 1 + ζ ≠ 0) (h2 : 1 - ζ ≠ 0) :
    -(I * (1 - ζ) / (1 + ζ))⁻¹ = I * (1 + ζ) / (1 - ζ) := by
  field_simp
  linear_combination -I_sq

/-- The map `ζ ↦ i (1 - ζ) / (1 + ζ)`, the inverse Cayley transform at `-ζ`, sends the part of the
closed unit disc in the open right half-plane into the half-disc `{0 ≤ im w} ∩ B(0, 1)`. -/
theorem I_mul_one_sub_div_one_add_mem_setOf_im_nonneg_inter_ball {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hre : 0 < ζ.re) :
    I * (1 - ζ) / (1 + ζ) ∈ {z : ℂ | 0 ≤ z.im} ∩ ball 0 1 := by
  have h1 : 1 + ζ ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have hmem : -ζ ∈ closedBall (0 : ℂ) 1 \ {1} :=
    ⟨by simpa using hζ, fun h ↦ by simp [neg_eq_iff_eq_neg.1 h] at hre; linarith⟩
  refine ⟨by simpa [← sub_eq_add_neg] using
    bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hmem, ?_⟩
  -- `‖1 - ζ‖ < ‖1 + ζ‖` is the Cayley inequality for `i ζ`, whose imaginary part is `re ζ`.
  have h := (norm_sub_I_lt_norm_add_I_iff (z := I * ζ)).2 (by simpa using hre)
  have hsub : ‖I * ζ - I‖ = ‖1 - ζ‖ := by
    rw [← mul_sub_one, norm_mul, norm_I, one_mul, norm_sub_rev]
  have hadd : ‖I * ζ + I‖ = ‖1 + ζ‖ := by
    rw [← mul_add_one, norm_mul, norm_I, one_mul, add_comm]
  rw [mem_ball_zero_iff, norm_div, norm_mul, norm_I, one_mul, div_lt_one (norm_pos_iff.2 h1),
    ← hsub, ← hadd]
  exact h

/-- The Cayley transform is complex differentiable away from its pole at `-i`. -/
theorem differentiableOn_sub_I_div_add_I :
    DifferentiableOn ℂ (fun z : ℂ => (z - I) / (z + I)) {z | z + I ≠ 0} :=
  (differentiableOn_id.sub (differentiableOn_const _)).div
    (differentiableOn_id.add (differentiableOn_const _)) fun _ hz => hz

/-- The Cayley transform is complex differentiable at every point of the closed upper half-plane. -/
theorem differentiableOn_sub_I_div_add_I_im_nonneg :
    DifferentiableOn ℂ (fun z : ℂ => (z - I) / (z + I)) {z | 0 ≤ z.im} :=
  differentiableOn_sub_I_div_add_I.mono fun _ hz => add_I_ne_zero_of_im_nonneg hz

/-- `z ↦ 1 / (z + i)` is complex differentiable away from its pole at `-i`. -/
theorem differentiableOn_inv_add_I :
    DifferentiableOn ℂ (fun z : ℂ => (z + I)⁻¹) {z | z + I ≠ 0} :=
  (differentiableOn_id.add_const I).inv fun _ hz => hz

/-- `z ↦ 1 / (z + i)` is complex differentiable on the closed upper half-plane `{z | 0 ≤ Im z}`. -/
theorem differentiableOn_inv_add_I_im_nonneg :
    DifferentiableOn ℂ (fun z : ℂ => (z + I)⁻¹) {z | 0 ≤ z.im} :=
  differentiableOn_inv_add_I.mono fun _ hz => add_I_ne_zero_of_im_nonneg hz

/-- The derivative of the inverse Cayley transform `w ↦ i (1 + w) / (1 - w)` away from its pole
at `1` is `2 i / (1 - w) ^ 2`. -/
theorem hasDerivAt_I_mul_one_add_div_one_sub {w : ℂ} (hw : w ≠ 1) :
    HasDerivAt (fun u : ℂ => I * (1 + u) / (1 - u)) (2 * I / (1 - w) ^ 2) w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  refine ((((hasDerivAt_id w).const_add 1).const_mul I).div
    ((hasDerivAt_id w).const_sub 1) h1).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Transport to the disc.** If `F` is holomorphic on the upper half-plane, then
`w ↦ F (i (1 + w) / (1 - w))` is holomorphic on the unit disc. -/
theorem _root_.DifferentiableOn.comp_I_mul_one_add_div_one_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℂ → E} (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun w ↦ F (I * (1 + w) / (1 - w))) (ball 0 1) := by
  refine hF.comp (fun w hw ↦ ?_) bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hw
  exact (hasDerivAt_I_mul_one_add_div_one_sub hw1).differentiableAt.differentiableWithinAt

/-- The inverse Cayley transform tends to infinity as the disc variable tends to its pole `1`. -/
theorem tendsto_I_mul_one_add_div_one_sub_nhdsNE_one :
    Tendsto (fun ζ : ℂ => I * (1 + ζ) / (1 - ζ)) (𝓝[≠] 1) (cobounded ℂ) := by
  have hzero : Tendsto (fun ζ : ℂ => 1 - ζ) (𝓝[≠] 1) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun ζ : ℂ => 1 - ζ) (𝓝[≠] 1) (𝓝 (1 - 1)))
    · exact eventually_nhdsWithin_of_forall fun ζ hζ => sub_ne_zero.mpr (Ne.symm hζ)
  refine ((tendsto_sub_const_cobounded I).comp
    ((tendsto_mul_left_cobounded (mul_ne_zero two_ne_zero I_ne_zero)).comp
      (tendsto_inv₀_nhdsNE_zero.comp hzero))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ)
  dsimp only [Function.comp_def]
  field_simp
  ring

/-- The pre-Schwarzian of the inverse Cayley transform is `2 / (1 - ζ)` (at its pole `ζ = 1` both
sides are `0` by convention). -/
theorem logDeriv_deriv_I_mul_one_add_div_one_sub {ζ : ℂ} :
    logDeriv (deriv fun ξ : ℂ => I * (1 + ξ) / (1 - ξ)) ζ = 2 / (1 - ζ) := by
  rcases eq_or_ne ζ 1 with rfl | hζ
  · -- at the pole the map is not differentiable, so its derivative is `0` by convention
    have hnd : ¬ DifferentiableAt ℂ (fun ξ : ℂ => I * (1 + ξ) / (1 - ξ)) 1 := fun hd ↦
      not_continuousAt_of_tendsto tendsto_I_mul_one_add_div_one_sub_nhdsNE_one
        nhdsWithin_le_nhds (disjoint_nhds_cobounded _) hd.continuousAt
    simp [logDeriv_apply, deriv_zero_of_not_differentiableAt hnd]
  have heq : (deriv fun ξ : ℂ => I * (1 + ξ) / (1 - ξ)) =ᶠ[𝓝 ζ]
      fun ξ => 2 * I / (1 - ξ) ^ 2 :=
    eventuallyEq_of_mem (isOpen_ne.mem_nhds hζ) fun _ hξ =>
      (hasDerivAt_I_mul_one_add_div_one_sub hξ).deriv
  have hfun : (fun ξ : ℂ => 2 * I / (1 - ξ) ^ 2) =
      (fun ξ : ℂ => 2 * I * (1 - ξ) ^ (-2 : ℤ)) := by
    funext ξ
    simp [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  rw [(logDeriv_congr_nhds heq).eq_of_nhds, hfun,
    logDeriv_const_mul ζ (2 * I) (mul_ne_zero two_ne_zero I_ne_zero),
    logDeriv_fun_zpow (by fun_prop : DifferentiableAt ℂ (fun ξ : ℂ => 1 - ξ) ζ) (-2),
    logDeriv_apply, deriv_const_sub_id 1]
  ring

/-- The Cayley transform tends to `1` at infinity: the point `1` it omits from the closed disc is
the image of `∞`. -/
theorem tendsto_sub_I_div_add_I_cobounded :
    Tendsto (fun z : ℂ => (z - I) / (z + I)) (cobounded ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ => (z + I)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_add_const_cobounded I)
  have hlim : Tendsto (fun z : ℂ => 1 - 2 * I * (z + I)⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (2 * I))
  refine hlim.congr' ?_
  filter_upwards [(tendsto_add_const_cobounded I).eventually
    (eventually_ne_cobounded (0 : ℂ))] with z (hz : z + I ≠ 0)
  field_simp
  ring

/-- The inverse Cayley transform tends to infinity within the upper half-plane as the disc
variable tends to the omitted boundary point `1`. -/
theorem tendsto_I_mul_one_add_div_one_sub_nhdsWithin_one :
    Tendsto (fun ζ : ℂ => I * (1 + ζ) / (1 - ζ)) (𝓝[ball 0 1] 1)
      (cobounded ℂ ⊓ 𝓟 UpperHalfPlane.upperHalfPlaneSet) :=
  tendsto_inf.mpr ⟨tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.mono_left
      (nhdsWithin_mono _ fun _ hζ => ne_of_mem_of_not_mem hζ (by simp)),
    tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun _ hζ =>
      bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ)⟩

/-- The inverse Cayley transform tends to infinity within the closed upper half-plane as the
variable tends to the omitted boundary point `1` within the closed disc. -/
theorem tendsto_I_mul_one_add_div_one_sub_nhdsWithin_closedBall_sdiff_one :
    Tendsto (fun ζ : ℂ => I * (1 + ζ) / (1 - ζ)) (𝓝[closedBall 0 1 \ {1}] 1)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
  tendsto_inf.mpr ⟨tendsto_I_mul_one_add_div_one_sub_nhdsNE_one.mono_left
      (nhdsWithin_mono _ fun _ hζ => hζ.2),
    tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun _ hζ =>
      bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hζ)⟩

/-- The boundary Cayley map from the real line to the unit circle, sending
`x` to `(x - i) / (x + i)`. -/
noncomputable def boundaryCayley (x : ℝ) : Circle :=
  ⟨((x : ℂ) - I) / ((x : ℂ) + I), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div]
    have hnorm : ‖(x : ℂ) - I‖ = ‖(x : ℂ) + I‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq]
      simp [normSq_apply]
    rw [hnorm]
    apply div_self
    rw [norm_ne_zero_iff]
    intro h
    have := congrArg im h
    norm_num at this⟩

/-- The boundary Cayley map as a complex-valued formula. -/
@[simp]
theorem coe_boundaryCayley (x : ℝ) :
    (boundaryCayley x : ℂ) = ((x : ℂ) - I) / ((x : ℂ) + I) :=
  by rw [boundaryCayley]

/-- The boundary Cayley map never takes the omitted value `1`. -/
@[simp]
theorem boundaryCayley_ne_one (x : ℝ) : boundaryCayley x ≠ 1 := by
  intro h
  have h' := congrArg ((↑) : Circle → ℂ) h
  simp only [coe_boundaryCayley, Circle.coe_one] at h'
  have hden : (x : ℂ) + I ≠ 0 := by
    intro hzero
    have := congrArg im hzero
    simp at this
  rw [div_eq_one_iff_eq hden] at h'
  have := congrArg im h'
  norm_num at this

open scoped Real in
/-- The **Cayley angle** `θ = π + 2 arctan x ∈ (0, 2π)` of `x ∈ ℝ`: the boundary point
`(x - i) / (x + i)` of the Cayley transform is `e^{iθ}` (`TauCeti.exp_cayleyAngle_mul_I`). -/
noncomputable def cayleyAngle (x : ℝ) : ℝ := π + 2 * Real.arctan x

open scoped Real in
/-- The defining formula of `TauCeti.cayleyAngle`. -/
theorem cayleyAngle_def (x : ℝ) : cayleyAngle x = π + 2 * Real.arctan x := (rfl)

/-- The point `e^{iθ}` of the circle at the Cayley angle `θ = π + 2 arctan x` is the boundary
Cayley point `TauCeti.boundaryCayley x = (x - i) / (x + i)`. -/
@[simp]
theorem exp_cayleyAngle (x : ℝ) : Circle.exp (cayleyAngle x) = boundaryCayley x := by
  have hxI : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hxI' : 1 - (x : ℂ) * I ≠ 0 := by
    rw [show 1 - (x : ℂ) * I = -I * ((x : ℂ) + I) by linear_combination I_sq]
    exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) hxI
  ext1
  rw [Circle.coe_exp, coe_boundaryCayley, cayleyAngle_def, ofReal_add, add_mul, exp_add,
    exp_pi_mul_I, ← one_add_mul_I_div_one_sub_mul_I_eq_exp]
  field_simp
  linear_combination -2 * (x : ℂ) * I_sq

/-- The boundary point `(x - i) / (x + i)` of the Cayley transform is `e^{iθ}` for the Cayley angle
`θ = π + 2 arctan x`. -/
@[simp]
theorem exp_cayleyAngle_mul_I (x : ℝ) :
    exp (cayleyAngle x * I) = ((x : ℂ) - I) / ((x : ℂ) + I) := by
  rw [← Circle.coe_exp, exp_cayleyAngle, coe_boundaryCayley]

/-- **The chordal distance in Cayley angles**: the points `e^{iθ}` and `e^{iψ}` of the circle at the
Cayley angles `θ` of `x` and `ψ` of `y` satisfy
`|e^{iθ} - e^{iψ}|² = 4 (x - y)² / ((1 + x²) (1 + y²))`. -/
theorem norm_exp_cayleyAngle_mul_I_sub_sq (x y : ℝ) :
    ‖exp (cayleyAngle x * I) - exp (cayleyAngle y * I)‖ ^ 2 =
      4 * (x - y) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  have hx : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hy : (y : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [exp_cayleyAngle_mul_I, exp_cayleyAngle_mul_I, sub_I_div_add_I_sub_sub_I_div_add_I hx hy,
    ← ofReal_sub]
  simp only [norm_div, norm_mul, norm_ofNat, norm_I, norm_real, Real.norm_eq_abs, div_pow, mul_pow,
    sq_abs, norm_ofReal_add_I_sq]
  norm_num

/-- The derivative of the Cayley angle `π + 2 arctan x` is `2 / (1 + x ^ 2)`. -/
theorem hasDerivAt_cayleyAngle (x : ℝ) : HasDerivAt cayleyAngle (2 * (1 + x ^ 2)⁻¹) x := by
  unfold cayleyAngle
  simpa [one_div] using ((Real.hasDerivAt_arctan x).const_mul 2).const_add Real.pi

/-- The Cayley angle is injective. -/
theorem cayleyAngle_injective : Function.Injective cayleyAngle := fun x y h ↦ by
  rw [cayleyAngle_def, cayleyAngle_def] at h
  exact Real.arctan_injective (by linarith)

open scoped Real in
/-- The Cayley angle takes exactly the values in `(0, 2π)`. -/
theorem range_cayleyAngle : range cayleyAngle = Ioo 0 (2 * π) := by
  have h : cayleyAngle = (π + ·) ∘ (2 * ·) ∘ Real.arctan := funext cayleyAngle_def
  rw [h, range_comp, range_comp, Real.range_arctan, image_mul_left_Ioo two_pos,
    image_const_add_Ioo]
  congr 1 <;> ring

/-- The inverse Cayley transform of a point `r ζ` on the radius of the disc through the boundary
point `ζ = (x - i) / (x + i)`, in closed form. -/
theorem I_mul_one_add_div_one_sub_ofReal_mul_sub_I_div_add_I (x r : ℝ) :
    I * (1 + r * (((x : ℂ) - I) / ((x : ℂ) + I))) / (1 - r * (((x : ℂ) - I) / ((x : ℂ) + I))) =
      ((1 + r) * x * I - (1 - r) : ℂ) / ((1 - r) * x + (1 + r) * I) := by
  have hxI : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [← mul_div_mul_right _ _ hxI]
  congr 1
  · field_simp
    linear_combination (1 - (r : ℂ)) * I_sq
  · field_simp
    ring

/-- Along the radius `r ↦ r ζ` of the disc through `ζ = (x - i) / (x + i)`, the inverse Cayley
transform `z = i (1 + r ζ) / (1 - r ζ)` satisfies `Re z = x - x (1 - r) / (1 + r) Im z`. -/
theorem re_I_mul_one_add_div_one_sub_ofReal_mul_sub_I_div_add_I (x : ℝ) {r : ℝ} (hr : r ≠ -1) :
    (I * (1 + r * (((x : ℂ) - I) / ((x : ℂ) + I))) /
        (1 - r * (((x : ℂ) - I) / ((x : ℂ) + I)))).re =
      x - x * ((1 - r) / (1 + r)) * (I * (1 + r * (((x : ℂ) - I) / ((x : ℂ) + I))) /
        (1 - r * (((x : ℂ) - I) / ((x : ℂ) + I)))).im := by
  have hr' : 1 + r ≠ 0 := fun h => hr (by linarith)
  have hN : normSq ((1 - r) * x + (1 + r) * I) = (1 - r) ^ 2 * x ^ 2 + (1 + r) ^ 2 := by
    simp only [normSq_apply, add_re, mul_re, mul_im, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
      one_re, one_im, I_re, I_im]
    ring
  rw [I_mul_one_add_div_one_sub_ofReal_mul_sub_I_div_add_I, div_re, div_im, hN]
  simp only [sub_re, add_re, mul_re, mul_im, add_im, sub_im, ofReal_re, ofReal_im, one_re,
    one_im, I_re, I_im]
  field_simp
  ring


/-- Under the inverse Cayley transform `c`, the simple fraction `c' / (c - x)` at a real point `x`
splits into the simple fraction at its Cayley image and one at `1`. -/
theorem cayley_simple_fraction {ζ : ℂ} (x : ℝ) (hζ1 : ζ ≠ 1)
    (hζx : ζ ≠ ((x : ℂ) - I) / ((x : ℂ) + I)) :
    1 / (I * (1 + ζ) / (1 - ζ) - x) * (2 * I / (1 - ζ) ^ 2) =
      1 / (ζ - ((x : ℂ) - I) / ((x : ℂ) + I)) + 1 / (1 - ζ) := by
  have h1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hxI : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hD : I * (1 + ζ) - x * (1 - ζ) ≠ 0 := by
    intro h
    apply hζx
    rw [eq_div_iff hxI]
    linear_combination h
  have hc : I * (1 + ζ) / (1 - ζ) - x = (I * (1 + ζ) - x * (1 - ζ)) / (1 - ζ) := by
    field_simp
  have hw : ζ - ((x : ℂ) - I) / ((x : ℂ) + I) = (I * (1 + ζ) - x * (1 - ζ)) / ((x : ℂ) + I) := by
    field_simp
    ring
  rw [hc, hw]
  field_simp
  ring

/-! ### Cayley transforms of the closed unit disc centred at a boundary point -/

/-- The imaginary part of `i (ζ - z) / (ζ + z)` is `(‖ζ‖² - ‖z‖²) / ‖ζ + z‖²`. -/
theorem im_I_mul_sub_div_add (ζ z : ℂ) :
    (I * (ζ - z) / (ζ + z)).im = (normSq ζ - normSq z) / normSq (ζ + z) := by
  rw [div_im, ← sub_div, normSq_apply, normSq_apply, normSq_apply]
  congr 1
  simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, add_re, add_im]
  ring

/-- The map `z ↦ i (ζ - z) / (ζ + z)` sends the closed disc of radius `‖ζ‖` into the closed upper
half-plane. -/
theorem im_I_mul_sub_div_add_nonneg {ζ z : ℂ} (hz : ‖z‖ ≤ ‖ζ‖) :
    0 ≤ (I * (ζ - z) / (ζ + z)).im := by
  rw [im_I_mul_sub_div_add, normSq_eq_norm_sq, normSq_eq_norm_sq]
  exact div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hz 2)) (normSq_nonneg _)

/-- For `‖z‖ < ‖ζ‖` the quotient `(z - ζ) / (z + ζ)` lies in the open left half-plane; for `ζ = 1`
this is the Cayley transform of the open unit disc. -/
theorem re_sub_div_add_neg {ζ z : ℂ} (hz : ‖z‖ < ‖ζ‖) : ((z - ζ) / (z + ζ)).re < 0 := by
  have h0 : ζ + z ≠ 0 := fun h0 ↦ by simp [eq_neg_of_add_eq_zero_right h0] at hz
  have h : (I * (ζ - z) / (ζ + z)).im = -((z - ζ) / (z + ζ)).re := by
    rw [mul_div_assoc, I_mul_im, ← neg_sub z ζ, neg_div, neg_re, add_comm ζ z]
  rw [← neg_pos, ← h, im_I_mul_sub_div_add]
  simp only [normSq_eq_norm_sq]
  exact div_pos (sub_pos.2 (by gcongr)) (pow_pos (norm_pos_iff.2 h0) 2)

/-- For `‖ζ‖ ≤ 1`, the map `w ↦ ζ (i - w) / (w + i)` sends the closed upper half-plane into the
closed unit disc. -/
theorem norm_mul_I_sub_div_add_I_le_one {ζ w : ℂ} (hζ : ‖ζ‖ ≤ 1) (hw : 0 ≤ w.im) :
    ‖ζ * (I - w) / (w + I)‖ ≤ 1 := by
  rw [mul_div_assoc, norm_mul, norm_div, norm_sub_rev]
  exact (mul_le_of_le_one_left (by positivity) hζ).trans
    ((norm_sub_I_div_norm_add_I_le_one_iff (add_I_ne_zero_of_im_nonneg hw)).2 hw)

/-- For `ζ ≠ 0`, the map `w ↦ ζ (i - w) / (w + i)` never takes the value `-ζ`. -/
theorem mul_I_sub_div_add_I_ne_neg {ζ : ℂ} (hζ : ζ ≠ 0) (w : ℂ) : ζ * (I - w) / (w + I) ≠ -ζ := by
  intro h
  rcases eq_or_ne (w + I) 0 with hw | hw
  · rw [hw, div_zero, eq_comm, neg_eq_zero] at h
    exact hζ h
  · rw [div_eq_iff hw] at h
    have : ζ * (2 * I) = 0 := by linear_combination h
    simp [hζ, I_ne_zero] at this

/-- The map `w ↦ ζ (i - w) / (w + i)` inverts `z ↦ i (ζ - z) / (ζ + z)` away from `-ζ`. -/
theorem mul_I_sub_I_mul_sub_div_add_div_add_I {ζ z : ℂ} (hζ : ζ ≠ 0) (hz : ζ + z ≠ 0) :
    ζ * (I - I * (ζ - z) / (ζ + z)) / (I * (ζ - z) / (ζ + z) + I) = z := by
  have h2 : I * (ζ - z) / (ζ + z) + I = 2 * I * ζ / (ζ + z) := by
    field_simp
    ring
  rw [h2, div_eq_iff (by simp [hζ, hz, I_ne_zero])]
  field_simp
  ring

/-- The map `z ↦ i (ζ - z) / (ζ + z)` inverts `w ↦ ζ (i - w) / (w + i)` away from `-i`. -/
theorem I_mul_sub_mul_I_sub_div_add_I_div_add {ζ w : ℂ} (hζ : ζ ≠ 0) (hw : w + I ≠ 0) :
    I * (ζ - ζ * (I - w) / (w + I)) / (ζ + ζ * (I - w) / (w + I)) = w := by
  have h2 : ζ + ζ * (I - w) / (w + I) = 2 * I * ζ / (w + I) := by
    field_simp
    ring
  rw [h2, div_eq_iff (by simp [hζ, hw, I_ne_zero])]
  field_simp
  ring

/-- The map `z ↦ i (ζ - z) / (ζ + z)` is analytic away from its pole `-ζ`. -/
theorem contDiffAt_I_mul_sub_div_add {n : ℕ∞ω} (ζ : ℂ) {z : ℂ} (hz : ζ + z ≠ 0) :
    ContDiffAt ℂ n (fun z : ℂ ↦ I * (ζ - z) / (ζ + z)) z :=
  (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
    (contDiffAt_const.add contDiffAt_id) hz

/-- The derivative of the rotated inverse Cayley transform away from its pole. -/
theorem hasDerivAt_mul_I_sub_div_add_I (ζ : ℂ) {w : ℂ} (hw : w + I ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ ζ * (I - z) / (z + I)) (-2 * ζ * I / (w + I) ^ 2) w := by
  refine ((((hasDerivAt_id w).const_sub I).const_mul ζ).div
    ((hasDerivAt_id w).add_const I) hw).congr_deriv ?_
  simp only [id]
  ring

/-- The map `w ↦ ζ (i - w) / (w + i)` is analytic away from its pole `-i`. -/
theorem contDiffAt_mul_I_sub_div_add_I {n : ℕ∞ω} (ζ : ℂ) {w : ℂ} (hw : w + I ≠ 0) :
    ContDiffAt ℂ n (fun w : ℂ ↦ ζ * (I - w) / (w + I)) w :=
  (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
    (contDiffAt_id.add contDiffAt_const) hw

/-- The map `w ↦ ζ (i - w) / (w + i)` is analytic on the complement of its pole `-i`. -/
theorem contDiffOn_mul_I_sub_div_add_I {n : ℕ∞ω} (ζ : ℂ) :
    ContDiffOn ℂ n (fun w : ℂ ↦ ζ * (I - w) / (w + I)) {w | w + I ≠ 0} := fun _ hw ↦
  (contDiffAt_mul_I_sub_div_add_I ζ hw).contDiffWithinAt

/-- For `ζ ≠ 0`, the real Jacobian of `w ↦ ζ (i - w) / (w + i)` does not vanish away from its
pole `-i`. -/
theorem det_fderiv_mul_I_sub_div_add_I_ne_zero {ζ w : ℂ} (hζ : ζ ≠ 0) (hw : w + I ≠ 0) :
    (fderiv ℝ (fun w : ℂ ↦ ζ * (I - w) / (w + I)) w).det ≠ 0 := by
  have h := hasDerivAt_mul_I_sub_div_add_I ζ hw
  rw [h.differentiableAt.det_complexToReal_fderiv, h.deriv]
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by simp [hζ, hw, I_ne_zero]))

end TauCeti


open MeasureTheory
open scoped ComplexOrder

namespace Complex

/-- The real inverse Cayley coordinate, with value zero at its singular point `1`. -/
noncomputable def inverseCayleyCoord (w : ℂ) : ℝ := (I * (1 + w) / (1 - w)).re

/-- Formula for the real inverse Cayley coordinate. -/
theorem inverseCayleyCoord_def (w : ℂ) :
    inverseCayleyCoord w = (I * (1 + w) / (1 - w)).re := (rfl)

/-- The inverse Cayley coordinate is measurable. -/
@[fun_prop] theorem measurable_inverseCayleyCoord : Measurable inverseCayleyCoord := by
  unfold inverseCayleyCoord
  fun_prop

/-- The inverse Cayley coordinate has value zero at `1`. -/
@[simp] theorem inverseCayleyCoord_one : inverseCayleyCoord 1 = 0 := by
  simp [inverseCayleyCoord]

/-- Applying the inverse coordinate to a complex Cayley parameter recovers its real part. -/
@[simp] theorem inverseCayleyCoord_cayley (z : ℂ) :
    inverseCayleyCoord ((z - I) / (z + I)) = z.re := by
  by_cases hz : z + I = 0
  · rw [eq_neg_of_add_eq_zero_left hz]
    simp [inverseCayleyCoord]
  · rw [inverseCayleyCoord_def, TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hz]

/-- The Cayley transform recovers every unit-circle point other than `1`. -/
theorem cayley_inverseCayleyCoord {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    ((inverseCayleyCoord w : ℂ) - I) / ((inverseCayleyCoord w : ℂ) + I) = w := by
  -- Expose `surjOn`'s target set so the pair elaborates as set-difference membership:
  -- closed-ball membership is `‖w‖ ≤ 1`, and exclusion from `{1}` reduces to `w ≠ 1`.
  obtain ⟨z, hz, hzw⟩ := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.surjOn
    (show w ∈ Metric.closedBall 0 1 \ {1} from
      ⟨mem_closedBall_zero_iff.mpr hw.le, h1⟩)
  dsimp only at hzw
  have him : z.im = 0 := by
    have hnot : ¬ 0 < z.im := by
      intro hpos
      have hlt := (TauCeti.norm_sub_I_div_add_I_lt_one_iff
        (TauCeti.add_I_ne_zero_of_im_nonneg hz)).mpr hpos
      rw [hzw, hw] at hlt
      exact (lt_irrefl 1) hlt
    exact le_antisymm (not_lt.mp hnot) hz
  have hreal : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  rw [← hzw, inverseCayleyCoord_cayley, hreal]

/-- On the unit circle the inverse Cayley coordinate is real:
`inverseCayleyCoord w = i (1 + w) / (1 - w)`. -/
theorem ofReal_inverseCayleyCoord {w : ℂ} (hw : ‖w‖ = 1) :
    (inverseCayleyCoord w : ℂ) = I * (1 + w) / (1 - w) := by
  have him : (I * (1 + w) / (1 - w)).im = 0 := by
    simpa [normSq_eq_norm_sq, hw, sub_eq_add_neg] using TauCeti.im_I_mul_sub_div_add 1 (-w)
  exact Complex.ext (by simp [inverseCayleyCoord_def]) (by simp [him])

/-- On the unit circle the inverse Cayley coordinate is `w ↦ -Im w / (1 - Re w)`. -/
theorem inverseCayleyCoord_eq_neg_im_div {w : ℂ} (hw : ‖w‖ = 1) :
    inverseCayleyCoord w = -w.im / (1 - w.re) := by
  have hre : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := normSq_eq_norm_sq w
    rw [hw, normSq_apply] at this
    nlinarith
  rw [inverseCayleyCoord_def]
  simp only [div_re, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
    normSq_apply]
  by_cases h1 : 1 - w.re = 0
  · have : w.im = 0 := by nlinarith
    simp [this, show w.re = 1 by linarith]
  · field_simp
    linear_combination w.im * hre

end Complex

namespace TauCeti

open scoped ComplexConjugate

/-- The Cayley map centred at `z` on the real axis is the usual Cayley map after translation
and dilation. -/
theorem sub_div_sub_conj_eq_cayley {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ((x : ℂ) - z) / ((x : ℂ) - conj z) =
      ((((x - z.re) / z.im : ℝ) : ℂ) - I) /
        ((((x - z.re) / z.im : ℝ) : ℂ) + I) := by
  have hz' : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz
  push_cast
  rw [div_sub' hz', div_add' _ _ _ hz', div_div_div_cancel_right₀ hz']
  congr 1 <;> apply Complex.ext <;> simp

/-- The affine inverse Cayley coordinate recovers every real boundary point. -/
@[simp]
theorem affine_inverseCayleyCoord_sub_div_sub_conj {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    z.re + z.im * inverseCayleyCoord (((x : ℂ) - z) / ((x : ℂ) - conj z)) = x := by
  rw [sub_div_sub_conj_eq_cayley hz, inverseCayleyCoord_cayley]
  simp only [ofReal_re]
  field_simp
  ring

/-- On the unit circle away from `1`, the affine inverse Cayley coordinate vanishes exactly
at the Cayley image of zero for the map centred at `z`. -/
theorem affine_inverseCayleyCoord_eq_zero_iff {z w : ℂ} (hz : z.im ≠ 0)
    (hw : ‖w‖ = 1) (hw₁ : w ≠ 1) :
    z.re + z.im * inverseCayleyCoord w = 0 ↔
      w = z / conj z := by
  have hzero := sub_div_sub_conj_eq_cayley hz 0
  simp only [ofReal_zero, zero_sub, neg_div_neg_eq] at hzero
  rw [hzero]
  constructor
  · intro h
    have he : inverseCayleyCoord w = -z.re / z.im := by
      apply (eq_div_iff hz).2
      nlinarith
    rw [← he]
    exact (cayley_inverseCayleyCoord hw hw₁).symm
  · intro h
    rw [h, inverseCayleyCoord_cayley]
    simp only [ofReal_re]
    field_simp
    ring

end TauCeti
