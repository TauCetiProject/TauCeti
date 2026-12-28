/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The radial Liouville form along affine lines

Along the path `t ↦ p + t • v`, the radial form evaluates on the velocity to the constant
`ω p v / 2`. Thus its restriction is exact, but a primitive can be locally constant outside
a compact set only if the position and direction pair to zero. In the standard plane the
line at height one has primitive `x ↦ -x / 2`.
-/

public section

open Filter Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- The radial form evaluated on the velocity of an affine line is constant. -/
theorem radialPrimitive_apply_line (p v : V) (t : ℝ) :
    ω.radialPrimitive.val (p + t • v) ![v] = 2⁻¹ * ω p v := by
  refine (ω.radialPrimitive_apply (p + t • v) v).trans ?_
  apply congrArg (2⁻¹ * ·)
  simp

/-- A primitive of the radial form along an affine line, normalized at parameter zero. -/
theorem hasDerivAt_two_inv_mul_apply_mul_line (p v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2⁻¹ * ω p v * s) (ω.radialPrimitive.val (p + t • v) ![v]) t := by
  rw [radialPrimitive_apply_line]
  exact hasDerivAt_const_mul _

/-- A primitive along an affine line is locally constant at infinity exactly when the
symplectic pairing of the base point and the velocity vanishes. -/
theorem eventually_eventuallyEq_const_iff_of_hasDerivAt_radialPrimitive_line (p v : V) {F : ℝ → ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F (ω.radialPrimitive.val (p + t • v) ![v]) t) :
    (∀ᶠ t in cocompact ℝ, F =ᶠ[𝓝 t] fun _ ↦ F t) ↔ ω p v = 0 := by
  simp only [radialPrimitive_apply_line] at hF
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists
    have he := ht.deriv_eq
    simpa [(hF t).deriv] using he
  · intro h
    have hz : ∀ t, deriv F t = 0 := fun t ↦ (hF t).deriv.trans (mul_eq_zero_of_right _ h)
    exact Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦
      is_const_of_deriv_eq_zero (fun x ↦ (hF x).differentiableAt) hz s t

/-- At height one the radial form takes value `-1/2` on the horizontal unit vector. -/
theorem radialPrimitive_stdSymplecticForm_apply_horizontal_one (x : ℝ) :
    stdSymplecticForm.radialPrimitive.val (x, (1 : ℝ)) ![(1, 0)] = -2⁻¹ :=
  (stdSymplecticForm.radialPrimitive_apply (x, (1 : ℝ)) (1, 0)).trans (by simp)

/-- On the horizontal line at height one, the radial form has primitive `-x / 2`. -/
theorem hasDerivAt_neg_div_two_radialPrimitive_stdSymplecticForm (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -s / 2)
      (stdSymplecticForm.radialPrimitive.val (x, (1 : ℝ)) ![(1, 0)]) x := by
  rw [radialPrimitive_stdSymplecticForm_apply_horizontal_one]
  simpa [div_eq_mul_inv] using (hasDerivAt_neg' x).div_const 2

/-- No primitive on the horizontal line at height one is locally constant at infinity. -/
theorem not_eventually_eventuallyEq_const_of_hasDerivAt_radialPrimitive_stdSymplecticForm
    {F : ℝ → ℝ} (hF : ∀ x : ℝ, HasDerivAt F
      (stdSymplecticForm.radialPrimitive.val (x, (1 : ℝ)) ![(1, 0)]) x) :
    ¬ (∀ᶠ x in cocompact ℝ, F =ᶠ[𝓝 x] fun _ ↦ F x) := by
  refine (eventually_eventuallyEq_const_iff_of_hasDerivAt_radialPrimitive_line
    stdSymplecticForm ((0 : ℝ), (1 : ℝ)) (1, 0) (F := F) fun x ↦ ?_).not.mpr (by simp)
  rw [radialPrimitive_apply_line]
  have h := hF x
  rw [radialPrimitive_stdSymplecticForm_apply_horizontal_one] at h
  simpa using h

end TauCeti.SymplecticForm
