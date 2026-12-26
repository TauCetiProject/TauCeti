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
  have hv : ω.toBilinForm v v = 0 := ω.self_eq_zero v
  change 2⁻¹ * ω.toBilinForm (p + t • v) v = _
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv,
    smul_zero, add_zero]

/-- A primitive of the radial form along an affine line, normalized at parameter zero. -/
theorem hasDerivAt_radialPrimitive_line (p v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2⁻¹ * ω p v * s) (ω.radialPrimitive.val (p + t • v) ![v]) t := by
  rw [radialPrimitive_apply_line]
  simpa using (hasDerivAt_id' t).const_mul (2⁻¹ * ω p v)

/-- A primitive along an affine line is locally constant at infinity exactly when the
symplectic pairing of the base point and the velocity vanishes. -/
theorem eventuallyEq_const_radialPrimitive_line_iff (p v : V) {F : ℝ → ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F (ω.radialPrimitive.val (p + t • v) ![v]) t) :
    (∀ᶠ t in cocompact ℝ, F =ᶠ[𝓝 t] fun _ ↦ F t) ↔ ω p v = 0 := by
  simp only [radialPrimitive_apply_line] at hF
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists
    have he := ht.deriv_eq
    simpa [(hF t).deriv] using he
  · intro h
    change ω.toBilinForm p v = 0 at h
    have hz : ∀ t, deriv F t = 0 := fun t ↦ by rw [(hF t).deriv, h, mul_zero]
    exact Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦
      is_const_of_deriv_eq_zero (fun x ↦ (hF x).differentiableAt) hz s t

/-- On the horizontal line at height one, the radial form has primitive `-x / 2`,
and no primitive is locally constant at infinity. -/
theorem radialPrimitive_horizontal_one :
    (∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ -s / 2)
      (stdSymplecticForm.radialPrimitive.val (x, (1 : ℝ)) ![(1, 0)]) x) ∧
    ∀ F : ℝ → ℝ, (∀ x : ℝ, HasDerivAt F
      (stdSymplecticForm.radialPrimitive.val (x, (1 : ℝ)) ![(1, 0)]) x) →
      ¬ (∀ᶠ x in cocompact ℝ, F =ᶠ[𝓝 x] fun _ ↦ F x) := by
  have line (x : ℝ) : ((0, 1) : ℝ × ℝ) + x • (1, 0) = (x, 1) := by ext <;> simp
  let a := fun q : ℝ × ℝ ↦ stdSymplecticForm.radialPrimitive.val q ![(1, 0)]
  constructor
  · intro x
    change HasDerivAt _ (a (x, 1)) x
    rw [← line x]
    have hx : HasDerivAt (fun s : ℝ ↦
        2⁻¹ * stdSymplecticForm (0, (1 : ℝ)) (1, 0) * s) (a ((0, 1) + x • (1, 0))) x :=
      stdSymplecticForm.hasDerivAt_radialPrimitive_line (0, (1 : ℝ)) (1, 0) x
    simpa [div_eq_mul_inv, mul_comm] using hx
  · intro F hF h
    have hf (x : ℝ) : HasDerivAt F (a ((0, 1) + x • (1, 0))) x := by
      rw [line]
      exact hF x
    have he := (stdSymplecticForm.eventuallyEq_const_radialPrimitive_line_iff
      (0, (1 : ℝ)) (1, 0) hf).mp h
    simp at he

end TauCeti.SymplecticForm
