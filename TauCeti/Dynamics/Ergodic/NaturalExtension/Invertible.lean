/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.NaturalExtension.HistoryLaw

/-!
# The natural extension of an invertible system

For a measurable equivalence `e : X ≃ᵐ X`, every compatible backward history is determined by its
present: `x (k + 1) = e⁻¹ (x k)`. Hence `x ↦ (e⁻ᵏ x)_k` is a measurable equivalence
`TauCeti.naturalExtensionOfEquiv e : X ≃ᵐ NaturalExtensionSpace e` with inverse the present
projection, and it conjugates `e` to the forward shift of histories
(`TauCeti.naturalExtensionForward_naturalExtensionOfEquiv`). If `e` preserves a probability `μ`
on a standard Borel space, it carries `μ` to the history law
(`TauCeti.measurePreserving_naturalExtensionOfEquiv`), since its inverse, the present projection,
carries the history law to `μ`.

## Main definitions

* `TauCeti.naturalExtensionOfEquiv e`: the history `(e⁻ᵏ x)_k` of a point.

## Main results

* `TauCeti.naturalExtensionCoordinate_eq_symm_iterate`: every compatible history of `e` is
  determined by its present.
* `TauCeti.naturalExtensionForward_naturalExtensionOfEquiv`: the conjugacy with the forward
  shift.
* `TauCeti.measurePreserving_naturalExtensionOfEquiv`: the conjugacy preserves the laws.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)

/-- **A history of an invertible system is determined by its present.** For a measurable
equivalence `e`, the coordinates of a compatible history are the backward iterates
`x k = e⁻ᵏ (x 0)`. -/
theorem naturalExtensionCoordinate_eq_symm_iterate (x : NaturalExtensionSpace e) (k : ℕ) :
    naturalExtensionCoordinate k x = e.symm^[k] (naturalExtensionProjection x) := by
  induction k with
  | zero => exact (naturalExtensionProjection_eq_coordinate_zero x).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, ← naturalExtensionCoordinate_succ_apply x k,
      MeasurableEquiv.symm_apply_apply]

/-- **The natural extension of an invertible system.** For a measurable equivalence `e`, the map
`x ↦ (e⁻ᵏ x)_k` is a measurable equivalence onto the compatible histories, with inverse the
present projection: every compatible history of `e` is determined by its present. -/
def naturalExtensionOfEquiv : X ≃ᵐ NaturalExtensionSpace e where
  toFun x := ⟨fun k ↦ e.symm^[k] x, mem_naturalExtensionHistories.2 fun k ↦ by
    rw [Function.iterate_succ_apply', MeasurableEquiv.apply_symm_apply]⟩
  invFun := naturalExtensionProjection
  left_inv x := by simp [naturalExtensionProjection_eq_coordinate_zero]
  right_inv x := by
    ext k
    rw [naturalExtensionCoordinate_mk, naturalExtensionCoordinate_eq_symm_iterate e x k]
  measurable_toFun :=
    (measurable_pi_iff.2 fun k ↦ e.symm.measurable.iterate k).subtype_mk
  measurable_invFun := measurable_naturalExtensionProjection

/-- The coordinates of the history of `x` are the backward iterates of `x`. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionOfEquiv (x : X) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionOfEquiv e x) = e.symm^[k] x :=
  naturalExtensionCoordinate_mk k _ _

/-- The inverse of the history map is the present projection. -/
@[simp]
theorem naturalExtensionOfEquiv_symm_apply (x : NaturalExtensionSpace e) :
    (naturalExtensionOfEquiv e).symm x = naturalExtensionProjection x :=
  (rfl)

/-- The inverse of the history map is the present projection, as functions. -/
@[simp]
theorem coe_naturalExtensionOfEquiv_symm :
    ⇑(naturalExtensionOfEquiv e).symm = naturalExtensionProjection :=
  funext (naturalExtensionOfEquiv_symm_apply e)

/-- The history map conjugates `e` to the forward shift of histories. -/
@[simp]
theorem naturalExtensionForward_naturalExtensionOfEquiv (x : X) :
    naturalExtensionForward (naturalExtensionOfEquiv e x) = naturalExtensionOfEquiv e (e x) := by
  ext k
  cases k <;> simp [Function.iterate_succ_apply]

/-- The history map conjugates `e⁻¹` to the backward shift of histories. -/
@[simp]
theorem naturalExtensionBackward_naturalExtensionOfEquiv (x : X) :
    naturalExtensionBackward (naturalExtensionOfEquiv e x) =
      naturalExtensionOfEquiv e (e.symm x) := by
  rw [← naturalExtensionBackward_forward (naturalExtensionOfEquiv e (e.symm x)),
    naturalExtensionForward_naturalExtensionOfEquiv, MeasurableEquiv.apply_symm_apply]

/-- **Check.** If `e` preserves a probability `μ` on a standard Borel space, the history map
`x ↦ (e⁻ᵏ x)_k` carries `μ` to the history law of the natural extension. -/
theorem measurePreserving_naturalExtensionOfEquiv [StandardBorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving e μ μ) :
    MeasurePreserving (naturalExtensionOfEquiv e) μ (naturalExtensionHistoryLaw hT) := by
  have h :
      MeasurePreserving (naturalExtensionOfEquiv e).symm (naturalExtensionHistoryLaw hT) μ := by
    rw [coe_naturalExtensionOfEquiv_symm]
    exact measurePreserving_naturalExtensionProjection hT
  simpa only [MeasurableEquiv.symm_symm] using MeasurePreserving.symm _ h

end TauCeti
