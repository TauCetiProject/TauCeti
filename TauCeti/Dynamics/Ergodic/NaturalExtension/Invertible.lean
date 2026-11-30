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
(`TauCeti.measurePreserving_naturalExtensionOfEquiv`), by the uniqueness of a backward-invariant
law with present marginal `μ`.

## Main definitions

* `TauCeti.naturalExtensionOfEquiv e`: the history `(e⁻ᵏ x)_k` of a point.

## Main results

* `TauCeti.naturalExtensionSpace_ext`: histories are determined by their coordinates.
* `TauCeti.naturalExtensionForward_naturalExtensionOfEquiv`: the conjugacy with the forward
  shift.
* `TauCeti.measurePreserving_naturalExtensionOfEquiv`: the conjugacy preserves the laws.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)

/-- The backward history `(e⁻ᵏ x)_k` of a point under a measurable equivalence. -/
def naturalExtensionOfEquivFun (x : X) : NaturalExtensionSpace e :=
  ⟨fun k ↦ e.symm^[k] x, mem_naturalExtensionHistories.2 fun k ↦ by
    rw [Function.iterate_succ_apply', MeasurableEquiv.apply_symm_apply]⟩

/-- The coordinates of the history of `x` are the backward iterates of `x`. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionOfEquivFun (x : X) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionOfEquivFun e x) = e.symm^[k] x :=
  naturalExtensionCoordinate_mk k _ _

/-- Every compatible history of a measurable equivalence is determined by its present. -/
theorem naturalExtensionOfEquivFun_projection (x : NaturalExtensionSpace e) :
    naturalExtensionOfEquivFun e (naturalExtensionProjection x) = x := by
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [← naturalExtensionCoordinate_eq_eval, ← naturalExtensionCoordinate_eq_eval,
    naturalExtensionCoordinate_naturalExtensionOfEquivFun]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← naturalExtensionCoordinate_succ_apply x k,
      MeasurableEquiv.symm_apply_apply]

/-- **The natural extension of an invertible system.** For a measurable equivalence `e`, the map
`x ↦ (e⁻ᵏ x)_k` is a measurable equivalence onto the compatible histories, with inverse the
present projection. -/
def naturalExtensionOfEquiv : X ≃ᵐ NaturalExtensionSpace e where
  toFun := naturalExtensionOfEquivFun e
  invFun := naturalExtensionProjection
  left_inv x := by simp
  right_inv := naturalExtensionOfEquivFun_projection e
  measurable_toFun :=
    (measurable_pi_iff.2 fun k ↦ e.symm.measurable.iterate k).subtype_mk
  measurable_invFun := measurable_naturalExtensionProjection

/-- The coordinates of the history of `x` are the backward iterates of `x`. -/
@[simp]
theorem naturalExtensionCoordinate_naturalExtensionOfEquiv (x : X) (k : ℕ) :
    naturalExtensionCoordinate k (naturalExtensionOfEquiv e x) = e.symm^[k] x :=
  naturalExtensionCoordinate_naturalExtensionOfEquivFun e x k

/-- The inverse of the history map is the present projection. -/
@[simp]
theorem naturalExtensionOfEquiv_symm_apply (x : NaturalExtensionSpace e) :
    (naturalExtensionOfEquiv e).symm x = naturalExtensionProjection x :=
  (rfl)

/-- Two histories are equal when their coordinates are. -/
theorem naturalExtensionSpace_ext {T : X → X} {x y : NaturalExtensionSpace T}
    (h : ∀ k, naturalExtensionCoordinate k x = naturalExtensionCoordinate k y) : x = y :=
  Subtype.ext (funext fun k ↦ by simpa only [naturalExtensionCoordinate_eq_eval] using h k)

/-- The history map conjugates `e` to the forward shift of histories. -/
theorem naturalExtensionForward_naturalExtensionOfEquiv (x : X) :
    naturalExtensionForward (naturalExtensionOfEquiv e x) = naturalExtensionOfEquiv e (e x) := by
  refine naturalExtensionSpace_ext fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [naturalExtensionCoordinate_succ_forward, naturalExtensionCoordinate_naturalExtensionOfEquiv,
      naturalExtensionCoordinate_naturalExtensionOfEquiv, Function.iterate_succ_apply,
      MeasurableEquiv.symm_apply_apply]

/-- The history map conjugates `e⁻¹` to the backward shift of histories. -/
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
  have hφ := (naturalExtensionOfEquiv e).measurable
  refine ⟨hφ, eq_naturalExtensionHistoryLaw_of_backward hT ?_ ?_⟩
  · refine ⟨measurable_naturalExtensionBackward, ?_⟩
    rw [Measure.map_map measurable_naturalExtensionBackward hφ]
    have : naturalExtensionBackward ∘ naturalExtensionOfEquiv e =
        naturalExtensionOfEquiv e ∘ e.symm :=
      funext (naturalExtensionBackward_naturalExtensionOfEquiv e)
    rw [this, ← Measure.map_map hφ e.symm.measurable, (hT.symm e).map_eq]
  · refine ⟨measurable_naturalExtensionProjection, ?_⟩
    rw [Measure.map_map measurable_naturalExtensionProjection hφ]
    have : naturalExtensionProjection ∘ naturalExtensionOfEquiv e = id :=
      funext (naturalExtensionOfEquiv e).symm_apply_apply
    rw [this, Measure.map_id]

end TauCeti
