/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import TauCeti.Algebra.Module.GradedModule.GradedObject.Equivalence
public import TauCeti.Algebra.Category.InternalGradedModule.Shift

/-!
# Shifts under the equivalence with graded objects

Shifting an internally graded module keeps its total module and replaces its degree-`p`
piece by its degree-`p + n` piece. Taking homogeneous pieces intertwines this operation
with Mathlib's shift of graded objects, with translation parameter `1`.

The shift structure is transported through the fully faithful functor taking homogeneous
pieces, using `CategoryTheory.Functor.FullyFaithful.hasShift`. Thus its zero and addition
isomorphisms satisfy the shift coherence laws. The equivalence and its inverse commute
with these shifts, compatibly with the unit and counit of the equivalence.

To use the `CommShift` instances, equip graded objects with the cohomological convention
locally: `letI := CategoryTheory.GradedObject.hasShift (C := ModuleCat R) (1 : ℤ)`.
This avoids selecting a global shift convention for Mathlib's graded objects.
-/

public section

open CategoryTheory

namespace TauCeti.InternalGradedModule

universe u v

variable (R : Type u) [Ring R]

/-- The comparison uses the graded-object shift translating degrees by positive one. -/
local instance : HasShift (GradedObject ℤ (ModuleCat.{v} R)) ℤ :=
  GradedObject.hasShift (1 : ℤ)

/-- Taking homogeneous pieces carries translation to Mathlib's cohomological grading shift.
The comparison is the identity on the underlying element of each homogeneous piece. -/
def toGradedObjectShiftIso (n : ℤ) :
    gradingShiftFunctor R n ⋙ toGradedObjectFunctor R ℤ ≅
      toGradedObjectFunctor R ℤ ⋙ shiftFunctor (GradedObject ℤ (ModuleCat.{v} R)) n :=
  NatIso.ofComponents (fun X ↦ GradedObject.isoMk _ _ fun p ↦
    (LinearEquiv.ofEq _ _ (by simp)).toModuleIso) (by
      intro X Y f
      ext p x
      rfl)

/-- The forward comparison identifies the two equal homogeneous submodules. -/
@[simp] theorem toGradedObjectShiftIso_hom_app (n : ℤ)
    (X : InternalGradedModule.{u, v, 0} R ℤ) (p : ℤ) :
    (toGradedObjectShiftIso R n).hom.app X p =
      ModuleCat.ofHom (LinearEquiv.ofEq _ _ (by simp)).toLinearMap := by
  rfl

/-- The inverse comparison identifies the same homogeneous submodules in the other direction. -/
@[simp] theorem toGradedObjectShiftIso_inv_app (n : ℤ)
    (X : InternalGradedModule.{u, v, 0} R ℤ) (p : ℤ) :
    (toGradedObjectShiftIso R n).inv.app X p =
      ModuleCat.ofHom (LinearEquiv.ofEq _ _ (by simp)).toLinearMap := by
  rfl

/-- The shift on internally integer-graded modules has degree-`p` piece `X^(p+n)`.
Its coherence is inherited from Mathlib's shift through the equivalence. -/
noncomputable instance : HasShift (InternalGradedModule.{u, v, 0} R ℤ) ℤ :=
  (toGradedObjectEquivalence.{u, v, 0} R ℤ).fullyFaithfulFunctor.hasShift
    (gradingShiftFunctor R) (toGradedObjectShiftIso R)

/-- The abstract shift functor is the concrete regrading functor. -/
theorem shiftFunctor_eq_gradingShiftFunctor (n : ℤ) :
    shiftFunctor (InternalGradedModule.{u, v, 0} R ℤ) n = gradingShiftFunctor R n := (rfl)

/-- The degree-`p` piece of the shift by `n` is the original degree-`p+n` piece. -/
@[simp] theorem shift_piece (X : InternalGradedModule.{u, v, 0} R ℤ) (n p : ℤ) :
    (X⟦n⟧).grading.piece p = X.grading.piece (p + n) :=
  InternalGrading.shift_piece X.grading n p

/-- Shifting an internally graded module keeps its total module. -/
@[simp] theorem shift_toModuleCat (X : InternalGradedModule.{u, v, 0} R ℤ) (n : ℤ) :
    (X⟦n⟧).toModuleCat = X.toModuleCat := (rfl)

/-- Shifting a morphism keeps its underlying linear map. -/
@[simp] theorem shift_map_hom {X Y : InternalGradedModule.{u, v, 0} R ℤ}
    (f : X ⟶ Y) (n : ℤ) : (f⟦n⟧').hom = f.hom := (rfl)

/-- Taking homogeneous pieces commutes coherently with shifts. -/
noncomputable instance : (toGradedObjectFunctor.{u, v, 0} R ℤ).CommShift ℤ :=
  Functor.CommShift.ofHasShiftOfFullyFaithful
    (toGradedObjectEquivalence.{u, v, 0} R ℤ).fullyFaithfulFunctor
    (gradingShiftFunctor R) (toGradedObjectShiftIso R)

/-- The equivalence uses the shift comparison given by its homogeneous pieces. -/
@[simp] theorem toGradedObjectFunctor_commShiftIso (n : ℤ) :
    (toGradedObjectFunctor.{u, v, 0} R ℤ).commShiftIso n = toGradedObjectShiftIso R n := (rfl)

/-- The inverse equivalence commutes with shifts, with the comparison induced from
`toGradedObjectFunctor` via `Equivalence.commShiftInverse`. -/
noncomputable instance : (ofGradedObjectFunctor.{u, v, 0} R ℤ).CommShift ℤ :=
  (toGradedObjectEquivalence.{u, v, 0} R ℤ).commShiftInverse ℤ

/-- The unit and counit of the equivalence respect the shift comparisons. -/
instance : (toGradedObjectEquivalence.{u, v, 0} R ℤ).CommShift ℤ :=
  (toGradedObjectEquivalence.{u, v, 0} R ℤ).commShift_of_functor ℤ

-- Simplify these comparisons before their dependent shifted families and indices normalize.
/-- The inverse functor's forward shift comparison sends the degree-`p` inclusion of the
shifted graded object to the degree-`p + n` inclusion of the original object.
The formula retains Mathlib's `n • 1` to avoid casts in the dependent family. -/
@[simp↓] theorem ofGradedObjectFunctor_commShiftIso_hom_app_lof (n : ℤ)
    (Y : GradedObject ℤ (ModuleCat.{v} R)) (p : ℤ) (x : (Y⟦n⟧) p) :
    (((ofGradedObjectFunctor R ℤ).commShiftIso n).hom.app Y).hom
        (DirectSum.lof R ℤ (fun q ↦ (Y⟦n⟧) q) p x) =
      DirectSum.lof R ℤ (fun q ↦ Y q) (p + n • (1 : ℤ)) x := by
  have h := Adjunction.commShiftIso_hom_app_counit_app_shift
    (toGradedObjectEquivalence.{u, v, 0} R ℤ).toAdjunction ℤ n Y
  simp only [Functor.commShiftIso_comp_hom_app, toGradedObjectFunctor_commShiftIso] at h
  have hx := congrArg (fun f ↦ f p
    ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv p x)) h
  -- Expose the component maps of the counit identity so its inverse can cancel below.
  change (InternalGrading.ofGradedObjectToGradedObjectIso R Y).hom (p + n • (1 : ℤ))
      ((toGradedObjectShiftIso R n).hom.app Y.toInternalGradedModule p
        ((toGradedObjectFunctor R ℤ).map
          (((ofGradedObjectFunctor R ℤ).commShiftIso n).hom.app Y) p
          ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv p x))) =
    (InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).hom p
      ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv p x) at hx
  rw [← ModuleCat.comp_apply
    ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv p)
    ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).hom p) x,
    (InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv_hom_id_eval p] at hx
  have hx' := congrArg (DirectSum.lof R ℤ (fun q ↦ Y q) (p + n • (1 : ℤ))) hx
  rw [InternalGrading.ofGradedObjectToGradedObjectIso_hom_apply R Y (p + n • (1 : ℤ))] at hx'
  -- The forward comparison casts between equal submodules, keeping the underlying element.
  change (((ofGradedObjectFunctor R ℤ).commShiftIso n).hom.app Y).hom
      ((InternalGrading.ofGradedObjectToGradedObjectIso R (Y⟦n⟧)).inv p x :
        ((ofGradedObjectFunctor R ℤ).obj (Y⟦n⟧)).toModuleCat) = _ at hx'
  rw [InternalGrading.ofGradedObjectToGradedObjectIso_inv_apply] at hx'
  exact hx'

/-- The inverse shift comparison sends the degree-`p + n` inclusion of the original
graded object to its degree-`p` inclusion after shifting. -/
@[simp↓] theorem ofGradedObjectFunctor_commShiftIso_inv_app_lof (n : ℤ)
    (Y : GradedObject ℤ (ModuleCat.{v} R)) (p : ℤ) (x : (Y⟦n⟧) p) :
    (((ofGradedObjectFunctor R ℤ).commShiftIso n).inv.app Y).hom
        (DirectSum.lof R ℤ (fun q ↦ Y q) (p + n • (1 : ℤ)) x) =
      DirectSum.lof R ℤ (fun q ↦ (Y⟦n⟧) q) p x := by
  rw [← ofGradedObjectFunctor_commShiftIso_hom_app_lof R n Y p x]
  have h := congrArg (fun f ↦ f.hom
    (DirectSum.lof R ℤ (fun q ↦ (Y⟦n⟧) q) p x))
    (((ofGradedObjectFunctor R ℤ).commShiftIso n).hom_inv_id_app Y)
  exact h

end TauCeti.InternalGradedModule
