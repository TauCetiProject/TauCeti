/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.GradedObject
public import TauCeti.Algebra.Module.GradedModule.Shift

/-!
# Shifts of internal gradings and of graded objects

Regrading an internal grading and shifting a graded object are the same operation on homogeneous
pieces. The shift `G.shift c` of an internal grading has the piece of degree `p + c` of `G` in
degree `p`, and Mathlib's shift by `n : ℤ` with step `s` sends a graded object `X` to
`p ↦ X (p + n • s)`. So the two agree whenever `n • s = c`.

For integer degrees and step one, this says that taking homogeneous pieces sends the shift by `c`
of an internal grading to the shift by `c` of graded objects. In particular the suspension
`G.shift 1` of the `A∞` conventions is the shift `X⟦1⟧` on homogeneous pieces, with
`X⟦1⟧ p = X (p + 1)`. Step `-1` gives the opposite convention, where the shift by `n` raises
degrees by `n`.

## Main definitions

* `TauCeti.InternalGrading.toGradedObjectShiftIso`: the homogeneous pieces of `G.shift c` are the
  shift by `n` with step `s` of the homogeneous pieces of `G`, when `n • s = c`.

## Main results

* `TauCeti.InternalGrading.toGradedObjectShiftIso_natural`: the comparison is natural for linear
  maps which preserve the homogeneous pieces.

## References

* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.6.
-/

public section

open CategoryTheory

namespace TauCeti.InternalGrading

universe u v w

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]
  {ι : Type w} [DecidableEq ι] [AddCommGroup ι]

/-- **Regrading an internal grading is Mathlib's shift of graded objects.** When `n • s = c`, the
homogeneous pieces of `G.shift c` are the shift by `n`, with step `s`, of the homogeneous pieces of
`G`: both have the piece of degree `p + c` of `G` in degree `p`. For integer degrees the case
`s = 1`, `n = c` compares the shifts by `c` on both sides. -/
def toGradedObjectShiftIso (G : InternalGrading R M ι) {s c : ι} {n : ℤ} (h : n • s = c) :
    (G.shift c).toGradedObject ≅
      (shiftFunctor (GradedObjectWithShift s (ModuleCat.{v} R)) n).obj G.toGradedObject :=
  GradedObject.isoMk _ _ fun p ↦ LinearEquiv.toModuleIso <|
    LinearEquiv.ofEq ((G.shift c).piece p) (G.piece (p + n • s)) (by rw [shift_piece, h])

/-- The shift comparison keeps the underlying homogeneous element. -/
@[simp↓]
theorem coe_toGradedObjectShiftIso_hom_apply (G : InternalGrading R M ι) {s c : ι} {n : ℤ}
    (h : n • s = c) (p : ι) (x : (G.shift c).piece p) :
    Subtype.val ((G.toGradedObjectShiftIso h).hom p x) = (x : M) := by
  simp [toGradedObjectShiftIso]

/-- The inverse shift comparison keeps the underlying homogeneous element. -/
@[simp↓]
theorem coe_toGradedObjectShiftIso_inv_apply (G : InternalGrading R M ι) {s c : ι} {n : ℤ}
    (h : n • s = c) (p : ι) (x : G.piece (p + n • s)) :
    Subtype.val ((G.toGradedObjectShiftIso h).inv p x) = (x : M) := by
  simp [toGradedObjectShiftIso]

/-- The shift comparison is natural: for a linear map which preserves the homogeneous pieces, it
intertwines the restrictions to the pieces of the shifted gradings with the shift of the
restrictions to the original pieces. -/
@[reassoc]
theorem toGradedObjectShiftIso_natural {N : Type v} [AddCommGroup N] [Module R N]
    {G : InternalGrading R M ι} {H : InternalGrading R N ι} {f : M →ₗ[R] N}
    (hf : ∀ p {x}, x ∈ G.piece p → f x ∈ H.piece p) {s c : ι} {n : ℤ} (h : n • s = c) :
    (fun p ↦ ModuleCat.ofHom (f.restrict fun _ hx ↦ by rw [shift_piece] at hx ⊢; exact hf _ hx) :
        (G.shift c).toGradedObject ⟶ (H.shift c).toGradedObject) ≫
      (H.toGradedObjectShiftIso h).hom =
    (G.toGradedObjectShiftIso h).hom ≫
      (shiftFunctor (GradedObjectWithShift s (ModuleCat.{v} R)) n).map
        (fun p ↦ ModuleCat.ofHom (f.restrict fun _ hx ↦ hf p hx) :
          G.toGradedObject ⟶ H.toGradedObject) := by
  ext p x
  apply Subtype.ext
  simp [toGradedObjectShiftIso]

end TauCeti.InternalGrading
