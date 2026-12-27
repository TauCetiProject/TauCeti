/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Shift
public import TauCeti.CategoryTheory.Graded.TotalHom

/-!
# Objectwise regrading of a graded linear quiver

An integer shift at each object translates the grading by the target shift minus the
source shift. The raw hom modules and their direct sum stay the same.
-/

public section

namespace TauCeti.GradedLinearQuiver

universe u v w

variable {C : Type u}

/-- The objects of `C` with their hom gradings translated by differences of shifts. -/
@[expose]
def RegradedQuiver (_σ : C → ℤ) := C

namespace RegradedQuiver

variable (σ : C → ℤ) {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C]

instance : GradedLinearQuiver.{u, v, w} R (RegradedQuiver σ) where
  homModule X Y := homModule (R := R) (C := C) X Y
  grading X Y := (grading (R := R) (C := C) X Y).shift (σ Y - σ X)

/-- Regrading changes only the grading of each hom module. -/
theorem homModule_eq (X Y : RegradedQuiver σ) :
    homModule (R := R) X Y = homModule (R := R) (C := C) X Y := rfl

/-- Degree `p` on raw maps from `X` to `Y` corresponds to degree `p + σ Y - σ X`. -/
theorem grading_piece (X Y : RegradedQuiver σ) (p : ℤ) :
    (grading (R := R) X Y).piece p =
      (grading (R := R) (C := C) X Y).piece (p + (σ Y - σ X)) :=
  InternalGrading.shift_piece _ _ _

/-- Read a homogeneous map in its original degree, preserving its raw value. -/
abbrev unshiftHom {X Y : RegradedQuiver σ} {p : ℤ} (f : grHom R X Y p) :
    grHom (C := C) R X Y (p + (σ Y - σ X)) :=
  ⟨f.val, (SetLike.ext_iff.mp (grading_piece (R := R) σ X Y p) f.val).mp f.property⟩

/-- The inclusion into the total module is independent of the grading. -/
theorem homInclusion_eq (X Y : RegradedQuiver σ) :
    homInclusion (R := R) X Y = homInclusion (R := R) (C := C) X Y := by
  classical
  -- Match the two index types through the synonym, then identify the raw summands.
  erw [homInclusion_eq_lof, homInclusion_eq_lof]
  rfl

/-- Projection from the total module is independent of the grading. -/
theorem homProjection_eq (X Y : RegradedQuiver σ) :
    homProjection (R := R) X Y = homProjection (R := R) (C := C) X Y := by
  apply LinearMap.ext
  intro x
  -- Evaluation at the same pair unfolds the regraded object type.
  erw [homProjection_apply, homProjection_apply]
  rfl

end RegradedQuiver

end TauCeti.GradedLinearQuiver
