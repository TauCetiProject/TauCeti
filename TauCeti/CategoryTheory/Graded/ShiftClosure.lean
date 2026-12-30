/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Graded.InducedQuiver
public import TauCeti.CategoryTheory.Graded.RegradedQuiver

/-!
# Formal shifts of a graded linear quiver

An object `X[r]` records a vertex `X` and an integer `r`. Between `X[r]` and `Y[s]` the raw
hom module is the one from `X` to `Y`, with degree `p` given by the original degree
`p + (s - r)`. The normalized identification also multiplies a homogeneous map by
`(-1)^(r * p)`. Both identifications use only the graded quiver.
-/

public section

namespace TauCeti.GradedLinearQuiver

universe u v w

variable {C : Type u}

/-- Objects `X[r]` of the formal shift closure, with the shifted hom grading. -/
abbrev ShiftClosure (C : Type u) :=
  RegradedQuiver (fun X : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ X.obj.2)

/-- The formal shift of `X` by `r`. -/
abbrev ShiftClosure.mk (X : C) (r : ℤ) : ShiftClosure C :=
  (⟨(X, r)⟩ : InducedQuiver C (Prod.fst : C × ℤ → C))

namespace ShiftClosure

-- Regrading changes only hom degrees. Read both coordinates directly from the
-- induced pair, before installing the public projection equations below.
/-- Forget the formal shift. -/
abbrev obj (Z : ShiftClosure C) : C :=
  (InducedQuiver.obj (F := (Prod.fst : C × ℤ → C)) Z).1

/-- The integer attached to a formal shift. -/
abbrev shift (Z : ShiftClosure C) : ℤ :=
  (InducedQuiver.obj (F := (Prod.fst : C × ℤ → C)) Z).2

-- The induced pair is the only object data carried by the regrading.
private theorem pair_eq (Z : ShiftClosure C) :
    InducedQuiver.obj (F := (Prod.fst : C × ℤ → C)) Z = (obj Z, shift Z) := rfl

@[simp]
theorem obj_mk (X : C) (r : ℤ) : obj (mk X r) = X := rfl

@[simp]
theorem shift_mk (X : C) (r : ℤ) : shift (mk X r) = r := rfl

/-- Recover any formal shift from its two projections. -/
@[simp]
theorem mk_obj_shift (Z : ShiftClosure C) : mk (obj Z) (shift Z) = Z := by
  -- Repacking the coordinates is the structure eta law on the induced pair.
  exact congrArg (fun p ↦ (⟨p⟩ : InducedQuiver C (Prod.fst : C × ℤ → C))) (pair_eq Z).symm

/-- Formal shifts agree precisely when both coordinates agree. -/
@[ext]
theorem ext {X Y : ShiftClosure C} (h : obj X = obj Y) (k : shift X = shift Y) :
    X = Y := by
  simpa only [mk_obj_shift] using congrArg₂ mk h k

variable {R : Type w} [Ring R] [GradedLinearQuiver.{u, v, w} R C]

/-- The grading on morphisms between formal shifts. -/
@[simp high]
theorem grading_piece (X Y : ShiftClosure C) (p : ℤ) :
    (grading (R := R) X Y).piece p =
      (grading (R := R) (obj X) (obj Y)).piece (p + (shift Y - shift X)) := by
  -- On these pairs the induced grading is the one at the first coordinates.
  exact RegradedQuiver.grading_piece (R := R) _ X Y p

variable (R) in
/-- Removing the formal shifts translates the degree by target shift minus source shift.
The inverse treats an original morphism as a morphism between the given shifts. -/
def grHomEquiv (X Y : ShiftClosure C) (p : ℤ) :
    grHom R X Y p ≃ₗ[R] grHom R (obj X) (obj Y) (p + (shift Y - shift X)) :=
  -- The induced grading is the grading on the first coordinates by definition.
  RegradedQuiver.grHomEquiv (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
    R X Y p

/-- The degree translation for formal shifts is regrading by the second coordinate. -/
theorem grHomEquiv_def (X Y : ShiftClosure C) (p : ℤ) :
    grHomEquiv R X Y p =
      RegradedQuiver.grHomEquiv (fun Z : InducedQuiver C (Prod.fst : C × ℤ → C) ↦ Z.obj.2)
        R X Y p := (rfl)

-- Reduce the value before `obj_mk` and `shift_mk` simplify the dependent degree.
@[simp↓]
theorem val_grHomEquiv_apply (X Y : ShiftClosure C) (p : ℤ) (f : grHom R X Y p) :
    (grHomEquiv R X Y p f).val = f.val := by
  exact RegradedQuiver.val_grHomEquiv_apply (R := R) _ X Y p f

@[simp↓]
theorem val_grHomEquiv_symm_apply (X Y : ShiftClosure C) (p : ℤ)
    (f : grHom R (obj X) (obj Y) (p + (shift Y - shift X))) :
    ((grHomEquiv R X Y p).symm f).val = f.val := by
  exact RegradedQuiver.val_grHomEquiv_symm_apply (R := R) _ X Y p f

variable (R) in
/-- The normalized identification of degree-`p` maps from `X[r]` to `Y[s]` with degree
`p + (s - r)` maps from `X` to `Y`. It multiplies the raw map by `(-1)^(r * p)`. -/
def normalizedGrHomEquiv (X Y : ShiftClosure C) (p : ℤ) :
    grHom R X Y p ≃ₗ[R] grHom R (obj X) (obj Y) (p + (shift Y - shift X)) :=
  (grHomEquiv R X Y p).trans (DistribMulAction.toLinearEquiv R _ (shift X * p).negOnePow)

/-- The normalized identification multiplies the raw map by the source-shift sign. -/
@[simp↓]
theorem val_normalizedGrHomEquiv_apply (X Y : ShiftClosure C) (p : ℤ) (f : grHom R X Y p) :
    (normalizedGrHomEquiv R X Y p f).val = negOnePowCast R (shift X * p) • f.val := by
  simp only [normalizedGrHomEquiv, LinearEquiv.trans_apply, DistribMulAction.toLinearEquiv_apply,
    negOnePow_smul_eq_negOnePowCast_smul (R := R), Submodule.coe_smul, val_grHomEquiv_apply]

/-- The inverse normalized identification uses the same source-shift sign. -/
@[simp↓]
theorem val_normalizedGrHomEquiv_symm_apply (X Y : ShiftClosure C) (p : ℤ)
    (f : grHom R (obj X) (obj Y) (p + (shift Y - shift X))) :
    ((normalizedGrHomEquiv R X Y p).symm f).val = negOnePowCast R (shift X * p) • f.val := by
  have h := val_normalizedGrHomEquiv_apply X Y p ((normalizedGrHomEquiv R X Y p).symm f)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, negOnePowCast_smul_negOnePowCast_smul]

end ShiftClosure

end TauCeti.GradedLinearQuiver
