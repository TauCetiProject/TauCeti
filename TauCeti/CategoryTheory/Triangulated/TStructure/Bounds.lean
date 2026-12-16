/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftSequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Bounds on the first vertex of a distinguished triangle

In a t-structure, a lower or upper bound passes to the first vertex if the second
vertex satisfies that bound and the third vertex satisfies the bound shifted by one.

We also record how lower bounds interact with a functor carrying a shift sequence: if `H`
vanishes on the objects `≥ b`, then `H.shift n` vanishes on the objects `≥ a` for `n + b ≤ a`
(`isZero_shift_obj_of_isGE`).
-/

public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D)

/-- The first vertex has lower bound `n` if the second has bound `n`
and the third has bound `n - 1`. -/
lemma isGE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsGE T.obj₂ n) (h₃ : t.IsGE T.obj₃ (n - 1)) : t.IsGE T.obj₁ n :=
  t.isGE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isGE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- The first vertex has upper bound `n` if the second has bound `n`
and the third has bound `n - 1`. -/
lemma isLE₁ (T : Triangle D) (hT : T ∈ distTriang D) (n : ℤ)
    (h₂ : t.IsLE T.obj₂ n) (h₃ : t.IsLE T.obj₃ (n - 1)) : t.IsLE T.obj₁ n :=
  t.isLE₂ T.invRotate (inv_rot_of_distTriang T hT) n
    (t.isLE_shift T.obj₃ (n - 1) (-1) n (by omega)) h₂

/-- If a functor `H` with a shift sequence vanishes on the objects `≥ b` of a t-structure, its
shift `H.shift n` vanishes on the objects `≥ a` for `n + b ≤ a`. -/
lemma isZero_shift_obj_of_isGE {A : Type*} [Category* A] (H : D ⥤ A) [H.ShiftSequence ℤ] {b : ℤ}
    (hH : ∀ Y : D, t.IsGE Y b → IsZero (H.obj Y)) (Y : D) {n a : ℤ} (hna : n + b ≤ a)
    [t.IsGE Y a] : IsZero ((H.shift n).obj Y) :=
  have := t.isGE_of_ge Y (n + b) a
  (hH _ (t.isGE_shift Y (n + b) n b)).of_iso ((H.isoShift n).app Y).symm

end CategoryTheory.Triangulated.TStructure
