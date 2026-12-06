/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Zeroth homology of a `t`-structure

The Mathlib composite truncation `t.truncGELE 0 0` takes values in the heart `t.heart`.
We lift it to the full subcategory as `TStructure.homologyZero` and identify its
composition with the inclusion via `TStructure.homologyZeroCompHeartιIso`.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.6
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C)

/-- The zeroth homology functor of `t`, obtained by lifting `t.truncGELE 0 0`
to the heart ([BBD][bbd-1982], 1.3.6). -/
noncomputable def homologyZero : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift (t.truncGELE 0 0) fun X ↦ by
    refine (t.mem_heart_iff _).2 ⟨?_, inferInstance⟩
    -- The rotated truncation triangle puts the upper bound on the middle object.
    let Y := (t.truncLE 0).obj X
    have hY : t.IsLE Y 0 := t.isLE_truncLE_obj X 0 0 le_rfl
    have : t.IsLE ((t.truncLT 0).obj Y) 1 := t.isLE_truncLT_obj Y 0 1
    have hShift : t.IsLE (((t.truncLT 0).obj Y)⟦(1 : ℤ)⟧) 0 :=
      t.isLE_shift _ 1 1 0
    exact t.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished 0 Y)) 0 hY hShift

/-- After inclusion in `C`, the zeroth homology functor is naturally isomorphic
to the composite truncation `t.truncGELE 0 0`. -/
noncomputable def homologyZeroCompHeartιIso : t.homologyZero ⋙ t.heart.ι ≅ t.truncGELE 0 0 :=
  t.heart.liftCompιIso _ _

/-- The underlying object of `t.homologyZero.obj X` is the composite truncation of `X`. -/
@[simp]
lemma homologyZero_obj_obj (X : C) : (t.homologyZero.obj X).obj = (t.truncGELE 0 0).obj X :=
  (rfl)

/-- The underlying morphism of `t.homologyZero.map f` is the composite truncation map
transported along the underlying object equalities. -/
@[simp]
lemma homologyZero_map_hom {X Y : C} (f : X ⟶ Y) :
    (t.homologyZero.map f).hom =
      eqToHom (t.homologyZero_obj_obj X) ≫ (t.truncGELE 0 0).map f ≫
        eqToHom (t.homologyZero_obj_obj Y).symm :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The forward comparison at `X` is induced by the underlying object equality. -/
@[simp]
lemma homologyZeroCompHeartιIso_hom_app (X : C) :
    t.homologyZeroCompHeartιIso.hom.app X = eqToHom (t.homologyZero_obj_obj X) :=
  (rfl)

/-- The inverse comparison at `X` is induced by the reverse underlying object equality. -/
@[simp]
lemma homologyZeroCompHeartιIso_inv_app (X : C) :
    t.homologyZeroCompHeartιIso.inv.app X = eqToHom (t.homologyZero_obj_obj X).symm :=
  (rfl)

end CategoryTheory.Triangulated.TStructure
