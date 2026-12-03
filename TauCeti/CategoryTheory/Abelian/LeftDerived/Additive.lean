/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Additivity of left derived functors

Choosing projective resolutions preserves addition up to homotopy. As a consequence, the
left derived functors of an additive functor are additive. The proof is dual to
`CategoryTheory.additive_injectiveResolutions` and `CategoryTheory.Functor.additive_rightDerived`.

Left derivation in degree `n` is also functorial in the additive functor
(`CategoryTheory.AdditiveFunctor.leftDerivedFunctor`), so a natural isomorphism `F ≅ G` of
additive functors induces `LₙF ≅ LₙG` (`CategoryTheory.NatIso.leftDerived`).
-/

public section

open CategoryTheory

variable (A : Type*) [Category* A] [Abelian A] [HasProjectiveResolutions A]

/-- Choosing projective resolutions preserves addition in the homotopy category. -/
instance TauCeti.additive_projectiveResolutions : (projectiveResolutions A).Additive where
  map_add {X Y} f g := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h := ProjectiveResolution.liftHomotopy (f + g)
      (ProjectiveResolution.lift (f + g) P Q)
      (ProjectiveResolution.lift f P Q + ProjectiveResolution.lift g P Q)
      (by simp) (by simp [Preadditive.comp_add, Preadditive.add_comp])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_add (HomotopyCategory.quotient A (ComplexShape.down ℕ)))

namespace CategoryTheory

/-- The left derived functors of an additive functor are additive. -/
instance Functor.additive_leftDerived {A : Type*} [Category* A] [Abelian A]
    [HasProjectiveResolutions A] {B : Type*} [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive :=
  inferInstanceAs (((projectiveResolutions A ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor B _ n).Additive)

section Functoriality

variable {A : Type*} [Category* A] [Abelian A] [HasProjectiveResolutions A]
  {B : Type*} [Category* B] [Abelian B]

/-- Left derivation in degree `n`, as a functor from additive functors `A ⥤ B` to functors: a
natural transformation `α` goes to `NatTrans.leftDerived α.hom n`. -/
@[expose, simps]
noncomputable def AdditiveFunctor.leftDerivedFunctor (n : ℕ) : (A ⥤+ B) ⥤ A ⥤ B where
  obj F := F.obj.leftDerived n
  map α := NatTrans.leftDerived α.hom n
  map_id F := NatTrans.leftDerived_id F.obj n
  map_comp α β := NatTrans.leftDerived_comp α.hom β.hom n

/-- A natural isomorphism of additive functors induces an isomorphism of their left derived
functors. -/
@[expose, simps]
noncomputable def NatIso.leftDerived {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G)
    (n : ℕ) : F.leftDerived n ≅ G.leftDerived n where
  hom := NatTrans.leftDerived e.hom n
  inv := NatTrans.leftDerived e.inv n
  hom_inv_id := by rw [← NatTrans.leftDerived_comp, e.hom_inv_id, NatTrans.leftDerived_id]
  inv_hom_id := by rw [← NatTrans.leftDerived_comp, e.inv_hom_id, NatTrans.leftDerived_id]

end Functoriality

end CategoryTheory
