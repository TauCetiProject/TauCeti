/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.Algebra.Homology.HomotopyCategory.Linear

import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Additivity and linearity of left derived functors

Choosing projective resolutions preserves addition and scalar multiplication up to homotopy. As a
consequence, the left derived functors of an additive or linear functor are additive or linear, and
`NatTrans.leftDerived` commutes with scalar multiplication. The proofs are dual to
`CategoryTheory.additive_injectiveResolutions`, `CategoryTheory.linear_injectiveResolutions`,
`CategoryTheory.Functor.additive_rightDerived`, and `CategoryTheory.Functor.linear_rightDerived`.

We also package bifunctorial partial left derivation (`CategoryTheory.Functor.leftDerivedLeft`)
together with its additivity, linearity, and projective-vanishing properties.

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

/-- Choosing projective resolutions preserves scalar multiplication in the homotopy category. -/
instance TauCeti.linear_projectiveResolutions (R : Type*) [Semiring R] [Linear R A] :
    (projectiveResolutions A).Linear R where
  map_smul {X Y} f a := by
    let P := projectiveResolution X
    let Q := projectiveResolution Y
    have h := ProjectiveResolution.liftHomotopy (a • f)
      (ProjectiveResolution.lift (a • f) P Q) (a • ProjectiveResolution.lift f P Q)
      (by simp) (by
        rw [Linear.smul_comp, ProjectiveResolution.lift_commutes]
        -- Morphisms into `Y[0]` are determined by their component in degree `0`.
        refine HomologicalComplex.to_single_hom_ext ?_
        simp only [HomologicalComplex.comp_f, HomologicalComplex.smul_f_apply,
          HomologicalComplex.single_map_f_self, Linear.smul_comp, Linear.comp_smul])
    exact (HomotopyCategory.eq_of_homotopy _ _ h).trans
      (Functor.map_smul (HomotopyCategory.quotient A (ComplexShape.down ℕ)) _ _)

namespace CategoryTheory

/-- The left derived functors of an additive functor are additive. -/
instance Functor.additive_leftDerived {A : Type*} [Category* A] [Abelian A]
    [HasProjectiveResolutions A] {B : Type*} [Category* B] [Abelian B]
    (F : A ⥤ B) [F.Additive] (n : ℕ) : (F.leftDerived n).Additive :=
  inferInstanceAs (((projectiveResolutions A ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor B _ n).Additive)

/-- The left derived functors of a linear functor are linear. -/
instance Functor.linear_leftDerived (R : Type*) [Semiring R] {A : Type*} [Category* A]
    [Abelian A] [HasProjectiveResolutions A] [CategoryTheory.Linear R A]
    {B : Type*} [Category* B] [Abelian B] [CategoryTheory.Linear R B]
    (F : A ⥤ B) [F.Additive] [F.Linear R] (n : ℕ) : (F.leftDerived n).Linear R :=
  inferInstanceAs (((projectiveResolutions A ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor B _ n).Linear R)

/-- The natural transformation between left derived functors induced by a natural transformation
commutes with scalar multiplication. -/
@[simp]
theorem NatTrans.leftDerived_smul {R : Type*} [Semiring R] {A : Type*} [Category* A]
    [Abelian A] [HasProjectiveResolutions A] {B : Type*} [Category* B] [Abelian B]
    [CategoryTheory.Linear R B] {F G : A ⥤ B} [F.Additive] [G.Additive]
    (a : R) (α : F ⟶ G) (n : ℕ) :
    NatTrans.leftDerived (a • α) n = a • NatTrans.leftDerived α n := by
  ext X
  have h : (NatTrans.mapHomologicalComplex (a • α) _).app (projectiveResolution X).complex =
      a • (NatTrans.mapHomologicalComplex α _).app (projectiveResolution X).complex := by
    ext
    simp
  simp only [NatTrans.app_smul, (projectiveResolution X).leftDerived_app_eq, h,
    Functor.map_smul, Linear.comp_smul, Linear.smul_comp]

namespace Functor

noncomputable section

variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [Abelian B] [Abelian D]

/-- Derive a bifunctor `T : A ⥤ B ⥤ D` in its second argument, returning a bifunctor
`A ⥤ B ⥤ D`. Exposed so that specializations such as `ModCat.tor` preserve definitional equality
of slices `(T.leftDerivedLeft n).obj X = (T.obj X).leftDerived n` for `ProjectiveResolution`
comparisons. -/
@[expose]
def leftDerivedLeft [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) : A ⥤ B ⥤ D where
  obj X := (T.obj X).leftDerived n
  map f := NatTrans.leftDerived (T.map f) n

/-- On a fixed first argument, `T.leftDerivedLeft n` is `(T.obj X).leftDerived n`. -/
@[simp]
theorem leftDerivedLeft_obj [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) (X : A) : (T.leftDerivedLeft n).obj X = (T.obj X).leftDerived n :=
  (rfl)

/-- On a morphism in the first argument, `T.leftDerivedLeft n` acts by `NatTrans.leftDerived`. -/
@[simp]
theorem leftDerivedLeft_map [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive]
    (n : ℕ) {X X' : A} (f : X ⟶ X') :
    (T.leftDerivedLeft n).map f = NatTrans.leftDerived (T.map f) n :=
  (rfl)

/-- Transported along `leftDerivedLeft_obj`, a morphism in the first argument acts by
`NatTrans.leftDerived`. Useful for opaque wrappers around `leftDerivedLeft`. -/
theorem eqToHom_comp_leftDerivedLeft_map [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D)
    [∀ X, (T.obj X).Additive] (n : ℕ) {X X' : A} (f : X ⟶ X') :
    (T.leftDerivedLeft n).map f =
      eqToHom (T.leftDerivedLeft_obj n X) ≫ NatTrans.leftDerived (T.map f) n ≫
        eqToHom (T.leftDerivedLeft_obj n X').symm := by
  -- `T.leftDerivedLeft_obj` is `rfl` by the definition of `leftDerivedLeft`.
  change NatTrans.leftDerived (T.map f) n =
    eqToHom rfl ≫ NatTrans.leftDerived (T.map f) n ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For a fixed first argument, `T.leftDerivedLeft n` is additive in the second argument. -/
instance [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] (n : ℕ) (X : A) :
    ((T.leftDerivedLeft n).obj X).Additive :=
  inferInstanceAs ((T.obj X).leftDerived n).Additive

/-- `T.leftDerivedLeft n` is additive in the first argument when `T` is. -/
instance [Preadditive A] [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D) [T.Additive]
    [∀ X, (T.obj X).Additive] (n : ℕ) : (T.leftDerivedLeft n).Additive where
  map_add {X Y} f g := by
    rw [leftDerivedLeft_map, Functor.map_add, NatTrans.leftDerived_add]
    -- Both sides are the same sum, differing only in how `leftDerivedLeft.obj` unfolds to
    -- `leftDerived` inside the `HAdd` instance on natural transformations.
    rfl

/-- For a fixed first argument, `T.leftDerivedLeft n` is linear in the second argument when
`T.obj X` is. -/
instance (R : Type*) [Semiring R] [HasProjectiveResolutions B]
    [CategoryTheory.Linear R B] [CategoryTheory.Linear R D]
    (T : A ⥤ B ⥤ D) [∀ X, (T.obj X).Additive] [∀ X, (T.obj X).Linear R] (n : ℕ) (X : A) :
    ((T.leftDerivedLeft n).obj X).Linear R :=
  inferInstanceAs (((T.obj X).leftDerived n).Linear R)

/-- `T.leftDerivedLeft n` is linear in the first argument when `T` is. -/
instance (R : Type*) [Semiring R] [Preadditive A] [CategoryTheory.Linear R A]
    [HasProjectiveResolutions B] [CategoryTheory.Linear R D]
    (T : A ⥤ B ⥤ D) [T.Linear R] [∀ X, (T.obj X).Additive] (n : ℕ) :
    (T.leftDerivedLeft n).Linear R where
  map_smul {X Y} f a := by
    rw [leftDerivedLeft_map, Functor.map_smul, NatTrans.leftDerived_smul]
    -- Both sides are the same scalar multiple, differing only in how `leftDerivedLeft.obj`
    -- unfolds to `leftDerived` inside the `HSMul` instance on natural transformations.
    rfl

/-- Positive-degree `leftDerivedLeft` vanishes when the second argument is projective. -/
theorem isZero_leftDerivedLeft_succ_of_projective [HasProjectiveResolutions B] (T : A ⥤ B ⥤ D)
    [∀ X, (T.obj X).Additive] (X : A) (Y : B) [Projective Y] (n : ℕ) :
    Limits.IsZero (((T.leftDerivedLeft (n + 1)).obj X).obj Y) := by
  rw [leftDerivedLeft_obj]
  exact (T.obj X).isZero_leftDerived_obj_projective_succ n Y

end

end Functor

section Functoriality

variable {A : Type*} [Category* A] [Abelian A] [HasProjectiveResolutions A]
  {B : Type*} [Category* B] [Abelian B]

/-- Left derivation in degree `n`, as a functor from additive functors `A ⥤ B` to functors: a
natural transformation `α` goes to `NatTrans.leftDerived α.hom n`. -/
-- Exposed because the type of the projection `leftDerivedFunctor_map` mentions
-- `(leftDerivedFunctor n).obj F`, which must reduce to `F.obj.leftDerived n` for that
-- statement to typecheck in importing modules.
@[expose, simps]
noncomputable def AdditiveFunctor.leftDerivedFunctor (n : ℕ) : (A ⥤+ B) ⥤ A ⥤ B where
  obj F := F.obj.leftDerived n
  map α := NatTrans.leftDerived α.hom n
  map_id F := NatTrans.leftDerived_id F.obj n
  map_comp α β := NatTrans.leftDerived_comp α.hom β.hom n

/-- A natural isomorphism of additive functors induces an isomorphism of their left derived
functors. -/
noncomputable def NatIso.leftDerived {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G)
    (n : ℕ) : F.leftDerived n ≅ G.leftDerived n where
  hom := NatTrans.leftDerived e.hom n
  inv := NatTrans.leftDerived e.inv n
  hom_inv_id := by rw [← NatTrans.leftDerived_comp, e.hom_inv_id, NatTrans.leftDerived_id]
  inv_hom_id := by rw [← NatTrans.leftDerived_comp, e.inv_hom_id, NatTrans.leftDerived_id]

@[simp]
theorem NatIso.leftDerived_hom {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) :
    (NatIso.leftDerived e n).hom = NatTrans.leftDerived e.hom n := by
  rfl

@[simp]
theorem NatIso.leftDerived_inv {F G : A ⥤ B} [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) :
    (NatIso.leftDerived e n).inv = NatTrans.leftDerived e.inv n := by
  rfl

end Functoriality

end CategoryTheory
