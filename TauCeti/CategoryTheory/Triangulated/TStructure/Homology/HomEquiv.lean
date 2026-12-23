/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Basic

/-!
# The universal property of zeroth homology on one-sided bounded objects

Let `t` be a t-structure on `C`. An object `X ≤ 0` has a canonical morphism `X ⟶ H⁰ X`, which is
universal among the morphisms from `X` to objects of the heart. Dually, an object `Y ≥ 0` has a
canonical morphism `H⁰ Y ⟶ Y`, which is universal among the morphisms from objects of the heart
to `Y`. So `H⁰` is left adjoint to the inclusion of the heart in `t.le 0`, and right adjoint to
its inclusion in `t.ge 0`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.toHomologyZero`: the morphism `X ⟶ H⁰ X` for `X ≤ 0`.
* `CategoryTheory.Triangulated.TStructure.fromHomologyZero`: the morphism `H⁰ Y ⟶ Y` for `Y ≥ 0`.
* `CategoryTheory.Triangulated.TStructure.homologyZeroHomEquivOfIsLE`: the bijection
  `(H⁰ X ⟶ B) ≃ (X ⟶ B)` for `X ≤ 0` and `B` in the heart.
* `CategoryTheory.Triangulated.TStructure.homologyZeroHomEquivOfIsGE`: the bijection
  `(A ⟶ H⁰ Y) ≃ (A ⟶ Y)` for `Y ≥ 0` and `A` in the heart.

## References

* [Beilinson, Bernstein, Deligne, Gabber, *Faisceaux pervers*][bbd-1982], 1.3.3 and 1.3.6
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

instance (X : t.heart.FullSubcategory) : t.IsLE X.obj 0 := ((t.mem_heart_iff _).1 X.property).1

instance (X : t.heart.FullSubcategory) : t.IsGE X.obj 0 := ((t.mem_heart_iff _).1 X.property).2

instance (n : ℤ) (X : (t.le n).FullSubcategory) : t.IsLE X.obj n := ⟨X.property⟩

instance (n : ℤ) (X : (t.ge n).FullSubcategory) : t.IsGE X.obj n := ⟨X.property⟩

/-- If `Y ≥ 0`, then `τ^{≤ 0} Y ≥ 0`. -/
instance isGE_truncLE_zero_obj (Y : C) [t.IsGE Y 0] : t.IsGE ((t.truncLE 0).obj Y) 0 := by
  have : t.IsGE (((t.truncGT 0).obj Y)⟦(-1 : ℤ)⟧) 0 :=
    have := t.isGE_shift ((t.truncGT 0).obj Y) (0 + 1) (-1) 2
    t.isGE_of_ge _ 0 2
  exact t.isGE₂ _ (inv_rot_of_distTriang _ (t.triangleLEGT_distinguished 0 Y)) 0 this ‹_›

section IsLE

/-- The canonical morphism `X ⟶ H⁰ X` for `X ≤ 0`: the inverse of `τ^{≤ 0} X ⟶ X`, followed by
`τ^{≤ 0} X ⟶ τ^{≥ 0} (τ^{≤ 0} X)`. -/
noncomputable def toHomologyZero (X : C) [t.IsLE X 0] : X ⟶ (t.homologyZero.obj X).obj :=
  inv ((t.truncLEι 0).app X) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫
    eqToHom (t.homologyZero_obj_obj X).symm

@[reassoc (attr := simp)]
lemma truncLEι_app_toHomologyZero (X : C) [t.IsLE X 0] :
    (t.truncLEι 0).app X ≫ t.toHomologyZero X =
      (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫ eqToHom (t.homologyZero_obj_obj X).symm := by
  simp [toHomologyZero]

/-- The morphism `X ⟶ H⁰ X` is natural in `X ≤ 0`. -/
@[reassoc]
lemma toHomologyZero_naturality {X Y : C} (f : X ⟶ Y) [t.IsLE X 0] [t.IsLE Y 0] :
    f ≫ t.toHomologyZero Y = t.toHomologyZero X ≫ (t.homologyZero.map f).hom := by
  rw [← cancel_epi ((t.truncLEι 0).app X)]
  have h := (t.truncLEι 0).naturality f
  have h' := (t.truncGEπ 0).naturality ((t.truncLE 0).map f)
  simp only [Functor.id_map] at h h'
  rw [← reassoc_of% h, truncLEι_app_toHomologyZero, reassoc_of% h']
  exact Eq.trans (by simp) (t.truncLEι_app_toHomologyZero_assoc X _).symm

instance isIso_toHomologyZero (X : C) [t.IsLE X 0] [t.IsGE X 0] : IsIso (t.toHomologyZero X) := by
  dsimp only [toHomologyZero]
  infer_instance

/-- **The universal property of `X ⟶ H⁰ X`** for `X ≤ 0`: composition with it is a bijection from
the morphisms `H⁰ X ⟶ B` in the heart to the morphisms `X ⟶ B` in the ambient category. -/
noncomputable def homologyZeroHomEquivOfIsLE (X : C) [t.IsLE X 0] (B : t.heart.FullSubcategory) :
    (t.homologyZero.obj X ⟶ B) ≃ (X ⟶ B.obj) where
  toFun g := t.toHomologyZero X ≫ g.hom
  invFun f := ObjectProperty.homMk
    (eqToHom (t.homologyZero_obj_obj X) ≫ t.descTruncGE ((t.truncLEι 0).app X ≫ f) 0)
  left_inv g := ObjectProperty.hom_ext _ (by
    rw [ObjectProperty.homMk_hom, ← cancel_epi (eqToHom (t.homologyZero_obj_obj X).symm)]
    exact t.from_truncGE_obj_ext (by simp))
  right_inv f := by
    rw [← cancel_epi ((t.truncLEι 0).app X)]
    simp

@[simp]
lemma homologyZeroHomEquivOfIsLE_apply (X : C) [t.IsLE X 0] {B : t.heart.FullSubcategory}
    (g : t.homologyZero.obj X ⟶ B) :
    t.homologyZeroHomEquivOfIsLE X B g = t.toHomologyZero X ≫ g.hom :=
  (rfl)

@[reassoc (attr := simp)]
lemma toHomologyZero_homologyZeroHomEquivOfIsLE_symm_apply_hom (X : C) [t.IsLE X 0]
    {B : t.heart.FullSubcategory} (f : X ⟶ B.obj) :
    t.toHomologyZero X ≫ ((t.homologyZeroHomEquivOfIsLE X B).symm f).hom = f :=
  (t.homologyZeroHomEquivOfIsLE X B).apply_symm_apply f

end IsLE

section IsGE

/-- The canonical morphism `H⁰ Y ⟶ Y` for `Y ≥ 0`: the inverse of
`τ^{≤ 0} Y ⟶ τ^{≥ 0} (τ^{≤ 0} Y)`, followed by `τ^{≤ 0} Y ⟶ Y`. -/
noncomputable def fromHomologyZero (Y : C) [t.IsGE Y 0] : (t.homologyZero.obj Y).obj ⟶ Y :=
  eqToHom (t.homologyZero_obj_obj Y) ≫ inv ((t.truncGEπ 0).app ((t.truncLE 0).obj Y)) ≫
    (t.truncLEι 0).app Y

@[reassoc (attr := simp)]
lemma truncGEπ_app_fromHomologyZero (Y : C) [t.IsGE Y 0] :
    (t.truncGEπ 0).app ((t.truncLE 0).obj Y) ≫ eqToHom (t.homologyZero_obj_obj Y).symm ≫
      t.fromHomologyZero Y = (t.truncLEι 0).app Y := by
  simp [fromHomologyZero]

/-- The morphism `H⁰ Y ⟶ Y` is natural in `Y ≥ 0`. -/
@[reassoc]
lemma fromHomologyZero_naturality {X Y : C} (f : X ⟶ Y) [t.IsGE X 0] [t.IsGE Y 0] :
    (t.homologyZero.map f).hom ≫ t.fromHomologyZero Y = t.fromHomologyZero X ≫ f := by
  rw [← cancel_epi (eqToHom (t.homologyZero_obj_obj X).symm),
    ← cancel_epi ((t.truncGEπ 0).app ((t.truncLE 0).obj X))]
  have h := (t.truncLEι 0).naturality f
  have h' := (t.truncGEπ 0).naturality ((t.truncLE 0).map f)
  simp only [Functor.id_map] at h h'
  simp only [homologyZero_map_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [truncGEπ_app_fromHomologyZero_assoc, Functor.comp_map, ← reassoc_of% h',
    truncGEπ_app_fromHomologyZero, h]

instance isIso_fromHomologyZero (Y : C) [t.IsLE Y 0] [t.IsGE Y 0] :
    IsIso (t.fromHomologyZero Y) := by
  dsimp only [fromHomologyZero]
  infer_instance

/-- **The universal property of `H⁰ Y ⟶ Y`** for `Y ≥ 0`: composition with it is a bijection from
the morphisms `A ⟶ H⁰ Y` in the heart to the morphisms `A ⟶ Y` in the ambient category. -/
noncomputable def homologyZeroHomEquivOfIsGE (A : t.heart.FullSubcategory) (Y : C) [t.IsGE Y 0] :
    (A ⟶ t.homologyZero.obj Y) ≃ (A.obj ⟶ Y) where
  toFun g := g.hom ≫ t.fromHomologyZero Y
  invFun f := ObjectProperty.homMk (t.liftTruncLE f 0 ≫
    (t.truncGEπ 0).app ((t.truncLE 0).obj Y) ≫ eqToHom (t.homologyZero_obj_obj Y).symm)
  left_inv g := ObjectProperty.hom_ext _ (by
    rw [ObjectProperty.homMk_hom, ← cancel_mono (eqToHom (t.homologyZero_obj_obj Y)),
      ← cancel_mono (inv ((t.truncGEπ 0).app ((t.truncLE 0).obj Y)))]
    exact t.to_truncLE_obj_ext (by simp [fromHomologyZero]))
  right_inv f := by simp

@[simp]
lemma homologyZeroHomEquivOfIsGE_apply {A : t.heart.FullSubcategory} (Y : C) [t.IsGE Y 0]
    (g : A ⟶ t.homologyZero.obj Y) :
    t.homologyZeroHomEquivOfIsGE A Y g = g.hom ≫ t.fromHomologyZero Y :=
  (rfl)

@[reassoc (attr := simp)]
lemma homologyZeroHomEquivOfIsGE_symm_apply_hom_fromHomologyZero {A : t.heart.FullSubcategory}
    (Y : C) [t.IsGE Y 0] (f : A.obj ⟶ Y) :
    ((t.homologyZeroHomEquivOfIsGE A Y).symm f).hom ≫ t.fromHomologyZero Y = f :=
  (t.homologyZeroHomEquivOfIsGE A Y).apply_symm_apply f

end IsGE

end CategoryTheory.Triangulated.TStructure
