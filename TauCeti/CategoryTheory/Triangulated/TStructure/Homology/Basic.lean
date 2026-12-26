/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# Zeroth homology of a `t`-structure

The Mathlib composite truncation `t.truncGELE 0 0` takes values in the heart `t.heart`.
We lift it to the full subcategory as `TStructure.homologyZero` and identify its
composition with the inclusion via `TStructure.homologyZeroCompHeartιIso`. In particular `H⁰ X`
is zero exactly when `(t.truncGELE 0 0).obj X` is (`TStructure.isZero_homologyZero_obj_iff`).
Restricted to the heart, `t.homologyZero` is naturally the identity
(`TStructure.heartιCompHomologyZeroIso`).

An object `X ≤ 0` has a canonical morphism `X ⟶ H⁰ X`, which is universal among the morphisms
from `X` to objects of the heart. Dually, an object `Y ≥ 0` has a canonical morphism `H⁰ Y ⟶ Y`,
which is universal among the morphisms from objects of the heart to `Y`. The resulting bijections
`homologyZeroHomEquivOfIsLE` and `homologyZeroHomEquivOfIsGE` are the hom-set form of two
adjunctions: `H⁰` on `t.le 0` is left adjoint to the inclusion of the heart, and `H⁰` on `t.ge 0`
is right adjoint to it. This file does not construct these as `Adjunction`s.

When `C` satisfies the octahedral axiom, the heart is abelian
(`TStructure.instAbelianHeartFullSubcategory`), and `t.homologyZero` is a homological functor to
it (`TStructure.isHomological_homologyZero`): a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` gives
an exact sequence `H⁰ X ⟶ H⁰ Y ⟶ H⁰ Z` in the heart. This is what produces the long exact
sequence of `t`-cohomology objects of a distinguished triangle. The proof follows BBD 1.3.6: when
`X` and `Y` are `≤ 0`, `H⁰` agrees with `τ_{≥0}`, and the cokernel of `H⁰ X ⟶ H⁰ Y` is reached
through morphisms out of `Y`; when `X` and `Z` are `≥ 0`, `H⁰` agrees with `τ_{≤0}`, and
`H⁰ X ⟶ H⁰ Y` is a monomorphism, tested by morphisms into `X`. The octahedral axiom reduces the
general case to these two. Along the way, `H⁰` inverts the truncation morphisms
`τ_{≤0} X ⟶ X` and `X ⟶ τ_{≥0} X`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.toHomologyZero`: the morphism `X ⟶ H⁰ X` for `X ≤ 0`.
* `CategoryTheory.Triangulated.TStructure.fromHomologyZero`: the morphism `H⁰ Y ⟶ Y` for `Y ≥ 0`.
* `CategoryTheory.Triangulated.TStructure.homologyZeroHomEquivOfIsLE`: the bijection
  `(H⁰ X ⟶ B) ≃ (X ⟶ B)` for `X ≤ 0` and `B` in the heart.
* `CategoryTheory.Triangulated.TStructure.homologyZeroHomEquivOfIsGE`: the bijection
  `(A ⟶ H⁰ Y) ≃ (A ⟶ Y)` for `Y ≥ 0` and `A` in the heart.

## Main results

* `CategoryTheory.Triangulated.TStructure.heartιCompHomologyZeroIso`: on the heart,
  `t.homologyZero` is naturally isomorphic to the identity functor.
* `CategoryTheory.Triangulated.TStructure.homologyZero_map_bijective`: for `X ≤ 0` and `Y ≥ 0`, the
  functor `t.homologyZero` is a bijection from the morphisms `X ⟶ Y` to those of `H⁰ X ⟶ H⁰ Y`.
* `CategoryTheory.Triangulated.TStructure.map_heart_ι_iff`: for a class `P` of objects of the heart,
  closed under isomorphisms, an object of `C` is isomorphic to one of `P` if and only if it is in
  the heart and its `H⁰` is in `P`.
* `CategoryTheory.Triangulated.TStructure.isLE_homologyZero_obj` and
  `CategoryTheory.Triangulated.TStructure.isGE_homologyZero_obj`: bounds of `H⁰ X` for a second
  t-structure `s`, from those of `X`.
* `CategoryTheory.Triangulated.TStructure.isHomological_homologyZero`: `t.homologyZero` is a
  homological functor.
* `CategoryTheory.Triangulated.TStructure.mono_homologyZero_map_mor₁_of_isGE`: for a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `Z` in `t.ge 0`, the morphism `H⁰ X ⟶ H⁰ Y` is
  a monomorphism.
* `CategoryTheory.Triangulated.TStructure.epi_homologyZero_map_mor₂_of_isLE`: for a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` with `X` in `t.le 0`, the morphism `H⁰ Y ⟶ H⁰ Z` is
  an epimorphism.
* `CategoryTheory.Triangulated.TStructure.isIso_homologyZero_map_of_isIso_truncLE_map` and
  `CategoryTheory.Triangulated.TStructure.isIso_homologyZero_map_of_isIso_truncGE_map`:
  `t.homologyZero` inverts the morphisms which `t.truncLE 0` (resp., when `C` satisfies the
  octahedral axiom, `t.truncGE 0`) inverts.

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
    have : t.IsLE ((t.truncLE 0).obj X) 0 := t.isLE_truncLE_obj X 0 0 le_rfl
    rw [truncGELE, Functor.comp_obj]
    infer_instance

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

instance : t.homologyZero.Additive := by
  dsimp only [homologyZero]
  infer_instance

/-- `t.homologyZero` inverts exactly the morphisms which `t.truncGELE 0 0` inverts. -/
lemma isIso_homologyZero_map_iff {X Y : C} (f : X ⟶ Y) :
    IsIso (t.homologyZero.map f) ↔ IsIso ((t.truncGELE 0 0).map f) :=
  (isIso_iff_of_reflects_iso _ t.heart.ι).symm.trans
    (NatIso.isIso_map_iff t.homologyZeroCompHeartιIso f)

/-- `t.homologyZero` inverts every morphism which `t.truncLE 0` inverts. -/
lemma isIso_homologyZero_map_of_isIso_truncLE_map {X Y : C} (f : X ⟶ Y)
    [IsIso ((t.truncLE 0).map f)] : IsIso (t.homologyZero.map f) := by
  rw [isIso_homologyZero_map_iff, Functor.comp_map]
  infer_instance

/-- `t.homologyZero` inverts every morphism of objects `≤ 0` which `t.truncGE 0` inverts. Unlike
`isIso_homologyZero_map_of_isIso_truncGE_map`, this does not need the octahedral axiom. -/
lemma isIso_homologyZero_map_of_isIso_truncGE_map_of_isLE {X Y : C} (f : X ⟶ Y) [t.IsLE X 0]
    [t.IsLE Y 0] [IsIso ((t.truncGE 0).map f)] : IsIso (t.homologyZero.map f) := by
  have e : (t.truncLE 0).map f =
      (t.truncLEι 0).app X ≫ f ≫ inv ((t.truncLEι 0).app Y) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact (t.truncLEι 0).naturality f
  rw [isIso_homologyZero_map_iff, Functor.comp_map, e, Functor.map_comp, Functor.map_comp]
  infer_instance

instance isIso_homologyZero_map_truncLEι_app (X : C) :
    IsIso (t.homologyZero.map ((t.truncLEι 0).app X)) := by
  -- Mathlib's instance for `IsIso ((t.truncLE 0).map ((t.truncLEι 0).app X))` assumes the
  -- octahedral axiom; here `(t.truncLE 0).map ((t.truncLEι 0).app X)` is itself a `truncLEι`.
  have e : (t.truncLE 0).map ((t.truncLEι 0).app X) = (t.truncLEι 0).app ((t.truncLE 0).obj X) :=
    t.to_truncLE_obj_ext (by simp)
  have : IsIso ((t.truncLE 0).map ((t.truncLEι 0).app X)) := by rw [e]; infer_instance
  exact t.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- Zeroth cohomology is zero exactly when its underlying composite truncation is zero. -/
lemma isZero_homologyZero_obj_iff (X : C) :
    IsZero (t.homologyZero.obj X) ↔ IsZero ((t.truncGELE 0 0).obj X) := by
  rw [← (t.homologyZeroCompHeartιIso.app X).isZero_iff]
  exact ⟨t.heart.ι.map_isZero,
    IsZero.of_full_of_faithful_of_isZero t.heart.ι _⟩

/-- Restricted to the heart, zeroth cohomology is naturally the identity: on an object `X` of
the heart, it is `τ_{≥0}` of the invertible truncation map `τ_{≤0} X ⟶ X`, followed by the inverse
of the invertible truncation map `X ⟶ τ_{≥0} X`. -/
noncomputable def heartιCompHomologyZeroIso :
    t.heart.ι ⋙ t.homologyZero ≅ 𝟭 t.heart.FullSubcategory :=
  NatIso.ofComponents (fun X ↦
    ObjectProperty.isoMk _ (eqToIso (t.homologyZero_obj_obj X.obj) ≪≫
      (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X.obj)) ≪≫
      (asIso ((t.truncGEπ 0).app X.obj)).symm))
    fun {X Y} f ↦ ObjectProperty.hom_ext _ (by
      simp only [Functor.comp_map, ObjectProperty.ι_map, Functor.id_map, ObjectProperty.isoMk_hom,
        ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Iso.trans_hom,
        eqToIso.hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv, homologyZero_map_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have e₁ : (t.truncLE 0).map f.hom ≫ (t.truncLEι 0).app Y.obj =
          (t.truncLEι 0).app X.obj ≫ f.hom :=
        (t.truncLEι 0).naturality f.hom
      have e₂ : (t.truncGE 0).map f.hom ≫ inv ((t.truncGEπ 0).app Y.obj) =
          inv ((t.truncGEπ 0).app X.obj) ≫ f.hom := by
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact ((t.truncGEπ 0).naturality f.hom).symm
      rw [← Functor.map_comp_assoc, e₁, Functor.map_comp_assoc, e₂])

/-- The identification with the identity on the heart is induced by the truncation maps,
transported along the underlying-object equality for zeroth cohomology. -/
@[reassoc]
lemma heartιCompHomologyZeroIso_hom_app_hom_comp (X : t.heart.FullSubcategory) :
    (t.heartιCompHomologyZeroIso.hom.app X).hom ≫ (t.truncGEπ 0).app X.obj =
      eqToHom (t.homologyZero_obj_obj X.obj) ≫
        (t.truncGE 0).map ((t.truncLEι 0).app X.obj) := by
  simp only [heartιCompHomologyZeroIso, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
    asIso_inv, eqToIso.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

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
  have h : (t.truncLE 0).map f ≫ (t.truncLEι 0).app Y = (t.truncLEι 0).app X ≫ f :=
    (t.truncLEι 0).naturality f
  simp [← reassoc_of% h, -NatTrans.naturality_assoc]

instance isIso_toHomologyZero (X : C) [t.IsLE X 0] [t.IsGE X 0] : IsIso (t.toHomologyZero X) := by
  dsimp only [toHomologyZero]
  infer_instance

/-- On the heart, the inverse of `heartιCompHomologyZeroIso` is the canonical morphism
`X ⟶ H⁰ X`. -/
@[simp]
lemma heartιCompHomologyZeroIso_inv_app_hom (X : t.heart.FullSubcategory) :
    (t.heartιCompHomologyZeroIso.inv.app X).hom = t.toHomologyZero X.obj := by
  have h : inv ((t.truncLEι 0).app X.obj) ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj X.obj) =
      (t.truncGEπ 0).app X.obj ≫ (t.truncGE 0).map (inv ((t.truncLEι 0).app X.obj)) :=
    (t.truncGEπ 0).naturality (inv ((t.truncLEι 0).app X.obj))
  simp [heartιCompHomologyZeroIso, toHomologyZero, reassoc_of% h]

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
  have h : (t.truncLE 0).map f ≫ (t.truncGEπ 0).app ((t.truncLE 0).obj Y) =
      (t.truncGEπ 0).app ((t.truncLE 0).obj X) ≫ (t.truncGE 0).map ((t.truncLE 0).map f) :=
    (t.truncGEπ 0).naturality ((t.truncLE 0).map f)
  simp [← reassoc_of% h, -NatTrans.naturality_assoc]

instance isIso_fromHomologyZero (Y : C) [t.IsLE Y 0] [t.IsGE Y 0] :
    IsIso (t.fromHomologyZero Y) := by
  dsimp only [fromHomologyZero]
  infer_instance

/-- On an object of the heart, the canonical morphisms `X ⟶ H⁰ X` and `H⁰ X ⟶ X` compose to the
identity of `X`. -/
@[reassoc (attr := simp)]
lemma toHomologyZero_fromHomologyZero (X : C) [t.IsLE X 0] [t.IsGE X 0] :
    t.toHomologyZero X ≫ t.fromHomologyZero X = 𝟙 X := by
  simp [toHomologyZero, fromHomologyZero]

/-- On an object of the heart, the canonical morphisms `H⁰ X ⟶ X` and `X ⟶ H⁰ X` compose to the
identity of `H⁰ X`. -/
@[reassoc (attr := simp)]
lemma fromHomologyZero_toHomologyZero (X : C) [t.IsLE X 0] [t.IsGE X 0] :
    t.fromHomologyZero X ≫ t.toHomologyZero X = 𝟙 (t.homologyZero.obj X).obj := by
  simp [toHomologyZero, fromHomologyZero]

/-- On the heart, `heartιCompHomologyZeroIso` is given by the canonical morphism `H⁰ X ⟶ X`. -/
@[simp]
lemma heartιCompHomologyZeroIso_hom_app_hom (X : t.heart.FullSubcategory) :
    (t.heartιCompHomologyZeroIso.hom.app X).hom = t.fromHomologyZero X.obj := by
  rw [← cancel_epi (t.toHomologyZero X.obj), t.toHomologyZero_fromHomologyZero,
    ← t.heartιCompHomologyZeroIso_inv_app_hom]
  have h := congr_arg InducedCategory.Hom.hom (t.heartιCompHomologyZeroIso.inv_hom_id_app X)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom] at h
  exact h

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

/-- **A morphism `X ⟶ Y` with `X ≤ 0` and `Y ≥ 0` is determined by `H⁰`**: it is the composite of
`X ⟶ H⁰ X`, its image `H⁰ X ⟶ H⁰ Y` under `H⁰`, and `H⁰ Y ⟶ Y`. -/
@[reassoc]
lemma toHomologyZero_homologyZero_map_hom_fromHomologyZero {X Y : C} (f : X ⟶ Y) [t.IsLE X 0]
    [t.IsGE Y 0] :
    t.toHomologyZero X ≫ (t.homologyZero.map f).hom ≫ t.fromHomologyZero Y = f := by
  -- `f` factors through `τ_{≤0} Y`, which lies in the heart.
  obtain ⟨Z, g, i, _, _, rfl⟩ :
      ∃ (Z : C) (g : X ⟶ Z) (i : Z ⟶ Y), t.IsLE Z 0 ∧ t.IsGE Z 0 ∧ g ≫ i = f :=
    ⟨_, t.liftTruncLE f 0, (t.truncLEι 0).app Y, inferInstance, inferInstance,
      t.liftTruncLE_ι f 0⟩
  simp [-homologyZero_map_hom, t.fromHomologyZero_naturality i,
    ← t.toHomologyZero_naturality_assoc g]

/-- For `X ≤ 0` and `Y ≥ 0`, the functor `H⁰` is a bijection from the morphisms `X ⟶ Y` to the
morphisms `H⁰ X ⟶ H⁰ Y`. -/
lemma homologyZero_map_bijective (X Y : C) [t.IsLE X 0] [t.IsGE Y 0] :
    Function.Bijective (t.homologyZero.map : (X ⟶ Y) → _) := by
  refine ⟨fun f g h ↦ ?_, fun g ↦ ⟨t.toHomologyZero X ≫ g.hom ≫ t.fromHomologyZero Y, ?_⟩⟩
  · rw [← t.toHomologyZero_homologyZero_map_hom_fromHomologyZero f, h,
      t.toHomologyZero_homologyZero_map_hom_fromHomologyZero]
  · -- `H⁰` sends `X ⟶ H⁰ X` to the canonical morphism `H⁰ X ⟶ H⁰ (H⁰ X)`.
    have h : t.homologyZero.map (t.toHomologyZero X) =
        ObjectProperty.homMk (t.toHomologyZero (t.homologyZero.obj X).obj) :=
      (t.homologyZeroHomEquivOfIsLE X _).injective
        (by simpa [-homologyZero_map_hom] using (t.toHomologyZero_naturality _).symm)
    refine (t.homologyZeroHomEquivOfIsGE _ Y).injective ?_
    simp [-homologyZero_map_hom, h, t.fromHomologyZero_naturality,
      t.toHomologyZero_homologyZero_map_hom_fromHomologyZero_assoc]

end IsGE

/-- Let `P` be a class of objects of the heart of `t`, closed under isomorphisms. An object `X` of
`C` is isomorphic to an object of `P` if and only if it lies in the heart and `H⁰ X` is in `P`. -/
lemma map_heart_ι_iff (P : ObjectProperty t.heart.FullSubcategory) [P.IsClosedUnderIsomorphisms]
    (X : C) : P.map t.heart.ι X ↔ t.heart X ∧ P (t.homologyZero.obj X) := by
  constructor
  · rintro ⟨Y, hY, ⟨e⟩⟩
    -- `(t.heart.ι ⋙ t.homologyZero).obj Y` is `t.homologyZero.obj (t.heart.ι.obj Y)` by definition.
    exact ⟨t.heart.prop_of_iso e (t.heart.prop_ι_obj Y),
      P.prop_of_iso ((t.heartιCompHomologyZeroIso.app Y).symm ≪≫ t.homologyZero.mapIso e) hY⟩
  · rintro ⟨hX, hP⟩
    -- `t.heart.ι.obj ⟨X, hX⟩` is `X` by definition.
    exact ⟨_, hP, ⟨t.heart.ι.mapIso (t.heartιCompHomologyZeroIso.app ⟨X, hX⟩)⟩⟩

/-- Let `s` be a t-structure for which the objects `≤ -1` for `t` are `≤ n + 1`. If `X` is `≤ 0` for
`t` and `≤ n` for `s`, then its cohomology `H⁰ X` for `t` is `≤ n` for `s`. -/
lemma isLE_homologyZero_obj {s : TStructure C} {n : ℤ} (h : t.le (-1) ≤ s.le (n + 1)) (X : C)
    [t.IsLE X 0] [s.IsLE X n] : s.IsLE (t.homologyZero.obj X).obj n := by
  -- `H⁰ X` is `τ_{≥0} X`, the cone of `τ_{<0} X ⟶ X`.
  have : s.IsLE ((t.truncLT 0).obj X) (n + 1) := ⟨h _ (t.isLE_truncLT_obj X 0 (-1)).le⟩
  have : s.IsLE ((t.truncGE 0).obj X) n := by
    simpa using s.isLE₃ _ (t.triangleLTGE_distinguished 0 X) n (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  exact s.isLE_of_iso (X := (t.truncGE 0).obj X)
    ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app X)).symm ≪≫
      (t.homologyZeroCompHeartιIso.app X).symm) n

/-- Let `s` be a t-structure for which the objects `≥ 1` for `t` are `≥ n - 1`. If `X` is `≥ 0` for
`t` and `≥ n` for `s`, then its cohomology `H⁰ X` for `t` is `≥ n` for `s`. -/
lemma isGE_homologyZero_obj {s : TStructure C} {n : ℤ} (h : t.ge 1 ≤ s.ge (n - 1)) (X : C)
    [t.IsGE X 0] [s.IsGE X n] : s.IsGE (t.homologyZero.obj X).obj n := by
  -- `H⁰ X` is `τ_{≤0} X`, the fibre of `X ⟶ τ_{≥1} X`.
  have : s.IsGE ((t.truncGE 1).obj X) (n - 1) := ⟨h _ (t.isGE_truncGE_obj X 1 1).ge⟩
  have : s.IsGE ((t.truncLE 0).obj X) n := by
    simpa using s.isGE₁ _ (t.triangleLEGE_distinguished 0 1 rfl X) n (by dsimp; infer_instance)
      (by dsimp; infer_instance)
  exact s.isGE_of_iso (X := (t.truncLE 0).obj X)
    (asIso ((t.truncGEπ 0).app ((t.truncLE 0).obj X)) ≪≫
      (t.homologyZeroCompHeartιIso.app X).symm) n

section Homological

variable [IsTriangulated C]

/-- `t.homologyZero` inverts every morphism which `t.truncGE 0` inverts. -/
lemma isIso_homologyZero_map_of_isIso_truncGE_map {X Y : C} (f : X ⟶ Y)
    [IsIso ((t.truncGE 0).map f)] : IsIso (t.homologyZero.map f) := by
  rw [isIso_homologyZero_map_iff, NatIso.isIso_map_iff (t.truncGELEIsoLEGE 0 0), Functor.comp_map]
  infer_instance

instance isIso_homologyZero_map_truncGEπ_app (X : C) :
    IsIso (t.homologyZero.map ((t.truncGEπ 0).app X)) :=
  t.isIso_homologyZero_map_of_isIso_truncGE_map _

omit [IsTriangulated C] in
/-- The case of `mono_homologyZero_map_mor₁_of_isGE` where all three vertices are `≥ 0`: then
`t.homologyZero` agrees with `t.truncLE 0`, and morphisms from an object of the heart to
`(t.truncLE 0).obj X` are morphisms to `X`. -/
private lemma mono_homologyZero_map_mor₁_of_isGE_of_isGE (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : t.IsGE T.obj₁ 0) (h₃ : t.IsGE T.obj₃ 0) :
    Mono (t.homologyZero.map T.mor₁) := by
  have := t.isGE₂ T hT 0 h₁ h₃
  refine Preadditive.mono_of_cancel_zero _ fun {W} φ hφ ↦
    (t.homologyZeroHomEquivOfIsGE W T.obj₁).injective ?_
  -- `φ` corresponds to the morphism `ψ : W ⟶ T.obj₁`, which `T.mor₁` kills.
  let ψ : W.obj ⟶ T.obj₁ := t.homologyZeroHomEquivOfIsGE W T.obj₁ φ
  have hψ : ψ ≫ T.mor₁ = 0 := by
    have h : φ.hom ≫ (t.homologyZero.map T.mor₁).hom = 0 :=
      by simpa [-homologyZero_map_hom] using congr_arg (·.hom) hφ
    simp only [ψ, homologyZeroHomEquivOfIsGE_apply, Category.assoc,
      ← t.fromHomologyZero_naturality, reassoc_of% h, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) ψ hψ
  have : t.IsGE T.invRotate.obj₁ 1 := t.isGE_shift T.obj₃ 0 (-1) 1
  have hψ' : ψ = 0 := by rw [hg, t.zero g 0 1, zero_comp]
  rw [t.homologyZeroHomEquivOfIsGE_apply T.obj₁ 0, ObjectProperty.zero_hom, zero_comp]
  exact hψ'

/-- If `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is a distinguished triangle with `Z` in `t.ge 0`, then
`H⁰ X ⟶ H⁰ Y` is a monomorphism. -/
lemma mono_homologyZero_map_mor₁_of_isGE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₃ : t.IsGE T.obj₃ 0) : Mono (t.homologyZero.map T.mor₁) := by
  -- Since `T.obj₃ ≥ 0`, the truncations `τ_{<0}` of `T.obj₁` and `T.obj₂` agree, and the
  -- octahedral axiom gives a distinguished triangle `τ_{≥0} X ⟶ τ_{≥0} Y ⟶ Z ⟶ …`.
  have := t.isIso₁_truncLT_map_of_isGE T hT 0 h₃
  have h₁₃ : Triangle.mk ((t.truncLTι 0).app T.obj₁ ≫ T.mor₁) ((t.truncGEπ 0).app T.obj₂)
      ((t.truncGEδLT 0).app T.obj₂ ≫ (inv ((t.truncLT 0).map T.mor₁))⟦(1 : ℤ)⟧') ∈
        distTriang C :=
    isomorphic_distinguished _ (t.triangleLTGE_distinguished 0 T.obj₂) _
      (Triangle.isoMk _ _ (asIso ((t.truncLT 0).map T.mor₁)) (Iso.refl _) (Iso.refl _))
  let o := someOctahedron rfl (t.triangleLTGE_distinguished 0 T.obj₁) hT h₁₃
  have : Mono (t.homologyZero.map o.m₁) :=
    t.mono_homologyZero_map_mor₁_of_isGE_of_isGE _ o.mem (by dsimp; infer_instance) h₃
  have e : t.homologyZero.map T.mor₁ ≫ t.homologyZero.map ((t.truncGEπ 0).app T.obj₂) =
      t.homologyZero.map ((t.truncGEπ 0).app T.obj₁) ≫ t.homologyZero.map o.m₁ := by
    rw [← Functor.map_comp, ← Functor.map_comp, o.comm₁]
  exact mono_of_mono_fac e

/-- The case of `isHomological_homologyZero` where `X` and `Y` are `≤ 0`: then
`t.homologyZero` agrees with `t.truncGE 0`, and morphisms from `(t.truncGE 0).obj X` to an object
of the heart are morphisms from `X`. -/
private lemma exact_homologyZero_of_isLE_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) (h₂ : t.IsLE T.obj₂ 0) :
    ((shortComplexOfDistTriangle T hT).map t.homologyZero).Exact := by
  set S := (shortComplexOfDistTriangle T hT).map t.homologyZero
  -- We show that the cokernel projection of `S.f` factors through `S.g`.
  rw [ShortComplex.exact_iff_mono_cokernel_desc]
  have : t.IsLE T.obj₃ 0 := t.isLE₃ _ hT 0 (t.isLE_of_le T.obj₁ 0 (0 + 1)) h₂
  let c : (t.homologyZero.obj T.obj₂).obj ⟶ (cokernel S.f).obj := (cokernel.π S.f).hom
  have hc : (t.homologyZero.map T.mor₁).hom ≫ c = 0 := by
    have h := congr_arg (·.hom) (cokernel.condition S.f)
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.zero_hom] at h
    -- `S.f` is `t.homologyZero.map T.mor₁` by the definition of `S`.
    exact h
  let p : T.obj₂ ⟶ (cokernel S.f).obj := t.toHomologyZero T.obj₂ ≫ c
  have hp : T.mor₁ ≫ p = 0 := by
    simp only [p, reassoc_of% t.toHomologyZero_naturality T.mor₁, hc, comp_zero]
  obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ T hT p hp
  let r : t.homologyZero.obj T.obj₃ ⟶ cokernel S.f :=
    (t.homologyZeroHomEquivOfIsLE T.obj₃ _).symm q
  have hr : S.g ≫ r = cokernel.π S.f := by
    refine (t.homologyZeroHomEquivOfIsLE T.obj₂ _).injective ?_
    simp only [homologyZeroHomEquivOfIsLE_apply, ObjectProperty.FullSubcategory.comp_hom, S,
      ShortComplex.map_g, shortComplexOfDistTriangle_g]
    rw [← reassoc_of% t.toHomologyZero_naturality T.mor₂,
      toHomologyZero_homologyZeroHomEquivOfIsLE_symm_apply_hom]
    exact hq.symm
  have : cokernel.desc S.f S.g S.zero ≫ r = 𝟙 _ := by
    refine coequalizer.hom_ext ?_
    simp [hr]
  have : IsSplitMono (cokernel.desc S.f S.g S.zero) := IsSplitMono.mk' ⟨r, this⟩
  infer_instance

/-- The case of `isHomological_homologyZero` where `X` is in `t.le 0`. -/
private lemma exact_homologyZero_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) :
    ((shortComplexOfDistTriangle T hT).map t.homologyZero).Exact := by
  -- The octahedral axiom for `X ⟶ τ_{≤0} Y ⟶ Y` gives a distinguished triangle
  -- `X ⟶ τ_{≤0} Y ⟶ Z' ⟶ X⟦1⟧` with vertices `≤ 0`, and a morphism `Z' ⟶ Z` which
  -- `τ_{≤0}` inverts.
  obtain ⟨Z', v, w, h₁₂⟩ := distinguished_cocone_triangle (t.liftTruncLE T.mor₁ 0)
  let o := someOctahedron (t.liftTruncLE_ι T.mor₁ 0) h₁₂ (t.triangleLEGT_distinguished 0 T.obj₂)
    hT
  have : t.IsLE Z' 0 :=
    t.isLE₃ _ h₁₂ 0 (t.isLE_of_le T.obj₁ 0 (0 + 1)) (by dsimp; infer_instance)
  have : IsIso ((t.truncLE 0).map o.m₁) := t.isIso₁_truncLE_map_of_isGE _ o.mem 0 1 rfl
    (by dsimp; exact t.isGE_truncGT_obj _ 0 1)
  have : IsIso (t.homologyZero.map o.m₁) := t.isIso_homologyZero_map_of_isIso_truncLE_map _
  let φ : (shortComplexOfDistTriangle _ h₁₂).map t.homologyZero ⟶
      (shortComplexOfDistTriangle T hT).map t.homologyZero :=
    { τ₁ := 𝟙 _
      τ₂ := t.homologyZero.map ((t.truncLEι 0).app T.obj₂)
      τ₃ := t.homologyZero.map o.m₁
      comm₁₂ := by simp [← Functor.map_comp]
      comm₂₃ := by simp [← Functor.map_comp, o.comm₁] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (t.exact_homologyZero_of_isLE_of_isLE _ h₁₂ h₁ (by dsimp; infer_instance))

/-- **The zeroth cohomology functor of a `t`-structure is homological** ([BBD][bbd-1982],
Théorème 1.3.6): it sends a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` to an exact sequence
`H⁰ X ⟶ H⁰ Y ⟶ H⁰ Z` of the abelian heart. -/
instance isHomological_homologyZero : t.homologyZero.IsHomological where
  exact T hT := by
    -- The octahedral axiom for `τ_{≤0} X ⟶ X ⟶ Y` gives distinguished triangles
    -- `τ_{≤0} X ⟶ Y ⟶ Y' ⟶ …`, to which `exact_homologyZero_of_isLE` applies, and
    -- `τ_{>0} X ⟶ Y' ⟶ Z ⟶ …`, whose rotation shows that `H⁰ Y' ⟶ H⁰ Z` is a monomorphism.
    obtain ⟨Y', v, w, h₁₃⟩ :=
      distinguished_cocone_triangle ((t.truncLEι 0).app T.obj₁ ≫ T.mor₁)
    let o := someOctahedron rfl (t.triangleLEGT_distinguished 0 T.obj₁) hT h₁₃
    have : t.IsGE ((t.truncGT 0).obj T.obj₁) 1 := t.isGE_truncGT_obj _ 0 1
    have : Mono (t.homologyZero.map o.m₃) :=
      t.mono_homologyZero_map_mor₁_of_isGE _ (rot_of_distTriang _ o.mem)
        (by dsimp; exact t.isGE_shift _ 1 1 0)
    let φ : (shortComplexOfDistTriangle _ h₁₃).map t.homologyZero ⟶
        (shortComplexOfDistTriangle T hT).map t.homologyZero :=
      { τ₁ := t.homologyZero.map ((t.truncLEι 0).app T.obj₁)
        τ₂ := 𝟙 _
        τ₃ := t.homologyZero.map o.m₃
        comm₁₂ := by simp
        comm₂₃ := by simp [← Functor.map_comp, o.comm₃] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
      (t.exact_homologyZero_of_isLE _ h₁₃ (by dsimp; infer_instance))

/-- If `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is a distinguished triangle with `X` in `t.le 0`, then
`H⁰ Y ⟶ H⁰ Z` is an epimorphism. -/
lemma epi_homologyZero_map_mor₂_of_isLE (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : t.IsLE T.obj₁ 0) : Epi (t.homologyZero.map T.mor₂) := by
  -- In the exact sequence `H⁰ Y ⟶ H⁰ Z ⟶ H⁰ (X⟦1⟧)` of the rotated triangle, the last object
  -- is zero because `X⟦1⟧` is in `t.le (-1)`.
  have : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) := t.isLE_shift T.obj₁ 0 1 (-1)
  have hZ : IsZero (t.homologyZero.obj (T.obj₁⟦(1 : ℤ)⟧)).obj := by
    rw [homologyZero_obj_obj, truncGELE, Functor.comp_obj]
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by lia) _
  exact (t.homologyZero.map_distinguished_exact _ (rot_of_distTriang _ hT)).epi_f
    (ObjectProperty.hom_ext _ (hZ.eq_of_tgt _ _))

end Homological

end CategoryTheory.Triangulated.TStructure
