/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.CategoryTheory.Monoidal.EqToHom
public import TauCeti.CategoryTheory.Monoidal.Subcategory
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Functorial pullback of line bundles

Pulling back an invertible sheaf along an identity morphism leaves it unchanged, and pullback
along a composite agrees with successive pullback. These comparisons make the pullback operation
on isomorphism classes of line bundles contravariantly functorial. Pullback also preserves the
class of the trivial line bundle (`LineBundleClass.pullback_one`), through
the comparison `Scheme.Modules.pullbackObjUnitIso : f^* 𝒪_Y ≅ 𝒪_X`, and tensor products of line
bundles (`LineBundleClass.pullback_mul`), through the tensor comparison
`InvertibleSheaf.pullbackTensorProductIso : f^*(L ⊗ K) ≅ f^*L ⊗ f^*K`. On underlying sheaves this
is the oplax tensor comparison `δ` of module pullback, read through canonical identifications of
its source and target: on the source, the transport along `InvertibleSheaf.pullback_obj_obj` and
the pullback of `InvertibleSheaf.tensorProductObjIso L K`; on the target, the transports along
`InvertibleSheaf.pullback_obj_obj` on both factors and the inverse of `tensorProductObjIso`. The
comparison `δ` is the field `Functor.OplaxMonoidal.δ` of Mathlib's oplax monoidal functors, for
Tau Ceti's oplax monoidal structure `Scheme.Modules.pullbackOplaxMonoidal` on module pullback; it
is invertible for arbitrary module sheaves (`Scheme.Modules.isIso_pullback_δ`). So pullback is a
homomorphism of Picard groups (`LineBundleClass.pullbackHom`), as needed for the Picard functor
`T ↦ Pic(X_T)`, a `ℤ`-linear map on the additively written Picard groups
(`AlgebraicGeometry.Scheme.Hom.picardPullbackLinearMap`), and an isomorphism of schemes induces
an equivalence of categories of line bundles (`InvertibleSheaf.pullbackEquiv`) and a group
isomorphism of Picard groups (`LineBundleClass.pullbackEquiv`). Pullback of line bundles commutes
with the inclusion into quasicoherent sheaves (`InvertibleSheaf.pullbackToQuasicoherentIso`).
A class that is trivial on every residue fibre of a morphism is trivial on every field-valued fibre
(`LineBundleClass.pullback_eq_one_of_fiberwise_trivial`). A class trivial on the inverse image of a
morphism `s` is trivial along every morphism lying over `s`
(`LineBundleClass.pullback_eq_one_of_comp_eq`).

The functor `lineBundleClassFunctor : Schemeᵒᵖ ⥤ CommGrpCat` packages these Picard groups.
Its values are groups of line-bundle classes, and `lineBundleClassFunctor_map_apply`
computes its maps as pullback.

The identity and composition comparisons are restrictions of Mathlib's
`Scheme.Modules.pullbackId` and `Scheme.Modules.pullbackComp`. The tensor comparison is natural
with respect to isomorphisms in either factor, transported by `tensorProductCongrLeft` and
`tensorProductCongrRight` (`InvertibleSheaf.pullbackTensorProductIso_hom_naturality_left` and
`InvertibleSheaf.pullbackTensorProductIso_hom_naturality_right`), and compatible with the identity
and composition comparisons (`InvertibleSheaf.pullbackTensorProductIso_id` and
`InvertibleSheaf.pullbackTensorProductIso_comp`), through Tau Ceti's identities
`Scheme.Modules.pullback_id_δ` and `Scheme.Modules.pullback_comp_δ` of module pullback.

Pullback of line bundles is moreover a strong symmetric monoidal functor
(`InvertibleSheaf.pullbackBraided`) for the symmetric monoidal structure of `InvertibleSheaf X`
inherited from `X.Modules`. Its structure is that of the strong symmetric monoidal pullback of
quasicoherent sheaves to all modules, along the
inclusion `InvertibleSheaf.toQuasicoherent` of line bundles into quasicoherent sheaves. Its tensor
comparison is `pullbackTensorProductIso`, read through `tensorProductIsoTensor`
(`InvertibleSheaf.pullback_μIso`), and on underlying sheaves its comparisons are those of module
pullback (`InvertibleSheaf.pullback_δ_hom`, `InvertibleSheaf.pullback_η_hom` and their inverses).
The identity and composition comparisons `pullbackId` and `pullbackComp` are monoidal natural
isomorphisms (`InvertibleSheaf.isMonoidal_pullbackId_hom` and
`InvertibleSheaf.isMonoidal_pullbackComp_hom`), and so are `pullbackCompIsoOfEq` and the comparison
`InvertibleSheaf.toFiniteLocallyFreeCompPullbackIso` with pullback of finite locally free sheaves.
The two combine to `InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfEq`, the comparison along a
commutative triangle on the underlying finite locally free sheaves. For a commutative square
`g ≫ q = q' ≫ v` this gives `InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfCommSq`, the
comparison `g^* q^* L ≅ q'^* v^* L`. It is compatible with pasting of squares
(`InvertibleSheaf.pullbackToFiniteLocallyFreeCompIsoOfCommSq_horiz_comp_hom_app`).

These comparisons are coherent (`InvertibleSheaf.pullbackComp_assoc`,
`InvertibleSheaf.pullbackComp_comp_id` and `InvertibleSheaf.pullbackComp_id_comp`, from the
coherence of module pullback). `InvertibleSheaf.pullbackCompIsoOfEq` is the composition comparison
along a commutative triangle `f ≫ g = h`, for which coherence needs no transport along equalities of
morphisms. The comparison `InvertibleSheaf.pullbackTrivialIso : f^* 𝒪_Y ≅ 𝒪_X` is compatible with
identities and composites. Via that comparison,
`InvertibleSheaf.trivialHomEquivSections_pullback_comp` identifies the map from the
trivial line obtained by pullback and postcomposition with the corresponding operation
on global sections.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable {W X Y Z : Scheme.{u}}

/-- Pullback of a line bundle along the identity morphism is naturally isomorphic to the
original line bundle. -/
def pullbackId (X : Scheme.{u}) : pullback (𝟙 X) ≅ 𝟭 (InvertibleSheaf X) :=
  NatIso.ofComponents (fun L ↦
    ObjectProperty.isoMk (SheafOfModules.isInvertible X)
      ((eqToIso (pullback_obj_obj (𝟙 X) L)) ≪≫
        (Scheme.Modules.pullbackId X).app L.obj)) (by
    intro L K f
    apply ObjectProperty.hom_ext
    simp [ObjectProperty.isoMk, ObjectProperty.homMk, pullback_map,
      Category.assoc, (Scheme.Modules.pullbackId X).hom.naturality f.hom])

/-- On underlying modules, the identity comparison is Mathlib's pullback identity comparison. -/
@[simp]
theorem pullbackId_hom_app_hom (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((pullbackId X).hom.app L).hom =
      eqToHom (pullback_obj_obj (𝟙 X) L) ≫ (Scheme.Modules.pullbackId X).hom.app L.obj := by
  simp only [pullbackId, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse identity comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackId_inv_app_hom (X : Scheme.{u}) (L : InvertibleSheaf X) :
    ((pullbackId X).inv.app L).hom =
      (Scheme.Modules.pullbackId X).inv.app L.obj ≫ eqToHom (pullback_obj_obj (𝟙 X) L).symm := by
  simp only [pullbackId, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv]

/-- The underlying module of successive line-bundle pullbacks is the corresponding successive
module pullback. -/
private lemma pullbackComp_obj_obj (f : X ⟶ Y) (g : Y ⟶ Z) (L : InvertibleSheaf Z) :
    ((pullback g ⋙ pullback f).obj L).obj =
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj L.obj :=
  (pullback_obj_obj f ((pullback g).obj L)).trans
    (congrArg (Scheme.Modules.pullback f).obj (pullback_obj_obj g L))

/-- Pullback along a composite is naturally isomorphic to successive pullback of line
bundles. -/
def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun L ↦
    ObjectProperty.isoMk (SheafOfModules.isInvertible X)
      ((eqToIso (pullbackComp_obj_obj f g L)) ≪≫
        (Scheme.Modules.pullbackComp f g).app L.obj ≪≫
        eqToIso (pullback_obj_obj (f ≫ g) L).symm)) (by
    intro L K φ
    apply ObjectProperty.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.isoMk_hom,
      Iso.trans_hom, eqToIso.hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
      pullback_map, Functor.map_comp, Category.assoc, ObjectProperty.homMk_hom,
      eqToHom_trans_assoc, eqToHom_refl, eqToHom_map, eqToHom_trans,
      Category.id_comp]
    -- The outer transports are shared; regroup inside them to apply module-pullback naturality.
    conv_lhs =>
      enter [2]
      rw [← Category.assoc]
    have h := (Scheme.Modules.pullbackComp f g).hom.naturality φ.hom
    simp only [Functor.comp_map] at h
    rw [h]
    simp only [Category.assoc])

/-- The composition comparison on underlying modules is Mathlib's module pullback comparison. -/
@[simp]
theorem pullbackComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) :
    ((pullbackComp f g).hom.app L).hom = (Scheme.Modules.pullbackComp f g).hom.app L.obj := by
  simp only [pullbackComp, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]
  let k := (Scheme.Modules.pullbackComp f g).hom.app L.obj
  -- Full-subcategory pullback retains the ambient objects, so both transports are identities.
  change 𝟙 _ ≫ k ≫ 𝟙 _ = k
  simp

/-- The inverse composition comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) :
    ((pullbackComp f g).inv.app L).hom = (Scheme.Modules.pullbackComp f g).inv.app L.obj := by
  simp only [pullbackComp, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv, Category.assoc]
  let k := (Scheme.Modules.pullbackComp f g).inv.app L.obj
  -- Full-subcategory pullback retains the ambient objects, so both transports are identities.
  change 𝟙 _ ≫ k ≫ 𝟙 _ = k
  simp

-- Expose `pullback_obj_obj` so the three underlying module pullbacks associate without transports.
attribute [local implicit_reducible] pullback in
/-- Pullback of line bundles is associative: the two ways of comparing the pullback along a
triple composite with the successive pullbacks agree, up to the equality `f ≫ g ≫ h = (f ≫ g) ≫ h`.
On underlying modules this is Mathlib's `Scheme.Modules.pseudofunctor_associativity`. -/
@[reassoc]
theorem pullbackComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (L : InvertibleSheaf Z) :
    (pullbackComp f (g ≫ h)).inv.app L ≫ (pullback f).map ((pullbackComp g h).inv.app L) ≫
      (pullbackComp f g).hom.app ((pullback h).obj L) ≫ (pullbackComp (f ≫ g) h).hom.app L =
    eqToHom (by simp) := by
  apply ObjectProperty.hom_ext
  have H := congrArg (fun t ↦ t.app L.obj) (Scheme.Modules.pseudofunctor_associativity f g h)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at H
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackComp_hom_app_hom,
    pullbackComp_inv_app_hom, pullback_map, ObjectProperty.eqToHom_hom]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  exact H

-- Expose `pullback_obj_obj` to match the source of the module left unitality comparison.
attribute [local implicit_reducible] pullback in
/-- Pullback of line bundles along `f ≫ 𝟙 Y`: the composition comparison followed by the identity
comparison of the inner pullback is the identity, up to the equality `f ≫ 𝟙 Y = f`. -/
@[reassoc]
theorem pullbackComp_comp_id (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (pullbackComp f (𝟙 Y)).inv.app L ≫ (pullback f).map ((pullbackId Y).hom.app L) =
      eqToHom (by simp) := by
  apply ObjectProperty.hom_ext
  have H := congrArg (fun t ↦ t.app L.obj) (Scheme.Modules.pseudofunctor_left_unitality f)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at H
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackComp_inv_app_hom,
    pullback_map, pullbackId_hom_app_hom, ObjectProperty.eqToHom_hom]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans H

-- Expose `pullback_obj_obj` to match the source of the module right unitality comparison.
attribute [local implicit_reducible] pullback in
/-- Pullback of line bundles along `𝟙 X ≫ f`: the composition comparison followed by the identity
comparison of the outer pullback is the identity, up to the equality `𝟙 X ≫ f = f`. -/
@[reassoc]
theorem pullbackComp_id_comp (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (pullbackComp (𝟙 X) f).inv.app L ≫ (pullbackId X).hom.app ((pullback f).obj L) =
      eqToHom (by simp) := by
  apply ObjectProperty.hom_ext
  have H := congrArg (fun t ↦ t.app L.obj) (Scheme.Modules.pseudofunctor_right_unitality f)
  simp only [NatTrans.comp_app, Functor.rightUnitor_hom_app, Functor.whiskerLeft_app,
    eqToHom_app] at H
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackComp_inv_app_hom,
    pullbackId_hom_app_hom, ObjectProperty.eqToHom_hom]
  simp only [eqToHom_refl, Category.id_comp]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans H

/-- The composition comparison of pullback of line bundles along a commutative triangle
`f ≫ g = h`. -/
def pullbackCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    pullback g ⋙ pullback f ≅ pullback h :=
  pullbackComp f g ≪≫ eqToIso (congrArg pullback w)

/-- Defining formula of `pullbackCompIsoOfEq`. -/
theorem pullbackCompIsoOfEq_def {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    pullbackCompIsoOfEq w = pullbackComp f g ≪≫ eqToIso (congrArg pullback w) :=
  (rfl)

/-- The components of `pullbackCompIsoOfEq` are those of `pullbackComp`, followed by the transport
along `f ≫ g = h`. -/
@[simp]
theorem pullbackCompIsoOfEq_hom_app {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (L : InvertibleSheaf Z) :
    (pullbackCompIsoOfEq w).hom.app L =
      (pullbackComp f g).hom.app L ≫ eqToHom (by rw [w]) := by
  simp [pullbackCompIsoOfEq_def, eqToHom_app]

/-- The inverse components of `pullbackCompIsoOfEq` are the transport along `f ≫ g = h`, followed
by those of the inverse of `pullbackComp`. -/
@[simp]
theorem pullbackCompIsoOfEq_inv_app {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (L : InvertibleSheaf Z) :
    (pullbackCompIsoOfEq w).inv.app L =
      eqToHom (by rw [w]) ≫ (pullbackComp f g).inv.app L := by
  simp [pullbackCompIsoOfEq_def, eqToHom_app]

/-- For the triangle `f ≫ g = f ≫ g`, the comparison `pullbackCompIsoOfEq` is `pullbackComp`. -/
@[simp]
theorem pullbackCompIsoOfEq_rfl (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackCompIsoOfEq (rfl : f ≫ g = f ≫ g) = pullbackComp f g := by
  simp [pullbackCompIsoOfEq_def]

/-- On underlying modules, the transport between the pullbacks along equal morphisms is Mathlib's
`Scheme.Modules.pullbackCongr`. -/
theorem eqToHom_app_pullback_hom {f g : X ⟶ Y} (w : f = g) (L : InvertibleSheaf Y) :
    ((eqToHom (congrArg pullback w)).app L).hom =
      (Scheme.Modules.pullbackCongr w).hom.app L.obj := by
  subst w
  simp only [eqToHom_refl, NatTrans.id_app, ObjectProperty.FullSubcategory.id_hom,
    Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom]
  -- The two identities are stated in `X.Modules` and in the unfolded sheaf category.
  rfl

-- Expose `pullback_obj_obj` so that the underlying morphism of a pullback composes with the
-- comparison of module pullback.
attribute [local implicit_reducible] pullback in
/-- Conjugating the pullback of a morphism `b` of line bundles by `pullbackCompIsoOfEq` gives `a`
exactly when conjugating the underlying morphism of modules by the composition comparison of module
pullback gives the morphism of modules underlying `a`. -/
theorem pullbackCompIsoOfEq_conj_eq_iff {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    {L K : InvertibleSheaf Z} (b : (pullback g).obj L ⟶ (pullback g).obj K)
    (a : (pullback h).obj L ⟶ (pullback h).obj K) :
    (pullbackCompIsoOfEq w).inv.app L ≫ (pullback f).map b ≫ (pullbackCompIsoOfEq w).hom.app K = a ↔
      let e := Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr w
      e.inv.app L.obj ≫ ((pullback f).map b).hom ≫ e.hom.app K.obj = a.hom := by
  subst w
  rw [ObjectProperty.hom_ext_iff]
  simp only [pullbackCompIsoOfEq_rfl, ObjectProperty.FullSubcategory.comp_hom,
    pullbackComp_hom_app_hom, pullbackComp_inv_app_hom, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.trans_refl]

/-- For the triangle `𝟙 X ≫ g = g`, the comparison `pullbackCompIsoOfEq` is the identity
comparison `pullbackId`. -/
@[simp]
theorem pullbackCompIsoOfEq_id (g : X ⟶ Y) (L : InvertibleSheaf Y) :
    (pullbackCompIsoOfEq (Category.id_comp g)).app L = (pullbackId X).app ((pullback g).obj L) := by
  ext1
  rw [← cancel_epi ((pullbackComp (𝟙 X) g).inv.app L), Iso.app_hom, Iso.app_hom,
    pullbackComp_id_comp]
  simp

/-- The comparisons `pullbackCompIsoOfEq` of two adjacent commutative triangles compose: comparing
`f^*g^*h^*L` with the pullback along the composite `l` in two steps through `k = g ≫ h` agrees with
comparing in two steps through `f ≫ g`. -/
theorem pullbackCompIsoOfEq_comp {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z} {l : W ⟶ Z}
    (w : g ≫ h = k) (w' : f ≫ k = l) (L : InvertibleSheaf Z) :
    (pullback f).mapIso ((pullbackCompIsoOfEq w).app L) ≪≫ (pullbackCompIsoOfEq w').app L =
      (pullbackComp f g).app ((pullback h).obj L) ≪≫
        (pullbackCompIsoOfEq (by rw [Category.assoc, w, w'] : (f ≫ g) ≫ h = l)).app L := by
  subst w w'
  ext1
  simp [← cancel_epi ((pullback f).map ((pullbackComp g h).inv.app L)),
    ← cancel_epi ((pullbackComp f (g ≫ h)).inv.app L), pullbackComp_assoc_assoc,
    ← Functor.map_comp_assoc]

/-- The form of `pullbackCompIsoOfEq_comp` for morphisms. -/
@[reassoc]
theorem pullbackCompIsoOfEq_comp_hom_app {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {k : X ⟶ Z} {l : W ⟶ Z}
    (w : g ≫ h = k) (w' : f ≫ k = l) (L : InvertibleSheaf Z) :
    (pullback f).map ((pullbackCompIsoOfEq w).hom.app L) ≫ (pullbackCompIsoOfEq w').hom.app L =
      (pullbackComp f g).hom.app ((pullback h).obj L) ≫
        (pullbackCompIsoOfEq (by rw [Category.assoc, w, w'] : (f ≫ g) ≫ h = l)).hom.app L :=
  congrArg Iso.hom (pullbackCompIsoOfEq_comp w w' L)

/-- **Pullback commutes with tensor products of line bundles**: `f^*(L ⊗ K) ≅ f^*L ⊗ f^*K`. On
underlying sheaves it is the oplax tensor comparison `δ` of module pullback, which is invertible
for arbitrary module sheaves (`Scheme.Modules.isIso_pullback_δ`), preceded by the transport along
`pullback_obj_obj` and the pullback of `tensorProductObjIso L K`, and followed by the transports
along `pullback_obj_obj` on both factors and the inverse of `tensorProductObjIso` of the
pulled-back line bundles. -/
def pullbackTensorProductIso (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    (pullback f).obj (tensorProduct L K) ≅
      tensorProduct ((pullback f).obj L) ((pullback f).obj K) :=
  ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj f (tensorProduct L K)) ≪≫
      (Scheme.Modules.pullback f).mapIso (tensorProductObjIso L K) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj K.obj) ≪≫
      (eqToIso (pullback_obj_obj f L).symm ⊗ᵢ eqToIso (pullback_obj_obj f K).symm) ≪≫
      (tensorProductObjIso ((pullback f).obj L) ((pullback f).obj K)).symm)

/-- On underlying sheaves, `pullbackTensorProductIso` is the tensor comparison of module
pullback, read through `tensorProductObjIso` on both sides. -/
@[simp]
lemma pullbackTensorProductIso_hom_hom (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    (pullbackTensorProductIso f L K).hom.hom =
      eqToHom (pullback_obj_obj f (tensorProduct L K)) ≫
        (Scheme.Modules.pullback f).map (tensorProductObjIso L K).hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj K.obj ≫
        (eqToHom (pullback_obj_obj f L).symm ⊗ₘ eqToHom (pullback_obj_obj f K).symm) ≫
        (tensorProductObjIso ((pullback f).obj L) ((pullback f).obj K)).inv := by
  simp [pullbackTensorProductIso]

/-- On underlying sheaves, the inverse of `pullbackTensorProductIso` is the inverse of the tensor
comparison of module pullback, read through `tensorProductObjIso` on both sides. -/
@[simp]
lemma pullbackTensorProductIso_inv_hom (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    (pullbackTensorProductIso f L K).inv.hom =
      (tensorProductObjIso ((pullback f).obj L) ((pullback f).obj K)).hom ≫
        (eqToHom (pullback_obj_obj f L) ⊗ₘ eqToHom (pullback_obj_obj f K)) ≫
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj K.obj) ≫
        (Scheme.Modules.pullback f).map (tensorProductObjIso L K).inv ≫
        eqToHom (pullback_obj_obj f (tensorProduct L K)).symm := by
  simp [pullbackTensorProductIso]

/-- Postcomposing `pullbackTensorProductIso` with `tensorProductObjIso` removes the identification
of the target: the result is the tensor comparison `δ` of module pullback, still preceded by the
identification of the source (the transport along `pullback_obj_obj` and the pullback of
`tensorProductObjIso L K`) and followed by the transports along `pullback_obj_obj` on both
factors. -/
@[reassoc]
lemma pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom (f : X ⟶ Y)
    (L K : InvertibleSheaf Y) :
    (pullbackTensorProductIso f L K).hom.hom ≫
        (tensorProductObjIso ((pullback f).obj L) ((pullback f).obj K)).hom =
      eqToHom (pullback_obj_obj f (tensorProduct L K)) ≫
        (Scheme.Modules.pullback f).map (tensorProductObjIso L K).hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) L.obj K.obj ≫
        (eqToHom (pullback_obj_obj f L).symm ⊗ₘ eqToHom (pullback_obj_obj f K).symm) := by
  simp [pullbackTensorProductIso_hom_hom]

/-- `pullbackTensorProductIso` is natural with respect to isomorphisms in the first factor,
transported through the tensor product by `tensorProductCongrLeft`. -/
@[reassoc]
lemma pullbackTensorProductIso_hom_naturality_left (f : X ⟶ Y)
    {L L' : InvertibleSheaf Y} (e : L ≅ L') (K : InvertibleSheaf Y) :
    (pullback f).map (tensorProductCongrLeft (K := K) e).hom ≫
        (pullbackTensorProductIso f L' K).hom =
      (pullbackTensorProductIso f L K).hom ≫
        (tensorProductCongrLeft (K := (pullback f).obj K) ((pullback f).mapIso e)).hom := by
  apply ObjectProperty.hom_ext
  rw [← cancel_mono (tensorProductObjIso ((pullback f).obj L') ((pullback f).obj K)).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom,
    tensorProductCongrLeft_hom_hom_comp_tensorProductObjIso_hom,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom_assoc, pullback_map,
    Functor.mapIso_hom]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc, ← Functor.map_comp_assoc,
    tensorProductCongrLeft_hom_hom_comp_tensorProductObjIso_hom]
  rw [Functor.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
    whiskerRight_comp_tensorHom_eqToHom (pullback_obj_obj f L).symm]

/-- `pullbackTensorProductIso` is natural with respect to isomorphisms in the second factor,
transported through the tensor product by `tensorProductCongrRight`. -/
@[reassoc]
lemma pullbackTensorProductIso_hom_naturality_right (f : X ⟶ Y)
    (L : InvertibleSheaf Y) {K K' : InvertibleSheaf Y} (e : K ≅ K') :
    (pullback f).map (tensorProductCongrRight (L := L) e).hom ≫
        (pullbackTensorProductIso f L K').hom =
      (pullbackTensorProductIso f L K).hom ≫
        (tensorProductCongrRight (L := (pullback f).obj L) ((pullback f).mapIso e)).hom := by
  apply ObjectProperty.hom_ext
  rw [← cancel_mono (tensorProductObjIso ((pullback f).obj L) ((pullback f).obj K')).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom,
    tensorProductCongrRight_hom_hom_comp_tensorProductObjIso_hom,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom_assoc, pullback_map,
    Functor.mapIso_hom]
  simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc, ← Functor.map_comp_assoc,
    tensorProductCongrRight_hom_hom_comp_tensorProductObjIso_hom]
  rw [Functor.map_comp_assoc, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    whiskerLeft_comp_tensorHom_eqToHom _ (pullback_obj_obj f K).symm]

/-- Along the identity, `pullbackTensorProductIso` followed by the identity comparisons
`pullbackId` on both factors is the identity comparison of the tensor product. -/
lemma pullbackTensorProductIso_id (L K : InvertibleSheaf X) :
    (pullbackTensorProductIso (𝟙 X) L K).hom ≫
        (tensorProductCongrLeft (L' := L) ((pullbackId X).app L)).hom ≫
        (tensorProductCongrRight (K' := K) ((pullbackId X).app K)).hom =
      (pullbackId X).hom.app (tensorProduct L K) := by
  apply ObjectProperty.hom_ext
  rw [← cancel_mono (tensorProductObjIso L K).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    tensorProductCongrRight_hom_hom_comp_tensorProductObjIso_hom,
    tensorProductCongrLeft_hom_hom_comp_tensorProductObjIso_hom_assoc,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom_assoc]
  simp only [Iso.app_hom, pullbackId_hom_app_hom, ← tensorHom_def, tensorHom_comp_tensorHom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Scheme.Modules.pullback_id_δ]
  have h := (Scheme.Modules.pullbackId X).hom.naturality (tensorProductObjIso L K).hom
  rw [Functor.id_map] at h
  rw [h, Category.assoc]

-- Expose `pullback_obj_obj` to compose the tensor comparisons on the underlying modules.
attribute [local implicit_reducible] pullback in
/-- `pullbackTensorProductIso` is compatible with composition: the comparison for `g` pulled
back along `f`, followed by the comparison for `f` and the composition comparisons `pullbackComp`
on both factors, is the composition comparison of the tensor product followed by the comparison
for `f ≫ g`. -/
lemma pullbackTensorProductIso_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (L K : InvertibleSheaf Z) :
    (pullback f).map (pullbackTensorProductIso g L K).hom ≫
        (pullbackTensorProductIso f ((pullback g).obj L) ((pullback g).obj K)).hom ≫
        (tensorProductCongrLeft (L := (pullback f).obj ((pullback g).obj L))
          (L' := (pullback (f ≫ g)).obj L) ((pullbackComp f g).app L)).hom ≫
        (tensorProductCongrRight (K := (pullback f).obj ((pullback g).obj K))
          (K' := (pullback (f ≫ g)).obj K) ((pullbackComp f g).app K)).hom =
      (pullbackComp f g).hom.app (tensorProduct L K) ≫
        (pullbackTensorProductIso (f ≫ g) L K).hom := by
  apply ObjectProperty.hom_ext
  rw [← cancel_mono
    (tensorProductObjIso ((pullback (f ≫ g)).obj L) ((pullback (f ≫ g)).obj K)).hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    tensorProductCongrRight_hom_hom_comp_tensorProductObjIso_hom,
    tensorProductCongrLeft_hom_hom_comp_tensorProductObjIso_hom_assoc,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom_assoc,
    pullbackTensorProductIso_hom_hom_comp_tensorProductObjIso_hom]
  simp only [pullback_map, pullbackTensorProductIso_hom_hom, Iso.app_hom, pullbackComp_hom_app_hom]
  simp only [Functor.map_comp, Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id_map_assoc, tensorHom_id, ← tensorHom_def, id_whiskerRight]
  -- Move the composition comparison past the tensor comparisons of `f^*`, `g^*` and `(f ≫ g)^*`.
  have h := (Scheme.Modules.pullbackComp f g).hom.naturality (tensorProductObjIso L K).hom
  simp only [Functor.comp_map] at h
  rw [← reassoc_of% h, pullbackComp_hom_app_comp_δ]
  -- Both sides now use the same module tensor comparison: the line-bundle pullback object
  -- reduces to the module pullback by `pullback_obj_obj`.
  rfl

/-- An isomorphism of schemes induces an equivalence between their categories of line bundles,
with forward functor `pullback e.hom` and inverse functor `pullback e.inv`. -/
def pullbackEquiv (e : X ≅ Y) : InvertibleSheaf Y ≌ InvertibleSheaf X :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    ((pullbackId Y).symm ≪≫ eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫
      (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ eqToIso (congrArg pullback e.hom_inv_id) ≪≫ pullbackId X)

/-- The forward functor of `pullbackEquiv e` is `pullback e.hom`. -/
@[simp]
theorem pullbackEquiv_functor (e : X ≅ Y) : (pullbackEquiv e).functor = pullback e.hom :=
  (rfl)

/-- The inverse functor of `pullbackEquiv e` is `pullback e.inv`. -/
@[simp]
theorem pullbackEquiv_inverse (e : X ≅ Y) : (pullbackEquiv e).inverse = pullback e.inv :=
  (rfl)

/-- Pulling back a line bundle and viewing it as a quasicoherent sheaf is pulling back the
underlying quasicoherent sheaf. -/
def pullbackToQuasicoherentIso (f : X ⟶ Y) :
    pullback f ⋙ toQuasicoherent X ≅ toQuasicoherent Y ⋙ QuasicoherentSheaf.pullback f :=
  NatIso.ofComponents
    (fun L ↦ ObjectProperty.isoMk _ (eqToIso ((pullback_obj_obj f L).trans
      (QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj L)).symm)))
    -- The term below unfolds functor composition, full-subcategory composition, `isoMk`,
    -- `homMk`, `eqToIso` and `toQuasicoherent` on morphisms to apply module naturality.
    -- Definitional reduction bridges the `X.Modules` / `SheafOfModules _` instances,
    -- which `simp` does not identify in these composites.
    fun {L K} φ ↦ ObjectProperty.hom_ext _
      (QuasicoherentSheaf.comp_eqToHom_eq_eqToHom_comp_pullback_map_hom f
        ((toQuasicoherent Y).map φ) (pullback_obj_obj f L) (pullback_obj_obj f K) _
        (pullback_map f φ))

/-- The components of `pullbackToQuasicoherentIso` are identities of underlying sheaves, up to
the identifications of both pullbacks with the pullback of modules. -/
@[simp]
theorem pullbackToQuasicoherentIso_hom_app_hom (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    ((pullbackToQuasicoherentIso f).hom.app L).hom =
      eqToHom ((pullback_obj_obj f L).trans
        (QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj L)).symm) :=
  (rfl)

/-- The inverse components of `pullbackToQuasicoherentIso` are identities of underlying
sheaves, up to the identifications of both pullbacks with the pullback of modules. -/
@[simp]
theorem pullbackToQuasicoherentIso_inv_app_hom (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    ((pullbackToQuasicoherentIso f).inv.app L).hom =
      eqToHom ((QuasicoherentSheaf.pullback_obj_obj f ((toQuasicoherent Y).obj L)).trans
        (pullback_obj_obj f L).symm) :=
  (rfl)

/-- The identifications `pullbackToQuasicoherentIso` are compatible with composition: through the
composition comparisons of quasicoherent and of line-bundle pullback, the identification along
`f ≫ g` is the pullback along `f` of the identification along `g`, followed by the identification
along `f`. -/
theorem pullbackComp_hom_app_comp_pullbackToQuasicoherentIso_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : InvertibleSheaf Z) :
    (QuasicoherentSheaf.pullbackComp f g).hom.app ((toQuasicoherent Z).obj L) ≫
        (pullbackToQuasicoherentIso (f ≫ g)).inv.app L =
      (QuasicoherentSheaf.pullback f).map ((pullbackToQuasicoherentIso g).inv.app L) ≫
        (pullbackToQuasicoherentIso f).inv.app ((pullback g).obj L) ≫
          (toQuasicoherent X).map ((pullbackComp f g).hom.app L) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, QuasicoherentSheaf.pullbackComp_hom_app_hom,
    pullbackToQuasicoherentIso_inv_app_hom, QuasicoherentSheaf.pullback_map_hom]
  rw [toQuasicoherent_map_hom, pullbackComp_hom_app_hom]
  -- Both sides are `Scheme.Modules.pullbackComp f g` between transports along equalities of
  -- objects, stated partly in `X.Modules` and partly in the unfolded sheaf category; they are
  -- compared with the objects generalised.
  have key {M M' : Z.Modules} (hM : M = M') {W₁ W₂ V₁ : X.Modules} {U₁ U₂ : Y.Modules}
      (a : W₁ = (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M))
      (b : (Scheme.Modules.pullback (f ≫ g)).obj M = W₂)
      (c : W₂ = (Scheme.Modules.pullback (f ≫ g)).obj M')
      (d : W₁ = (Scheme.Modules.pullback f).obj U₁) (i : U₁ = U₂)
      (j : (Scheme.Modules.pullback f).obj U₂ = V₁)
      (k : V₁ = (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M')) :
      (eqToHom a ≫ (Scheme.Modules.pullbackComp f g).hom.app M ≫ eqToHom b) ≫ eqToHom c =
        (eqToHom d ≫ (Scheme.Modules.pullback f).map (eqToHom i) ≫ eqToHom j) ≫ eqToHom k ≫
          (Scheme.Modules.pullbackComp f g).hom.app M' := by
    subst hM i b j a
    simp
  exact key rfl _ _ _ _ _ _ _

section Monoidal

/-- **Pullback of line bundles is strong symmetric monoidal.** The structure is transported from
the lift to line bundles of the strong symmetric monoidal pullback of quasicoherent sheaves to all
modules, along the identifications
`pullback_obj_obj` of underlying sheaves. -/
instance pullbackBraided (f : X ⟶ Y) : (pullback f).Braided :=
  let i : (SheafOfModules.isInvertible X).lift
      (toQuasicoherent Y ⋙ QuasicoherentSheaf.toModules Y ⋙ Scheme.Modules.pullback f)
      (fun L ↦ SheafOfModules.isInvertible_pullback f L.obj) ≅ pullback f :=
    NatIso.ofComponents (fun L ↦ ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj f L).symm))
      fun φ ↦ ObjectProperty.hom_ext _ (by
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.isoMk_hom,
          eqToIso.hom, pullback_map]
        -- The lift computes `Scheme.Modules.pullback f` on underlying sheaves.
        rfl)
  letI : (pullback f).Monoidal := Functor.Monoidal.transport i
  letI : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport _
  { toMonoidal := inferInstance
    braided := (Functor.LaxBraided.ofNatIso i).braided }

/-- The inverse tensor comparison of the composite of the inclusion into quasicoherent sheaves
with module pullback is that of module pullback. -/
private lemma toQuasicoherent_comp_pullback_δ (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    δ (toQuasicoherent Y ⋙ QuasicoherentSheaf.toModules Y ⋙ Scheme.Modules.pullback f) L K =
      δ (Scheme.Modules.pullback f) L.obj K.obj := by
  rw [Functor.OplaxMonoidal.comp_δ]
  -- The inclusion `toQuasicoherent Y` has identity comparisons.
  exact (congrArg (· ≫ _) ((Scheme.Modules.pullback f).map_id _)).trans
    ((Category.id_comp _).trans (Scheme.Modules.pullbackToModules_δ f _ _))

/-- On underlying sheaves, the inverse tensor comparison of pullback of line bundles is the
tensor comparison of module pullback, transported along `pullback_obj_obj`. -/
@[simp]
lemma pullback_δ_hom (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    (δ (pullback f) L K).hom =
      eqToHom (pullback_obj_obj f (L ⊗ K)) ≫ δ (Scheme.Modules.pullback f) L.obj K.obj ≫
        (eqToHom (pullback_obj_obj f L).symm ⊗ₘ eqToHom (pullback_obj_obj f K).symm) := by
  -- Unfold the transported comparison; the canonical pullback functor stays opaque.
  change (eqToHom (pullback_obj_obj f (L ⊗ K)) ≫ δ (toQuasicoherent Y ⋙
    QuasicoherentSheaf.toModules Y ⋙ Scheme.Modules.pullback f) L K) ≫
      (eqToHom (pullback_obj_obj f L).symm ⊗ₘ eqToHom (pullback_obj_obj f K).symm) = _
  rw [toQuasicoherent_comp_pullback_δ, Category.assoc]

/-- On underlying sheaves, the tensor comparison of pullback of line bundles is the inverse of the
tensor comparison of module pullback, transported along `pullback_obj_obj`. -/
@[simp]
lemma pullback_μ_hom (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    (μ (pullback f) L K).hom =
      (eqToHom (pullback_obj_obj f L) ⊗ₘ eqToHom (pullback_obj_obj f K)) ≫
        inv (δ (Scheme.Modules.pullback f) L.obj K.obj) ≫
          eqToHom (pullback_obj_obj f (L ⊗ K)).symm := by
  rw [← Functor.Monoidal.inv_δ, ObjectProperty.hom_inv]
  simp [pullback_δ_hom]

/-- On underlying sheaves, the inverse unit comparison of pullback of line bundles is the
structure-sheaf comparison `f^* 𝒪_Y ≅ 𝒪_X`, transported along `pullback_obj_obj`. -/
@[simp]
lemma pullback_η_hom (f : X ⟶ Y) :
    (η (pullback f)).hom =
      eqToHom (pullback_obj_obj f (𝟙_ (InvertibleSheaf Y))) ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom := by
  -- Unfold the transported comparison; the canonical pullback functor stays opaque.
  change eqToHom (pullback_obj_obj f (𝟙_ (InvertibleSheaf Y))) ≫ η (toQuasicoherent Y ⋙
    QuasicoherentSheaf.toModules Y ⋙ Scheme.Modules.pullback f) = _
  rw [Functor.OplaxMonoidal.comp_η]
  -- The inclusion `toQuasicoherent Y` has identity comparisons.
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((Scheme.Modules.pullback f).map_id _)).trans
    ((Category.id_comp _).trans (Scheme.Modules.pullbackToModules_η f)))

/-- On underlying sheaves, the unit comparison of pullback of line bundles is the inverse of the
structure-sheaf comparison `f^* 𝒪_Y ≅ 𝒪_X`, transported along `pullback_obj_obj`. -/
@[simp]
lemma pullback_ε_hom (f : X ⟶ Y) :
    (ε (pullback f)).hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        eqToHom (pullback_obj_obj f (𝟙_ (InvertibleSheaf Y))).symm := by
  rw [← Functor.Monoidal.inv_η, ObjectProperty.hom_inv]
  simp only [pullback_η_hom, IsIso.inv_comp, IsIso.Iso.inv_hom, inv_eqToHom]

/-- The inverse tensor comparison of pullback of line bundles is `pullbackTensorProductIso`,
read through `tensorProductIsoTensor`. -/
private lemma pullback_δ (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    δ (pullback f) L K =
      (pullback f).map (tensorProductIsoTensor L K).inv ≫ (pullbackTensorProductIso f L K).hom ≫
        (tensorProductIsoTensor _ _).hom := by
  apply ObjectProperty.hom_ext
  simp [pullback_δ_hom, pullback_map, pullbackTensorProductIso_hom_hom]

/-- **The tensor comparison of pullback of line bundles is `pullbackTensorProductIso`**, read
through the identifications `tensorProductIsoTensor` of the explicit tensor product with the
monoidal one. -/
lemma pullback_μIso (f : X ⟶ Y) (L K : InvertibleSheaf Y) :
    Functor.Monoidal.μIso (pullback f) L K =
      (tensorProductIsoTensor _ _).symm ≪≫ (pullbackTensorProductIso f L K).symm ≪≫
        (pullback f).mapIso (tensorProductIsoTensor L K) := by
  rw [← Iso.symm_eq_iff]
  ext
  simp [pullback_δ]

/-- The identity comparison `pullbackId X : pullback (𝟙 X) ≅ 𝟭 _` is a monoidal natural
isomorphism. -/
instance isMonoidal_pullbackId_hom (X : Scheme.{u}) : NatTrans.IsMonoidal (pullbackId X).hom where
  unit := by
    apply ObjectProperty.hom_ext
    simp only [pullback_ε_hom, ObjectProperty.FullSubcategory.comp_hom, pullbackId_hom_app_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    -- The unit of `InvertibleSheaf X` has underlying module `𝟙_ X.Modules`.
    erw [← Scheme.Modules.pullbackObjUnitIso_id, Iso.inv_hom_id]
    rfl
  tensor L K := by
    apply ObjectProperty.hom_ext
    simp [pullbackId_hom_app_hom, ← tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom]

/-- The composition comparison `pullbackComp f g` commutes with the inverse tensor comparisons:
this is `pullbackTensorProductIso_comp` for the monoidal tensor product. -/
private lemma pullbackComp_hom_app_comp_δ (f : X ⟶ Y) (g : Y ⟶ Z) (L K : InvertibleSheaf Z) :
    (pullbackComp f g).hom.app (L ⊗ K) ≫ δ (pullback (f ≫ g)) L K =
      δ (pullback g ⋙ pullback f) L K ≫
        ((pullbackComp f g).hom.app L ⊗ₘ (pullbackComp f g).hom.app K) := by
  rw [Functor.OplaxMonoidal.comp_δ, pullback_δ, pullback_δ, pullback_δ,
    ← (pullbackComp f g).hom.naturality_assoc, Functor.comp_map,
    ← reassoc_of% (pullbackTensorProductIso_comp f g L K)]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc,
    tensorProductCongr_hom_comp_tensorProductIsoTensor_hom, Iso.app_hom]

-- Expose `pullback_obj_obj` to match the unit comparisons for module pullback.
attribute [local implicit_reducible] pullback in
/-- The composition comparison `pullbackComp f g` commutes with the inverse unit
comparisons. -/
private lemma pullbackComp_hom_app_comp_η (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackComp f g).hom.app (𝟙_ _) ≫ η (pullback (f ≫ g)) = η (pullback g ⋙ pullback f) := by
  apply ObjectProperty.hom_ext
  rw [Functor.OplaxMonoidal.comp_η]
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_η_hom, pullback_map,
    pullbackComp_hom_app_hom]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id,
    ← Scheme.Modules.pullbackObjUnitIso_comp]
  -- The unit of `InvertibleSheaf Z` has underlying module `𝟙_ Z.Modules`.
  erw [Iso.hom_inv_id_app_assoc]

/-- The composition comparison `pullbackComp f g : pullback g ⋙ pullback f ≅ pullback (f ≫ g)` is
a monoidal natural isomorphism. -/
instance isMonoidal_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (pullbackComp f g).hom where
  unit := by
    rw [← cancel_mono (η (pullback (f ≫ g))), Category.assoc, pullbackComp_hom_app_comp_η,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor L K := by
    rw [← cancel_epi (δ (pullback g ⋙ pullback f) L K),
      ← cancel_mono (δ (pullback (f ≫ g)) L K)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
    exact pullbackComp_hom_app_comp_δ f g L K

/-- The composition comparison along a commutative triangle is an isomorphism of monoidal
functors. -/
instance isMonoidal_pullbackCompIsoOfEq_hom {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    NatTrans.IsMonoidal (pullbackCompIsoOfEq w).hom := by
  subst w
  simpa [pullbackCompIsoOfEq_def] using isMonoidal_pullbackComp_hom f g

/-- Pulling back the finite locally free sheaf underlying a line bundle is pulling back the line
bundle, naturally in the line bundle. The components are `pullbackToFiniteLocallyFreeIso`. -/
def toFiniteLocallyFreeCompPullbackIso (f : X ⟶ Y) :
    toFiniteLocallyFree Y ⋙ FiniteLocallyFreeSheaf.pullback f ≅
      pullback f ⋙ toFiniteLocallyFree X :=
  NatIso.ofComponents (pullbackToFiniteLocallyFreeIso f)
    (pullbackToFiniteLocallyFreeIso_naturality f)

@[simp]
theorem toFiniteLocallyFreeCompPullbackIso_hom_app (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (toFiniteLocallyFreeCompPullbackIso f).hom.app L = (pullbackToFiniteLocallyFreeIso f L).hom :=
  (rfl)

@[simp]
theorem toFiniteLocallyFreeCompPullbackIso_inv_app (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (toFiniteLocallyFreeCompPullbackIso f).inv.app L = (pullbackToFiniteLocallyFreeIso f L).inv :=
  (rfl)

/-- The comparison `toFiniteLocallyFreeCompPullbackIso f` is an isomorphism of monoidal
functors. -/
instance isMonoidal_toFiniteLocallyFreeCompPullbackIso_hom (f : X ⟶ Y) :
    NatTrans.IsMonoidal (toFiniteLocallyFreeCompPullbackIso f).hom :=
  .of_tensor _ fun L K ↦ by
    apply ObjectProperty.hom_ext
    simp

/-- The pullback `f^* L` of a line bundle `L` along `f`, as a finite locally free sheaf. -/
abbrev pullbackToFiniteLocallyFree (f : X ⟶ Y) : InvertibleSheaf Y ⥤ FiniteLocallyFreeSheaf X :=
  pullback f ⋙ toFiniteLocallyFree X

section CompIsoOfEq

variable {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)

/-- Along a commutative triangle `f ≫ g = h`, pulling back the finite locally free sheaf `g^* L`
along `f` gives `h^* L`, naturally in the line bundle `L`. -/
def pullbackToFiniteLocallyFreeCompIsoOfEq :
    pullbackToFiniteLocallyFree g ⋙ FiniteLocallyFreeSheaf.pullback f ≅
      pullbackToFiniteLocallyFree h :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullback g) (toFiniteLocallyFreeCompPullbackIso f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackCompIsoOfEq w) (toFiniteLocallyFree _)

/-- At a line bundle `L`, the isomorphism `pullbackToFiniteLocallyFreeCompIsoOfEq` is the comparison
`f^* g^* L ≅ h^* L` of line bundles, on the underlying finite locally free sheaves. -/
@[simp]
theorem pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app (L : InvertibleSheaf Z) :
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L =
      (pullbackToFiniteLocallyFreeIso f ((pullback g).obj L)).hom ≫
        (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).hom.app L) := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfEq]

/-- The inverse of `pullbackToFiniteLocallyFreeCompIsoOfEq` at a line bundle. -/
@[simp]
theorem pullbackToFiniteLocallyFreeCompIsoOfEq_inv_app (L : InvertibleSheaf Z) :
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).inv.app L =
      (toFiniteLocallyFree _).map ((pullbackCompIsoOfEq w).inv.app L) ≫
        (pullbackToFiniteLocallyFreeIso f ((pullback g).obj L)).inv := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfEq]

/-- The comparison `pullbackToFiniteLocallyFreeCompIsoOfEq` is an isomorphism of monoidal
functors. -/
instance isMonoidal_pullbackToFiniteLocallyFreeCompIsoOfEq_hom :
    NatTrans.IsMonoidal (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom := by
  simp only [pullbackToFiniteLocallyFreeCompIsoOfEq, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

end CompIsoOfEq

/-- The composition comparisons of pullback of finite locally free sheaves and of line bundles agree
under the identifications `pullbackToFiniteLocallyFreeIso`. -/
theorem pullbackCompIsoOfEq_hom_app_comp_pullbackToFiniteLocallyFreeIso_hom {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (L : InvertibleSheaf Z) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq w).hom.app ((toFiniteLocallyFree Z).obj L) ≫
        (pullbackToFiniteLocallyFreeIso h L).hom =
      (FiniteLocallyFreeSheaf.pullback f).map (pullbackToFiniteLocallyFreeIso g L).hom ≫
        (pullbackToFiniteLocallyFreeIso f ((pullback g).obj L)).hom ≫
          (toFiniteLocallyFree X).map ((pullbackCompIsoOfEq w).hom.app L) := by
  subst w
  apply ObjectProperty.hom_ext
  simp only [FiniteLocallyFreeSheaf.pullbackCompIsoOfEq_rfl, pullbackCompIsoOfEq_rfl,
    ObjectProperty.FullSubcategory.comp_hom, pullbackToFiniteLocallyFreeIso_hom_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom, toFiniteLocallyFree_map_hom, pullbackComp_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, eqToHom_map, Category.assoc, eqToHom_trans]
  -- Full-subcategory pullback of line bundles retains the ambient objects, so the last transport on
  -- the left is an identity.
  exact congr(_ ≫ $(Category.comp_id _)).trans (eqToHom_trans_assoc _ _ _).symm

section CompIsoOfCommSq

/-! ### Commutative squares

For a commutative square
```
P --g--> Q
|q'      |q
v        v
X' --v-> X
```
and a line bundle `L` on `X`, the pullbacks `g^* q^* L` and `q'^* v^* L` are isomorphic. -/

variable {P Q R X' X'' : Scheme.{u}}

/-- For `R ⟶ P ⟶ Q` over `X`, the canonical isomorphisms `g^* L_Q ≅ L_P` and `g'^* L_P ≅ L_R`
compose to the one of `g' ≫ g`. -/
@[reassoc]
theorem pullback_map_pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp {g' : R ⟶ P} {g : P ⟶ Q}
    {gg : R ⟶ Q} {q : Q ⟶ X} {p : P ⟶ X} {r : R ⟶ X} (hg : g' ≫ g = gg) (w : g ≫ q = p)
    (w' : g' ≫ p = r) (w'' : gg ≫ q = r) (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback g').map
        ((pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfEq w').hom.app L =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app
          ((pullbackToFiniteLocallyFree q).obj L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfEq w'').hom.app L := by
  subst hg
  have hc := congr((toFiniteLocallyFree R).map $(pullbackCompIsoOfEq_comp_hom_app w w' L))
  have hF := pullbackCompIsoOfEq_hom_app_comp_pullbackToFiniteLocallyFreeIso_hom
    (rfl : g' ≫ g = _) ((pullback q).obj L)
  have hn := pullbackToFiniteLocallyFreeIso_naturality g' ((pullbackCompIsoOfEq w).hom.app L)
  rw [Functor.map_comp, Functor.map_comp] at hc
  simp only [pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app, Functor.map_comp, Category.assoc]
  rw [pullbackCompIsoOfEq_rfl g' g] at hF
  rw [reassoc_of% hn, hc]
  -- The two sides are typed by `(pullbackToFiniteLocallyFree q).obj L` and by its unfolding.
  exact (reassoc_of% hF.symm) _

/-- For `v : X' ⟶ X` and `g : P ⟶ Q` over `X'`, the canonical isomorphism `g^* M_Q ≅ M_P` of the
line bundle `M = v^* L` on `X'` is that of `L`, for `P` and `Q` as schemes over `X`. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp_map {g : P ⟶ Q} {q : Q ⟶ X'}
    {p : P ⟶ X'} {v : X' ⟶ X} {qv : Q ⟶ X} {pv : P ⟶ X} (w : g ≫ q = p) (hq : q ≫ v = qv)
    (hp : p ≫ v = pv) (w' : g ≫ qv = pv) (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfEq w).hom.app ((pullback v).obj L) ≫
        (toFiniteLocallyFree P).map ((pullbackCompIsoOfEq hp).hom.app L) =
      (FiniteLocallyFreeSheaf.pullback g).map
          ((toFiniteLocallyFree Q).map ((pullbackCompIsoOfEq hq).hom.app L)) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfEq w').hom.app L := by
  subst w
  have hc := congr((toFiniteLocallyFree P).map $(pullbackCompIsoOfEq_comp_hom_app hq w' L))
  have hn := pullbackToFiniteLocallyFreeIso_naturality g ((pullbackCompIsoOfEq hq).hom.app L)
  rw [Functor.map_comp, Functor.map_comp] at hc
  simp only [pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app, Category.assoc]
  rw [reassoc_of% hn, hc, pullbackCompIsoOfEq_rfl]

variable {g : P ⟶ Q} {q' : P ⟶ X'} {q : Q ⟶ X} {v : X' ⟶ X}

/-- For a line bundle `L` on `X` and a commutative square `g ≫ q = q' ≫ v`, the canonical
isomorphism `g^* q^* L ≅ q'^* v^* L`, as an isomorphism of functors. -/
def pullbackToFiniteLocallyFreeCompIsoOfCommSq (sq : CommSq g q' q v) :
    pullbackToFiniteLocallyFree q ⋙ FiniteLocallyFreeSheaf.pullback g ≅
      pullback v ⋙ pullbackToFiniteLocallyFree q' :=
  pullbackToFiniteLocallyFreeCompIsoOfEq sq.w ≪≫
    Functor.isoWhiskerRight (pullbackCompIsoOfEq (rfl : q' ≫ v = _)).symm (toFiniteLocallyFree P)
      ≪≫ Functor.associator _ _ _

/-- The isomorphism of a commutative square passes through the pullback along the diagonal. -/
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app (sq : CommSq g q' q v)
    (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L =
      (pullbackToFiniteLocallyFreeCompIsoOfEq sq.w).hom.app L ≫
        (toFiniteLocallyFree P).map
          ((pullbackCompIsoOfEq (rfl : q' ≫ v = q' ≫ v)).inv.app L) := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfCommSq]

/-- The inverse form of `pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app`. -/
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_inv_app (sq : CommSq g q' q v)
    (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).inv.app L =
      (toFiniteLocallyFree P).map
          ((pullbackCompIsoOfEq (rfl : q' ≫ v = q' ≫ v)).hom.app L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfEq sq.w).inv.app L := by
  simp [pullbackToFiniteLocallyFreeCompIsoOfCommSq]

/-- The isomorphism of a commutative square is compatible with tensor products of line bundles. -/
instance isMonoidal_pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom (sq : CommSq g q' q v) :
    NatTrans.IsMonoidal (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom := by
  simp only [pullbackToFiniteLocallyFreeCompIsoOfCommSq, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

/-- Naturality of `pullbackToFiniteLocallyFreeCompIsoOfCommSq`, with the composite functors
unfolded. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_naturality (sq : CommSq g q' q v)
    {L M : InvertibleSheaf X} (a : L ⟶ M) :
    (FiniteLocallyFreeSheaf.pullback g).map ((pullbackToFiniteLocallyFree q).map a) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app M =
      (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L ≫
        (pullbackToFiniteLocallyFree q').map ((pullback v).map a) :=
  (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.naturality a

/-- The isomorphism of a commutative square carries the unit comparison of `q'^* v^*` to that of
`g^* q^*`. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_unit (sq : CommSq g q' q v) :
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app (𝟙_ (InvertibleSheaf X)) ≫
        (pullbackToFiniteLocallyFree q').map (η (pullback v)) ≫
          η (pullbackToFiniteLocallyFree q') =
      (FiniteLocallyFreeSheaf.pullback g).map (η (pullbackToFiniteLocallyFree q)) ≫
        η (FiniteLocallyFreeSheaf.pullback g) := by
  have h := NatTrans.IsMonoidal.app_comp_η (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom
  rwa [comp_η, comp_η] at h

/-- The isomorphism of a commutative square carries the tensor comparison of `q'^* v^*` to that of
`g^* q^*`. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_tensor (sq : CommSq g q' q v)
    (L M : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app (L ⊗ M) ≫
        (pullbackToFiniteLocallyFree q').map (δ (pullback v) L M) ≫
          δ (pullbackToFiniteLocallyFree q') _ _ =
      (FiniteLocallyFreeSheaf.pullback g).map (δ (pullbackToFiniteLocallyFree q) L M) ≫
        δ (FiniteLocallyFreeSheaf.pullback g) _ _ ≫
          ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L ⊗ₘ
            (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app M) := by
  have h := NatTrans.IsMonoidal.δ_comp_tensorHom_app
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom L M
  rw [comp_δ, comp_δ, Category.assoc] at h
  exact h.symm

/-- Composed with `q'^* v^* L ≅ (q' ≫ v)^* L`, the isomorphism of a commutative square is the
isomorphism `g^* q^* L ≅ (q' ≫ v)^* L` of a commutative triangle. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map (sq : CommSq g q' q v)
    (L : InvertibleSheaf X) :
    (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L ≫ (toFiniteLocallyFree P).map
        ((pullbackCompIsoOfEq (rfl : q' ≫ v = q' ≫ v)).hom.app L) =
      (pullbackToFiniteLocallyFreeCompIsoOfEq sq.w).hom.app L := by
  rw [pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  -- The values of the composite functors in the comparison are unfolded in the identity morphism.
  exact Category.comp_id _

/-- Compatibility with a prism. Let `F : Q₁ ⟶ Q` be a morphism over `X` and `F' : P₁ ⟶ P` a morphism
over `X'` which form a commutative square with `g₁ : P₁ ⟶ Q₁` and `g : P ⟶ Q`. Then the isomorphisms
of the squares of `g` and `g₁` are carried to each other by the canonical isomorphisms
`F'^* (v^* L)_P ≅ (v^* L)_{P₁}` and `F^* L_Q ≅ L_{Q₁}`. -/
theorem pullback_map_pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp {P₁ Q₁ : Scheme.{u}}
    {g₁ : P₁ ⟶ Q₁} {q₁' : P₁ ⟶ X'} {q₁ : Q₁ ⟶ X} (sq : CommSq g q' q v)
    (sq₁ : CommSq g₁ q₁' q₁ v) {F' : P₁ ⟶ P} {F : Q₁ ⟶ Q} (hF' : F' ≫ q' = q₁') (hF : F ≫ q = q₁)
    (hg : CommSq F' g₁ g F) (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback F').map
        ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfEq hF').hom.app ((pullback v).obj L) =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq hg).hom.app
          ((pullbackToFiniteLocallyFree q).obj L) ≫
        (FiniteLocallyFreeSheaf.pullback g₁).map
          ((pullbackToFiniteLocallyFreeCompIsoOfEq hF).hom.app L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq₁).hom.app L := by
  have hw : F' ≫ q' ≫ v = q₁' ≫ v := (reassoc_of% hF') v
  have hw' : (g₁ ≫ F) ≫ q = q₁' ≫ v := by rw [Category.assoc, hF, sq₁.w]
  rw [← cancel_mono ((toFiniteLocallyFree P₁).map
    ((pullbackCompIsoOfEq (rfl : q₁' ≫ v = q₁' ≫ v)).hom.app L))]
  simp only [Category.assoc, pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map]
  rw [pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp_map hF' rfl rfl hw,
    ← Functor.map_comp_assoc, pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map,
    pullback_map_pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp hg.w sq.w hw hw',
    pullback_map_pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp rfl hF sq₁.w hw',
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_eq, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The isomorphisms of two commutative squares next to each other compose to the isomorphism of the
outer rectangle. -/
@[reassoc]
theorem pullbackToFiniteLocallyFreeCompIsoOfCommSq_horiz_comp_hom_app {g' : R ⟶ P} {r : R ⟶ X''}
    {v' : X'' ⟶ X'}
    {gg : R ⟶ Q} {vv : X'' ⟶ X} (sq : CommSq g q' q v) (sq' : CommSq g' r q' v')
    (hg : g' ≫ g = gg) (hv : v' ≫ v = vv) (sq'' : CommSq gg r q vv) (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback g').map
        ((pullbackToFiniteLocallyFreeCompIsoOfCommSq sq).hom.app L) ≫
      (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq').hom.app ((pullback v).obj L) ≫
        (pullbackToFiniteLocallyFree r).map ((pullbackCompIsoOfEq hv).hom.app L) =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hg).hom.app
          ((pullbackToFiniteLocallyFree q).obj L) ≫
        (pullbackToFiniteLocallyFreeCompIsoOfCommSq sq'').hom.app L := by
  have hw : g' ≫ q' ≫ v = r ≫ vv := by rw [sq'.w_assoc, hv]
  have hc := congr((toFiniteLocallyFree R).map
    $(pullbackCompIsoOfEq_comp_hom_app hv (rfl : r ≫ vv = _) L))
  rw [Functor.map_comp, Functor.map_comp] at hc
  rw [← cancel_mono ((toFiniteLocallyFree R).map
    ((pullbackCompIsoOfEq (rfl : r ≫ vv = r ≫ vv)).hom.app L))]
  simp only [Category.assoc, pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map,
    Functor.comp_map]
  rw [hc, ← pullbackCompIsoOfEq_rfl,
    pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map_assoc,
    pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp_map sq'.w rfl _ hw,
    ← Functor.map_comp_assoc, pullbackToFiniteLocallyFreeCompIsoOfCommSq_hom_app_comp_map,
    pullback_map_pullbackToFiniteLocallyFreeCompIsoOfEq_hom_app_comp hg sq.w hw sq''.w]

end CompIsoOfCommSq

/-- The pullback of the trivial line bundle is the trivial line bundle: the unit comparison of the
monoidal functor `pullback f`, read through `trivialIsoTensorUnit`. On underlying sheaves it is
`pullbackTrivialObjIso`. -/
def pullbackTrivialIso (f : X ⟶ Y) : (pullback f).obj (trivial Y) ≅ trivial X :=
  (pullback f).mapIso (trivialIsoTensorUnit Y) ≪≫ (Functor.Monoidal.εIso (pullback f)).symm ≪≫
    (trivialIsoTensorUnit X).symm

/-- Defining formula of `pullbackTrivialIso`. -/
theorem pullbackTrivialIso_def (f : X ⟶ Y) :
    pullbackTrivialIso f = (pullback f).mapIso (trivialIsoTensorUnit Y) ≪≫
      (Functor.Monoidal.εIso (pullback f)).symm ≪≫ (trivialIsoTensorUnit X).symm :=
  (rfl)

/-- On underlying sheaves, `pullbackTrivialIso f` is the comparison `pullbackTrivialObjIso f`. -/
@[simp]
theorem pullbackTrivialIso_hom_hom (f : X ⟶ Y) :
    (pullbackTrivialIso f).hom.hom =
      eqToHom (pullback_obj_obj f (trivial Y)) ≫ (pullbackTrivialObjIso f).hom := by
  simp only [pullbackTrivialIso, pullbackTrivialObjIso_def, pullback_map, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv,
    ObjectProperty.FullSubcategory.comp_hom, trivialIsoTensorUnit_hom_hom, Category.assoc,
    pullback_η_hom, trivialIsoTensorUnit_inv_hom, eqToHom_trans_assoc]
  -- The unit of `InvertibleSheaf Y` has underlying module `𝟙_ Y.Modules`.
  congr 2

/-- A morphism from the trivial line represents the pulled-back global section after transport
by the pullback trivialization. Postcomposition acts on the section by the same morphism. -/
theorem trivialHomEquivSections_pullback_comp (f : X ⟶ Y)
    {L : InvertibleSheaf Y} (m : trivial Y ⟶ L)
    {K : InvertibleSheaf X} (φ : (pullback f).obj L ⟶ K) :
    trivialHomEquivSections K ((pullbackTrivialIso f).inv ≫ (pullback f).map m ≫ φ) =
      (eqToHom (pullback_obj_obj f L).symm ≫ φ.hom).app ⊤
        (f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (trivialHomEquivSections L m)) := by
  have h : (pullbackTrivialIso f).inv.hom =
      (pullbackTrivialObjIso f).inv ≫ eqToHom (pullback_obj_obj f (trivial Y)).symm := by
    rw [← cancel_mono (pullbackTrivialIso f).hom.hom, ← ObjectProperty.FullSubcategory.comp_hom,
      Iso.inv_hom_id, ObjectProperty.FullSubcategory.id_hom, pullbackTrivialIso_hom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id]
  -- Both section APIs evaluate over the top open; one presents it as the preimage of top.
  erw [Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Modules.app_pullbackSections_eq_unitHomEquivTop_comp]
  rw [trivialHomEquivSections_apply L, Equiv.symm_apply_apply, trivialHomEquivSections_apply K]
  apply congrArg K.obj.unitHomEquivTop
  simp only [ObjectProperty.FullSubcategory.comp_hom, h, pullbackTrivialObjIso_def, pullback_map,
    Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- The structure sheaf is the tensor unit in the equivalent module presentation.
  erw [Iso.inv_hom_id_assoc, Functor.map_comp]
  exact congrArg ((Scheme.Modules.pullbackObjUnitIso f).inv ≫ ·) (Category.assoc _ _ _).symm

/-- Along the identity, `pullbackTrivialIso` is the identity comparison `pullbackId`. -/
@[simp]
theorem pullbackTrivialIso_id (X : Scheme.{u}) :
    pullbackTrivialIso (𝟙 X) = (pullbackId X).app (trivial X) := by
  have h : η (pullback (𝟙 X)) = (pullbackId X).hom.app (𝟙_ _) := by
    rw [← cancel_epi (ε (pullback (𝟙 X))), NatTrans.IsMonoidal.unit (τ := (pullbackId X).hom)]
    simp
  ext1
  simp [pullbackTrivialIso, h]

/-- `pullbackTrivialIso` is compatible with the composition comparison `pullbackComp`. -/
theorem pullbackComp_app_trivial_trans_pullbackTrivialIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackComp f g).app (trivial Z) ≪≫ pullbackTrivialIso (f ≫ g) =
      (pullback f).mapIso (pullbackTrivialIso g) ≪≫ pullbackTrivialIso f := by
  have h := pullbackComp_hom_app_comp_η f g
  rw [Functor.OplaxMonoidal.comp_η] at h
  ext1
  have N := (pullbackComp f g).hom.naturality (trivialIsoTensorUnit Z).hom
  rw [Functor.comp_map] at N
  simp only [pullbackTrivialIso, Functor.comp_obj, Functor.mapIso_trans, Functor.mapIso_symm,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.εIso_inv, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← reassoc_of% h, reassoc_of% N]

end Monoidal

end InvertibleSheaf

namespace LineBundleClass

variable {X Y Z : Scheme.{u}}

/-- Pullback of an isomorphism class of line bundles along a scheme morphism. It is a group
homomorphism by `LineBundleClass.pullback_mul`, bundled as `LineBundleClass.pullbackHom`. -/
def pullback (f : X ⟶ Y) (a : LineBundleClass Y) : LineBundleClass X :=
  lift (fun L ↦ mk ((InvertibleSheaf.pullback f).obj L)) (fun _ _ ⟨e⟩ ↦
    mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
      ((InvertibleSheaf.pullback f).mapIso
        (ObjectProperty.isoMk (SheafOfModules.isInvertible Y) e))⟩) a

/-- Pulling back the class of `L` gives the class of its pulled-back line bundle. -/
@[simp]
lemma pullback_mk (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    pullback f (mk L) = mk ((InvertibleSheaf.pullback f).obj L) :=
  lift_mk L

/-- The class of `K` is the pullback of the class of `L` exactly when the vector bundle `K` is
isomorphic to the pullback of the vector bundle `L`. -/
lemma mk_eq_pullback_mk_iff (f : X ⟶ Y) {K : InvertibleSheaf X} {L : InvertibleSheaf Y} :
    mk K = pullback f (mk L) ↔
      Nonempty ((InvertibleSheaf.toFiniteLocallyFree X).obj K ≅
        (FiniteLocallyFreeSheaf.pullback f).obj
          ((InvertibleSheaf.toFiniteLocallyFree Y).obj L)) := by
  rw [pullback_mk, mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(InvertibleSheaf.toFiniteLocallyFree X).mapIso (ObjectProperty.isoMk _ e) ≪≫
      (InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L).symm⟩,
    fun ⟨e⟩ ↦ ⟨(Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      (e ≪≫ InvertibleSheaf.pullbackToFiniteLocallyFreeIso f L)⟩⟩

/-- Line bundles with the same class have isomorphic underlying sheaves after pullback. -/
lemma nonempty_iso_pullback_obj_of_mk_eq (f : X ⟶ Y) {L L' : InvertibleSheaf Y}
    (h : mk L = mk L') :
    Nonempty
      (((InvertibleSheaf.pullback f).obj L).obj ≅ ((InvertibleSheaf.pullback f).obj L').obj) := by
  rw [← mk_eq_mk_iff, ← pullback_mk, ← pullback_mk, h]

/-- Pullback by the identity acts identically on line-bundle classes. -/
@[simp]
lemma pullback_id (a : LineBundleClass X) : pullback (𝟙 X) a = a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullbackId X).app L)⟩

/-- Pullback of line-bundle classes is contravariantly functorial under composition. -/
@[simp]
lemma pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : LineBundleClass Z) :
    pullback f (pullback g a) = pullback (f ≫ g) a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  simp only [pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullbackComp f g).app L)⟩

/-- Let `f : X ⟶ S` be a morphism of schemes, and write `X_T` for the base change of `X` to `T`
over `S`. Pullback of line-bundle classes along the morphism `X_{T''} ⟶ X_T` induced by a composite
`T'' ⟶ T' ⟶ T` over `S` is the composite of the pullbacks along the two induced morphisms. -/
theorem pullback_overPullback_map_comp {S : Scheme.{u}} (f : X ⟶ S) {T T' T'' : Over S}
    (i : T'' ⟶ T') (i' : T' ⟶ T) (c : LineBundleClass (Limits.pullback T.hom f)) :
    pullback ((Over.pullback f).map (i ≫ i')).left c =
      pullback ((Over.pullback f).map i).left (pullback ((Over.pullback f).map i').left c) := by
  rw [Functor.map_comp, Over.comp_left, pullback_comp]

/-- Pullback along a morphism followed by pullback along its section recovers the original
line-bundle class. -/
@[simp↓]
lemma pullback_pullback_of_comp_eq_id {s : X ⟶ Y} {p : Y ⟶ X} (h : s ≫ p = 𝟙 X)
    (a : LineBundleClass X) :
    pullback s (pullback p a) = a := by
  rw [pullback_comp, h, pullback_id]

/-- Pullback along the identification `Limits.pullback.congrHom` of the fibre products of `f`
along two equal morphisms `g₁ = g₂` is transport along that equality: any function of the
morphism and of a line-bundle class on its fibre product takes the same value on both sides. -/
lemma apply_pullback_congrHom_hom {f : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂) {α : Sort*}
    (F : ∀ g : Y ⟶ Z, LineBundleClass (Limits.pullback g f) → α)
    (a : LineBundleClass (Limits.pullback g₂ f)) :
    F g₁ (pullback (Limits.pullback.congrHom h rfl).hom a) = F g₂ a := by
  subst h
  rw [Limits.pullback.congrHom_hom, Limits.pullback.map_id, pullback_id]

/-- Pullback preserves the class of the trivial line bundle. -/
@[simp]
lemma pullback_one (f : X ⟶ Y) : pullback f 1 = 1 := by
  rw [← mk_trivial, pullback_mk, mk_eq_one_iff]
  exact ⟨(Scheme.Modules.pullback f).mapIso
    (InvertibleSheaf.trivialObjIsoUnit Y) ≪≫
      Scheme.Modules.pullbackObjUnitIso f⟩

/-- A trivialization of a line bundle over an open subset makes its pullback class trivial
along the open inclusion. -/
lemma pullback_ι_mk_eq_one {V : X.Opens} {L : InvertibleSheaf X}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V) :
    pullback V.ι (mk L) = 1 := by
  rw [pullback_mk, mk_eq_one_iff]
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L.obj).symm ≪≫
    (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e).symm⟩

/-- If a scheme morphism has image contained in a single point, it pulls every line-bundle
class back to the identity. -/
theorem pullback_eq_one_of_constant (f : X ⟶ Y)
    (y : Y) (hf : ∀ x, f x = y) (a : LineBundleClass Y) : pullback f a = 1 := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨V, e, hy⟩ := Scheme.Modules.exists_mem_trivialization L.obj y
  have hr : Set.range f ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hf x ▸ hy
  rw [← IsOpenImmersion.lift_fac V.ι f hr, ← pullback_comp, pullback_ι_mk_eq_one e, pullback_one]

/-- A class trivial on the inverse image of `s : X ⟶ P` under `q : Q ⟶ P` is trivial along every
morphism `z` to `Q` that lies over `s`. -/
theorem pullback_eq_one_of_comp_eq {Q P X Z : Scheme.{u}} {q : Q ⟶ P} {s : X ⟶ P}
    {c : LineBundleClass Q} (h : pullback (Limits.pullback.fst q s) c = 1) {z : Z ⟶ Q} {x : Z ⟶ X}
    (w : z ≫ q = x ≫ s) : pullback z c = 1 := by
  rw [← Limits.pullback.lift_fst z x w, ← pullback_comp, h, pullback_one]

/-- Triviality of a class on the inverse image of `s : X ⟶ P` under `q : Q ⟶ P` is preserved by
pullback along any `g : Q' ⟶ Q`. -/
theorem pullback_fst_comp_pullback_eq_one {Q Q' P X : Scheme.{u}} {q : Q ⟶ P} {s : X ⟶ P}
    {c : LineBundleClass Q} (h : pullback (Limits.pullback.fst q s) c = 1) (g : Q' ⟶ Q) :
    pullback (Limits.pullback.fst (g ≫ q) s) (pullback g c) = 1 := by
  rw [pullback_comp]
  exact pullback_eq_one_of_comp_eq h (x := Limits.pullback.snd _ s)
    (by rw [Category.assoc, Limits.pullback.condition])

/-- A line-bundle class is trivial on an affine open neighbourhood of each point. -/
theorem exists_isAffineOpen_pullback_fromSpec_eq_one (a : LineBundleClass X) (x : X) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V), x ∈ V ∧ pullback hV.fromSpec a = 1 := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨W, e, hx⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V, hV, hxV, ?_⟩
  have h : hV.fromSpec = (hV.isoSpec.inv ≫ X.homOfLE (show V ≤ W from hVW)) ≫ W.ι := by
    rw [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι]
  rw [h, ← pullback_comp, pullback_ι_mk_eq_one e, pullback_one]

/-- Pullback of line-bundle classes is compatible with tensor product:
`[f^*(L ⊗ K)] = [f^*L] [f^*K]`. -/
@[simp]
lemma pullback_mul (f : X ⟶ Y) (a b : LineBundleClass Y) :
    pullback f (a * b) = pullback f a * pullback f b := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨K, rfl⟩ := mk_surjective b
  simp only [← mk_tensorProduct, pullback_mk, mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.pullbackTensorProductIso f L K)⟩

section ResidueFiber

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]

/-- The class of the residue fibre of a tensor product is the product of the fibre classes. -/
@[simp]
lemma mk_residueFiber_tensorProduct (L K : InvertibleSheaf X) (p : PrimeSpectrum R) :
    mk ((L.tensorProduct K).residueFiber p) = mk (L.residueFiber p) * mk (K.residueFiber p) := by
  simp only [InvertibleSheaf.residueFiber_def, ← pullback_mk, mk_tensorProduct, pullback_mul]

/-- Taking the residue fibre of a pulled-back line bundle pulls its class back along the
composite of the fibre projection and the original morphism. -/
@[simp]
lemma mk_residueFiber_pullback (g : X ⟶ Y) (L : InvertibleSheaf Y) (p : PrimeSpectrum R) :
    mk (((InvertibleSheaf.pullback g).obj L).residueFiber p) =
      pullback (Limits.pullback.fst (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField) ≫ g) (mk L) := by
  simp only [InvertibleSheaf.residueFiber_def, ← pullback_mk, pullback_comp]

end ResidueFiber

/-- Pullback of line-bundle classes along a scheme morphism, as a homomorphism of Picard
groups. -/
def pullbackHom (f : X ⟶ Y) : LineBundleClass Y →* LineBundleClass X :=
  MonoidHom.mk' (pullback f) (pullback_mul f)

/-- The Picard group homomorphism `pullbackHom f` is pullback of line-bundle classes. -/
@[simp]
lemma pullbackHom_apply (f : X ⟶ Y) (a : LineBundleClass Y) : pullbackHom f a = pullback f a :=
  (rfl)

/-- Pullback of a finite product of line-bundle classes is the product of the pullbacks. -/
@[simp]
lemma pullback_prod {ι : Type*} (f : X ⟶ Y) (s : Finset ι) (a : ι → LineBundleClass Y) :
    pullback f (∏ i ∈ s, a i) = ∏ i ∈ s, pullback f (a i) := by
  simpa only [pullbackHom_apply] using map_prod (pullbackHom f) a s

/-- Pullback of line-bundle classes is compatible with inverses: `[f^*L⁻¹] = [f^*L]⁻¹`. -/
@[simp]
lemma pullback_inv (f : X ⟶ Y) (a : LineBundleClass Y) : pullback f a⁻¹ = (pullback f a)⁻¹ := by
  simpa only [pullbackHom_apply] using map_inv (pullbackHom f) a

/-- Pullback of line-bundle classes preserves division. -/
@[simp↓]
lemma pullback_div (f : X ⟶ Y) (a b : LineBundleClass Y) :
    pullback f (a / b) = pullback f a / pullback f b := by
  simpa only [pullbackHom_apply] using map_div (pullbackHom f) a b

/-- For a section `e` of `π`, the quotient of a class `c` by `π^* e^* c` is trivial along `e`. -/
theorem pullback_div_pullback_pullback_eq_one {π : X ⟶ Y} {e : Y ⟶ X} (he : e ≫ π = 𝟙 Y)
    (c : LineBundleClass X) : pullback e (c / pullback π (pullback e c)) = 1 := by
  rw [pullback_div, pullback_pullback_of_comp_eq_id he, div_self']

/-- Pullback of line-bundle classes is compatible with natural powers: `[f^*(L^n)] = [f^*L]^n`. -/
@[simp]
lemma pullback_pow (f : X ⟶ Y) (a : LineBundleClass Y) (n : ℕ) :
    pullback f (a ^ n) = pullback f a ^ n := by
  simpa only [pullbackHom_apply] using map_pow (pullbackHom f) a n

/-- Pullback of line-bundle classes is compatible with integer powers: `[f^*(L^n)] = [f^*L]^n`. -/
@[simp]
lemma pullback_zpow (f : X ⟶ Y) (a : LineBundleClass Y) (n : ℤ) :
    pullback f (a ^ n) = pullback f a ^ n := by
  simpa only [pullbackHom_apply] using map_zpow (pullbackHom f) a n

/-- Pullback of Picard groups along the identity is the identity. -/
@[simp]
lemma pullbackHom_id (X : Scheme.{u}) : pullbackHom (𝟙 X) = MonoidHom.id _ :=
  MonoidHom.ext pullback_id

/-- Pullback of Picard groups is contravariantly functorial under composition. -/
@[simp]
lemma pullbackHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackHom f).comp (pullbackHom g) = pullbackHom (f ≫ g) :=
  MonoidHom.ext (pullback_comp f g)

/-- An isomorphism of schemes `e : X ≅ Y` induces a group isomorphism
`LineBundleClass Y ≃* LineBundleClass X` by pullback along `e.hom`, with inverse pullback along
`e.inv`. -/
def pullbackEquiv (e : X ≅ Y) : LineBundleClass Y ≃* LineBundleClass X where
  toFun := pullback e.hom
  invFun := pullback e.inv
  left_inv a := by rw [pullback_comp, e.inv_hom_id, pullback_id]
  right_inv a := by rw [pullback_comp, e.hom_inv_id, pullback_id]
  map_mul' := pullback_mul e.hom

/-- `pullbackEquiv e` acts by pullback along `e.hom`. -/
@[simp]
lemma pullbackEquiv_apply (e : X ≅ Y) (a : LineBundleClass Y) :
    pullbackEquiv e a = pullback e.hom a :=
  (rfl)

/-- The inverse of `pullbackEquiv e` is `pullbackEquiv e.symm`. -/
@[simp]
lemma pullbackEquiv_symm (e : X ≅ Y) : (pullbackEquiv e).symm = pullbackEquiv e.symm :=
  MulEquiv.ext fun _ ↦ rfl

/-- The underlying group homomorphism of `pullbackEquiv e` is `pullbackHom e.hom`. -/
@[simp]
lemma toMonoidHom_pullbackEquiv (e : X ≅ Y) :
    (pullbackEquiv e : LineBundleClass Y →* LineBundleClass X) = pullbackHom e.hom :=
  MonoidHom.ext fun _ ↦ rfl

/-- `pullbackEquiv` of the identity scheme isomorphism is the identity group equivalence. -/
@[simp]
lemma pullbackEquiv_refl (X : Scheme.{u}) :
    pullbackEquiv (Iso.refl X) = MulEquiv.refl (LineBundleClass X) :=
  MulEquiv.ext pullback_id

/-- `pullbackEquiv` reverses composition of scheme isomorphisms. -/
@[simp]
lemma pullbackEquiv_trans (e : X ≅ Y) (f : Y ≅ Z) :
    pullbackEquiv (e ≪≫ f) = (pullbackEquiv f).trans (pullbackEquiv e) :=
  MulEquiv.ext fun a ↦ (pullback_comp e.hom f.hom a).symm

/-- Triviality on all residue fibres implies triviality on every field-valued fibre: the fibre over
`b : Spec K ⟶ S` maps to the residue fibre over the image of the closed point. -/
theorem pullback_eq_one_of_fiberwise_trivial (c : LineBundleClass X) (f : X ⟶ Y)
    (hc : ∀ t, pullback (f.fiberι t) c = 1) {K : Type u} [Field K] (b : Spec (.of K) ⟶ Y) :
    pullback (Limits.pullback.fst f b) c = 1 := by
  let t := b (IsLocalRing.closedPoint K)
  let k := Spec.map (Y.descResidueField (Scheme.stalkClosedPointTo b))
  have hk : k ≫ Y.fromSpecResidueField t = b :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y b
  let q : Limits.pullback f b ⟶ f.fiber t := Limits.pullback.mapSnd f _ b k hk
  have hq : q ≫ f.fiberι t = Limits.pullback.fst f b := Limits.pullback.mapSnd_fst _ _ _ _ _
  rw [← hq, ← pullback_comp, hc t, pullback_one]

end LineBundleClass

/-- The Picard group of a scheme, with pullback along morphisms. -/
-- Expose the object type so maps can be evaluated directly on line-bundle classes.
@[expose]
noncomputable def lineBundleClassFunctor : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj X := CommGrpCat.of (LineBundleClass X.unop)
  map f := CommGrpCat.ofHom (LineBundleClass.pullbackHom f.unop)
  map_id X := by
    rw [unop_id, LineBundleClass.pullbackHom_id, CommGrpCat.ofHom_id]
  map_comp f g := by
    rw [unop_comp, ← LineBundleClass.pullbackHom_comp, CommGrpCat.ofHom_comp]

/-- The Picard functor acts on line-bundle classes by pullback. -/
@[simp]
theorem lineBundleClassFunctor_map_apply {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (a : LineBundleClass X.unop) :
    lineBundleClassFunctor.map f a = LineBundleClass.pullback f.unop a :=
  LineBundleClass.pullbackHom_apply _ a

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry (LineBundleClass)

universe u

variable {X Y Z : Scheme.{u}}

/-- Pullback of line-bundle classes along a scheme morphism `f : X ⟶ Y`, packaged as a `ℤ`-linear
map on the additively written Picard groups. -/
noncomputable def picardPullbackLinearMap (f : X ⟶ Y) :
    Additive (LineBundleClass Y) →ₗ[ℤ] Additive (LineBundleClass X) :=
  (MonoidHom.toAdditive (LineBundleClass.pullbackHom f)).toIntLinearMap

/-- `picardPullbackLinearMap f` acts on underlying multiplicative classes by
`LineBundleClass.pullback`. -/
@[simp]
lemma toMul_picardPullbackLinearMap_apply (f : X ⟶ Y) (a : Additive (LineBundleClass Y)) :
    (f.picardPullbackLinearMap a).toMul = LineBundleClass.pullback f a.toMul := by
  simp [picardPullbackLinearMap]

/-- `picardPullbackLinearMap f` sends `Additive.ofMul a` to
`Additive.ofMul (LineBundleClass.pullback f a)`. -/
@[simp]
lemma picardPullbackLinearMap_ofMul (f : X ⟶ Y) (a : LineBundleClass Y) :
    f.picardPullbackLinearMap (Additive.ofMul a) =
      Additive.ofMul (LineBundleClass.pullback f a) := by
  simp [picardPullbackLinearMap]

/-- Pullback along the identity morphism is the identity `ℤ`-linear map. -/
@[simp]
lemma picardPullbackLinearMap_id (X : Scheme.{u}) :
    picardPullbackLinearMap (𝟙 X) = LinearMap.id := by
  ext a
  simp

/-- `picardPullbackLinearMap` is contravariantly functorial under composition of scheme
morphisms. -/
@[simp]
lemma picardPullbackLinearMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    picardPullbackLinearMap (f ≫ g) = f.picardPullbackLinearMap ∘ₗ g.picardPullbackLinearMap := by
  ext a
  simp [LineBundleClass.pullback_comp]

end AlgebraicGeometry.Scheme.Hom
