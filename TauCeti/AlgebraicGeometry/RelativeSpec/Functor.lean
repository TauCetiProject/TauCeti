/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Functoriality of relative Spec

A morphism of quasi-coherent commutative algebras on a scheme induces a morphism of
relative spectra in the opposite direction. On each affine open, this is the spectrum
of the induced algebra homomorphism on sections. These chart maps determine the global
morphism uniquely and commute with the structure morphisms to the base.

We package this construction as `TauCeti.AlgebraicGeometry.relativeSpec`, from the
opposite category of quasi-coherent algebras to affine schemes over the base. The
functor provides the geometric side of the correspondence between quasi-coherent
commutative algebras and affine schemes over the base, and is an input to the natural
universal property of relative Spec.

Isomorphisms of affine schemes over the base have isomorphisms of schemes as underlying
morphisms (`TauCeti.AlgebraicGeometry.AffineSchemeOver.isIso_left`,
`TauCeti.AlgebraicGeometry.AffineSchemeOver.inv_left_hom_left`). These are stated for
`AffineSchemeOver` itself because instance search does not find the comma-category forms for
morphisms of `AffineSchemeOver X`.

The file also defines the forgetful functor
`TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.forget` from quasi-coherent algebras to
quasicoherent sheaves.

## References

* The Stacks Project, Tag 01LL (relative spectrum).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §1.3.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

namespace TauCeti

universe u

noncomputable section

variable {X : Scheme.{u}}

variable {A B C : CommMon X.Modules}
  [A.X.IsQuasicoherent] [B.X.IsQuasicoherent] [C.X.IsQuasicoherent]

/-- The relative spectrum of an algebra morphism, contravariant in the algebra. -/
def _root_.CategoryTheory.CommMon.relativeSpecMap (f : A ⟶ B) :
    B.relativeSpec ⟶ A.relativeSpec :=
  relativeGluingDataMap A.coequifibered_toSectionsPresheaf B.coequifibered_toSectionsPresheaf
    ((toOpensFunctor X).op.whiskerLeft (CommMon.sectionsPresheafMap f))

/-- The map of relative spectra is the morphism of glued schemes induced by the algebra morphism on
sections over the affine opens. -/
lemma _root_.CategoryTheory.CommMon.relativeSpecMap_def (f : A ⟶ B) :
    CommMon.relativeSpecMap f =
      relativeGluingDataMap A.coequifibered_toSectionsPresheaf B.coequifibered_toSectionsPresheaf
        ((toOpensFunctor X).op.whiskerLeft (CommMon.sectionsPresheafMap f)) :=
  (rfl)

/-- On an affine chart, the relative-spectrum map is Spec of the algebra map on sections. -/
@[reassoc (attr := simp)]
lemma _root_.CategoryTheory.CommMon.relativeSpecCover_f_relativeSpecMap
    (f : A ⟶ B) (U : X.AffineZariskiSite) :
    B.relativeSpecCover.f U ≫ CommMon.relativeSpecMap f =
      Spec.map (CommRingCat.ofHom (CommMon.sectionsAlgHom f U.val).toRingHom) ≫
        A.relativeSpecCover.f U := by
  rw [CommMon.relativeSpecCover_f, CommMon.relativeSpecCover_f]
  refine (relativeGluingDataChart_relativeGluingDataMap A.coequifibered_toSectionsPresheaf
    B.coequifibered_toSectionsPresheaf _ U).trans ?_
  rw [Functor.whiskerLeft_app]
  exact congrArg (Spec.map · ≫ relativeGluingDataChart A.coequifibered_toSectionsPresheaf U)
    (CommMon.sectionsPresheafMap_app f _)

/-- Maps out of a relative spectrum are determined on its affine charts. -/
@[ext]
lemma _root_.CategoryTheory.CommMon.relativeSpec_hom_ext (A : CommMon X.Modules)
    [A.X.IsQuasicoherent] {T : Scheme.{u}} (f g : A.relativeSpec ⟶ T)
    (h : ∀ U : X.AffineZariskiSite,
      A.relativeSpecCover.f U ≫ f = A.relativeSpecCover.f U ≫ g) : f = g :=
  colimit.hom_ext h

/-- The relative-spectrum map commutes with the structure morphism to the base. -/
@[reassoc (attr := simp)]
lemma _root_.CategoryTheory.CommMon.relativeSpecMap_relativeSpecToBase (f : A ⟶ B) :
    CommMon.relativeSpecMap f ≫ A.relativeSpecToBase = B.relativeSpecToBase :=
  relativeGluingDataMap_toBase _ _ (by
    rw [← Functor.whiskerLeft_comp, CommMon.toSectionsPresheaf_comp_sectionsPresheafMap])

@[simp]
lemma _root_.CategoryTheory.CommMon.relativeSpecMap_id (A : CommMon X.Modules)
    [A.X.IsQuasicoherent] : CommMon.relativeSpecMap (𝟙 A) = 𝟙 A.relativeSpec := by
  rw [CommMon.relativeSpecMap, CommMon.sectionsPresheafMap_id, Functor.whiskerLeft_id']
  exact relativeGluingDataMap_id _

@[simp]
lemma _root_.CategoryTheory.CommMon.relativeSpecMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    CommMon.relativeSpecMap (f ≫ g) = CommMon.relativeSpecMap g ≫ CommMon.relativeSpecMap f := by
  rw [CommMon.relativeSpecMap, CommMon.sectionsPresheafMap_comp, Functor.whiskerLeft_comp]
  exact (relativeGluingDataMap_comp ..).symm

/-- The relative spectrum of an isomorphism of algebras is an isomorphism. -/
instance _root_.CategoryTheory.CommMon.isIso_relativeSpecMap (f : A ⟶ B) [IsIso f] :
    IsIso (CommMon.relativeSpecMap f) :=
  ⟨CommMon.relativeSpecMap (inv f), by
    rw [← CommMon.relativeSpecMap_comp, IsIso.inv_hom_id, CommMon.relativeSpecMap_id], by
    rw [← CommMon.relativeSpecMap_comp, IsIso.hom_inv_id, CommMon.relativeSpecMap_id]⟩

namespace AlgebraicGeometry

/-- Quasi-coherent commutative algebras on a scheme, with algebra morphisms. -/
abbrev QuasicoherentAlgebra (X : Scheme.{u}) :=
  (show ObjectProperty (CommMon X.Modules) from fun A ↦ A.X.IsQuasicoherent).FullSubcategory

instance (A : QuasicoherentAlgebra X) : A.obj.X.IsQuasicoherent := A.property

variable (X) in
/-- The forgetful functor from quasicoherent commutative `𝒪_X`-algebras to quasicoherent
sheaves, sending an algebra to its underlying module. -/
def QuasicoherentAlgebra.forget : QuasicoherentAlgebra X ⥤ QuasicoherentSheaf X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommMon.forget X.Modules) fun A ↦ A.property

/-- The underlying module of `(QuasicoherentAlgebra.forget X).obj A` is that of `A`. -/
@[simp]
theorem QuasicoherentAlgebra.forget_obj_obj (A : QuasicoherentAlgebra X) :
    ((QuasicoherentAlgebra.forget X).obj A).obj = A.obj.X :=
  (rfl)

/-- The underlying module of `(QuasicoherentAlgebra.forget X).obj A` is that of `A`, as an
isomorphism. -/
def QuasicoherentAlgebra.forgetObjIso (A : QuasicoherentAlgebra X) :
    ((QuasicoherentAlgebra.forget X).obj A).obj ≅ A.obj.X :=
  eqToIso (forget_obj_obj A)

@[simp]
theorem QuasicoherentAlgebra.forgetObjIso_hom (A : QuasicoherentAlgebra X) :
    (forgetObjIso A).hom = eqToHom (forget_obj_obj A) :=
  (rfl)

@[simp]
theorem QuasicoherentAlgebra.forgetObjIso_inv (A : QuasicoherentAlgebra X) :
    (forgetObjIso A).inv = eqToHom (forget_obj_obj A).symm :=
  (rfl)

/-- Under the identifications `QuasicoherentAlgebra.forgetObjIso`, the forgetful functor sends an
algebra morphism to its underlying module morphism. -/
@[simp]
theorem QuasicoherentAlgebra.forget_map_hom {A A' : QuasicoherentAlgebra X} (f : A ⟶ A') :
    ((QuasicoherentAlgebra.forget X).map f).hom =
      (forgetObjIso A).hom ≫ f.hom.hom.hom ≫ (forgetObjIso A').inv :=
  (Category.id_comp _).symm.trans (Category.comp_id _).symm

/-- An isomorphism of quasi-coherent algebras is an epimorphism of the underlying module
sheaves. -/
theorem QuasicoherentAlgebra.epi_hom_hom_hom_of_isIso {A A' : QuasicoherentAlgebra X}
    (f : A ⟶ A') [IsIso f] : Epi f.hom.hom.hom :=
  SplitEpi.epi ⟨(inv f).hom.hom.hom, congrArg (fun φ ↦ φ.hom.hom.hom) (IsIso.inv_hom_id f)⟩

/-- Affine schemes over `X`: the structure morphism, not necessarily the scheme, is affine.
Morphisms are arbitrary scheme morphisms over `X`. -/
abbrev AffineSchemeOver (X : Scheme.{u}) :=
  MorphismProperty.Over (@IsAffineHom : MorphismProperty Scheme.{u})
    (⊤ : MorphismProperty Scheme.{u}) X

instance : Category (AffineSchemeOver X) :=
  MorphismProperty.Comma.instCategory _ _ _ _ _

instance (V : AffineSchemeOver X) : IsAffineHom V.hom := V.prop

/-- The underlying morphism of schemes of an isomorphism of affine schemes over `X` is an
isomorphism. -/
instance AffineSchemeOver.isIso_left {V W : AffineSchemeOver X} (φ : V ⟶ W) [IsIso φ] :
    IsIso φ.left :=
  (MorphismProperty.Comma.forget _ _ _ _ _ ⋙ Comma.fst _ _).map_isIso φ

/-- The underlying morphisms of an isomorphism of affine schemes over `X` and of its inverse
compose to the identity of the source. -/
@[reassoc (attr := simp)]
lemma AffineSchemeOver.hom_left_inv_left {V W : AffineSchemeOver X} (e : V ≅ W) :
    e.hom.left ≫ e.inv.left = 𝟙 V.left :=
  ((MorphismProperty.Comma.forget _ _ _ _ _ ⋙ Comma.fst _ _).mapIso e).hom_inv_id

/-- The underlying morphisms of the inverse of an isomorphism of affine schemes over `X` and of
the isomorphism compose to the identity of the target. -/
@[reassoc (attr := simp)]
lemma AffineSchemeOver.inv_left_hom_left {V W : AffineSchemeOver X} (e : V ≅ W) :
    e.inv.left ≫ e.hom.left = 𝟙 W.left :=
  ((MorphismProperty.Comma.forget _ _ _ _ _ ⋙ Comma.fst _ _).mapIso e).inv_hom_id

/-- Relative Spec as a contravariant functor from quasi-coherent commutative algebras to
schemes affine over the base. -/
@[expose]
def relativeSpec (X : Scheme.{u}) : (QuasicoherentAlgebra X)ᵒᵖ ⥤ AffineSchemeOver X where
  obj A := MorphismProperty.Over.mk ⊤ A.unop.obj.relativeSpecToBase inferInstance
  map f := MorphismProperty.Over.homMk (CommMon.relativeSpecMap f.unop.hom)
    (CommMon.relativeSpecMap_relativeSpecToBase f.unop.hom)
  map_id A := by
    apply MorphismProperty.Over.Hom.ext
    exact CommMon.relativeSpecMap_id A.unop.obj
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    exact CommMon.relativeSpecMap_comp g.unop.hom f.unop.hom

@[simp]
lemma relativeSpec_obj_left (A : (QuasicoherentAlgebra X)ᵒᵖ) :
    ((relativeSpec X).obj A).left = A.unop.obj.relativeSpec :=
  (rfl)

@[simp]
lemma relativeSpec_obj_hom (A : (QuasicoherentAlgebra X)ᵒᵖ) :
    ((relativeSpec X).obj A).hom = A.unop.obj.relativeSpecToBase :=
  (rfl)

@[simp]
lemma relativeSpec_map_left {A B : (QuasicoherentAlgebra X)ᵒᵖ} (f : A ⟶ B) :
    ((relativeSpec X).map f).left = CommMon.relativeSpecMap f.unop.hom :=
  (rfl)

end AlgebraicGeometry

end

end TauCeti
