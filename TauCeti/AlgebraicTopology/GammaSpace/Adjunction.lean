/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.VerySpecial
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The zeroth Postnikov projection of a very special Γ-space

The components of the underlying diagram determine the functor to abelian
groups. The Eilenberg–Mac Lane Γ-space construction is its fully faithful
right adjoint. This is the point-set adjunction, before localization.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial SSet

universe u

namespace TauCeti.GammaSpace

/-- Components, expressed in the coordinates of the two presentations. -/
def componentMap {X Y : VerySpecial.{u}} (f : X ⟶ Y) :
    GammaSet.ofGroup.obj X.group ⟶ GammaSet.ofGroup.obj Y.group :=
  X.coordinates.inv ≫ components.map f.hom ≫ Y.coordinates.hom

/-- Zeroth homotopy group of a very special Γ-space. -/
def piZero : VerySpecial.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.group
  map f := GammaSet.fullyFaithfulOfGroup.preimage (componentMap f)
  map_id X := by
    apply GammaSet.ofGroup.map_injective
    change GammaSet.ofGroup.map (GammaSet.fullyFaithfulOfGroup.preimage
      (X.coordinates.inv ≫ components.map (𝟙 X.space) ≫ X.coordinates.hom)) = _
    rw [Functor.FullyFaithful.map_preimage, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  map_comp {X Y Z} f g := by
    apply GammaSet.ofGroup.map_injective
    rw [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
    change X.coordinates.inv ≫ components.map (f.hom ≫ g.hom) ≫ Z.coordinates.hom =
      (X.coordinates.inv ≫ components.map f.hom ≫ Y.coordinates.hom) ≫
        Y.coordinates.inv ≫ components.map g.hom ≫ Z.coordinates.hom
    rw [CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem ofGroup_map_piZero_map {X Y : VerySpecial.{u}} (f : X ⟶ Y) :
    GammaSet.ofGroup.map (piZero.map f) = componentMap f :=
  GammaSet.fullyFaithfulOfGroup.map_preimage _

/-- The bijection sending a homomorphism to a map of Γ-spaces. -/
def toEMEquiv (X : VerySpecial.{u}) (A : AddCommGrpCat.{u}) :
    (piZero.obj X ⟶ A) ≃ (X ⟶ em.obj A) :=
  GammaSet.fullyFaithfulOfGroup.homEquiv.trans
    ((X.coordinates.symm.homCongr (Iso.refl (GammaSet.ofGroup.obj A))).trans
      ((componentsAdjunction.homEquiv X.space (GammaSet.ofGroup.obj A)).trans
        (InducedCategory.homEquiv (X := X) (Y := em.obj A)).symm))

theorem toEMEquiv_hom (X : VerySpecial.{u}) (A : AddCommGrpCat.{u}) (f : piZero.obj X ⟶ A) :
    (toEMEquiv X A f).hom = componentsAdjunction.homEquiv X.space (GammaSet.ofGroup.obj A)
      (X.coordinates.hom ≫ GammaSet.ofGroup.map f) := by
  change componentsAdjunction.homEquiv X.space (GammaSet.ofGroup.obj A)
    (X.coordinates.hom ≫ GammaSet.ofGroup.map f ≫ 𝟙 _) = _
  erw [Category.comp_id]

/-- Components are left adjoint to Eilenberg–Mac Lane Γ-spaces. -/
def piZeroAdjunction : piZero.{u} ⊣ em :=
  Adjunction.mkOfHomEquiv
    { homEquiv := toEMEquiv
      homEquiv_naturality_left_symm := by
        intro X Y A f g
        obtain ⟨k, rfl⟩ := (toEMEquiv Y A).surjective g
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
        apply InducedCategory.hom_ext
        change f.hom ≫ (toEMEquiv Y A k).hom = _
        erw [toEMEquiv_hom, toEMEquiv_hom, ← Adjunction.homEquiv_naturality_left,
          CategoryTheory.Functor.map_comp, ofGroup_map_piZero_map]
        unfold componentMap
        erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
        rfl
      homEquiv_naturality_right := by
        intro X A B f g
        apply InducedCategory.hom_ext
        change (toEMEquiv X B (f ≫ g)).hom =
          (toEMEquiv X A f).hom ≫ discrete.map (GammaSet.ofGroup.map g)
        erw [toEMEquiv_hom, toEMEquiv_hom, ← Adjunction.homEquiv_naturality_right,
          CategoryTheory.Functor.map_comp, Category.assoc] }

/-- Evaluating a map between discrete Γ-spaces on vertices recovers its
unique underlying group homomorphism. -/
def fullyFaithfulEM : em.{u}.FullyFaithful where
  preimage {A B} f := GammaSet.fullyFaithfulOfGroup.preimage
    (show GammaSet.ofGroup.obj A ⟶ GammaSet.ofGroup.obj B from
      { app b := (f.hom.app b).app (Opposite.op ⦋0⦌)
        naturality _ _ g := NatTrans.congr_app (f.hom.naturality g) _ })
  preimage_map f := GammaSet.fullyFaithfulOfGroup.preimage_map f
  map_preimage {A B} f := by
    apply InducedCategory.hom_ext
    change discrete.map (GammaSet.ofGroup.map (GammaSet.fullyFaithfulOfGroup.preimage _)) = _
    rw [Functor.FullyFaithful.map_preimage]
    ext b d x
    exact (f.hom.app b).naturality_apply (⦋0⦌.const d.unop 0).op x

instance : em.{u}.Full := fullyFaithfulEM.full
instance : em.{u}.Faithful := fullyFaithfulEM.faithful

end TauCeti.GammaSpace
end
end
