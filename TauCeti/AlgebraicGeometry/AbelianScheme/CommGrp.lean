/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp

/-!
# Homomorphisms of commutative abelian schemes as morphisms of commutative group objects

For abelian schemes `A` and `B` over `S` whose group laws are commutative, the homomorphisms
`A ⟶ B` are the morphisms `CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver` of commutative group objects.
The category of commutative group objects is preadditive, so this correspondence is used to add
homomorphisms and to speak of ring actions on abelian schemes.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.homEquivCommGrp`: the bijection.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isoOfCommGrpIso`: an isomorphism of commutative group
  objects between abelian schemes is an isomorphism of abelian schemes.
* `TauCeti.AlgebraicGeometry.AbelianScheme.commGrpIsoOfIso`: the converse.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B C : AbelianScheme S}
  [IsCommMonObj A.toOver] [IsCommMonObj B.toOver] [IsCommMonObj C.toOver]

variable (A B) in
/-- Homomorphisms of commutative abelian schemes are the morphisms of the underlying commutative
group objects. -/
def homEquivCommGrp : (A ⟶ B) ≃ (CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver) where
  toFun f := CommGrp.homMk (A := .mk A.toOver) (B := .mk B.toOver) (toOverHom f)
  invFun g := homMk g.hom.hom.hom (IsMonHom.one_hom g.hom.hom.hom) (IsMonHom.mul_hom g.hom.hom.hom)
  left_inv f := toOverHom_injective (by simp)
  right_inv g := CommGrp.hom_ext _ _ (by simp)

@[simp]
theorem homEquivCommGrp_apply_hom_hom_hom (f : A ⟶ B) :
    (homEquivCommGrp A B f).hom.hom.hom = toOverHom f :=
  CommGrp.homMk_hom_hom_hom _

@[simp]
theorem toOverHom_homEquivCommGrp_symm_apply (g : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver) :
    toOverHom ((homEquivCommGrp A B).symm g) = g.hom.hom.hom :=
  toOverHom_homMk _ _ _

@[simp]
theorem homEquivCommGrp_id : homEquivCommGrp A A (𝟙 A) = 𝟙 (CommGrp.mk A.toOver) :=
  CommGrp.hom_ext _ _ ((homEquivCommGrp_apply_hom_hom_hom _).trans (toOverHom_id A))

@[simp]
theorem homEquivCommGrp_comp (f : A ⟶ B) (g : B ⟶ C) :
    homEquivCommGrp A C (f ≫ g) = homEquivCommGrp A B f ≫ homEquivCommGrp B C g :=
  CommGrp.hom_ext _ _ <| by
    rw [homEquivCommGrp_apply_hom_hom_hom, toOverHom_comp, CommGrp.comp_hom, Grp.comp_hom_hom,
      homEquivCommGrp_apply_hom_hom_hom, homEquivCommGrp_apply_hom_hom_hom]

@[simp]
theorem homEquivCommGrp_symm_id :
    (homEquivCommGrp A A).symm (𝟙 (CommGrp.mk A.toOver)) = 𝟙 A := by
  rw [Equiv.symm_apply_eq, homEquivCommGrp_id]

@[simp]
theorem homEquivCommGrp_symm_comp (f : CommGrp.mk A.toOver ⟶ CommGrp.mk B.toOver)
    (g : CommGrp.mk B.toOver ⟶ CommGrp.mk C.toOver) :
    (homEquivCommGrp A C).symm (f ≫ g) =
      (homEquivCommGrp A B).symm f ≫ (homEquivCommGrp B C).symm g := by
  rw [Equiv.symm_apply_eq, homEquivCommGrp_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An isomorphism of the commutative group objects of two commutative abelian schemes is an
isomorphism of abelian schemes. -/
def isoOfCommGrpIso (e : CommGrp.mk A.toOver ≅ CommGrp.mk B.toOver) : A ≅ B where
  hom := (homEquivCommGrp A B).symm e.hom
  inv := (homEquivCommGrp B A).symm e.inv
  hom_inv_id := by rw [← homEquivCommGrp_symm_comp, e.hom_inv_id, homEquivCommGrp_symm_id]
  inv_hom_id := by rw [← homEquivCommGrp_symm_comp, e.inv_hom_id, homEquivCommGrp_symm_id]

@[simp] theorem isoOfCommGrpIso_hom (e : CommGrp.mk A.toOver ≅ CommGrp.mk B.toOver) :
    (isoOfCommGrpIso e).hom = (homEquivCommGrp A B).symm e.hom := (rfl)

@[simp] theorem isoOfCommGrpIso_inv (e : CommGrp.mk A.toOver ≅ CommGrp.mk B.toOver) :
    (isoOfCommGrpIso e).inv = (homEquivCommGrp B A).symm e.inv := (rfl)

/-- An isomorphism of commutative abelian schemes is an isomorphism of their commutative group
objects. -/
def commGrpIsoOfIso (e : A ≅ B) : CommGrp.mk A.toOver ≅ CommGrp.mk B.toOver where
  hom := homEquivCommGrp A B e.hom
  inv := homEquivCommGrp B A e.inv
  hom_inv_id := by rw [← homEquivCommGrp_comp, e.hom_inv_id, homEquivCommGrp_id]
  inv_hom_id := by rw [← homEquivCommGrp_comp, e.inv_hom_id, homEquivCommGrp_id]

@[simp] theorem commGrpIsoOfIso_hom (e : A ≅ B) :
    (commGrpIsoOfIso e).hom = homEquivCommGrp A B e.hom := (rfl)

@[simp] theorem commGrpIsoOfIso_inv (e : A ≅ B) :
    (commGrpIsoOfIso e).inv = homEquivCommGrp B A e.inv := (rfl)

@[simp]
theorem isoOfCommGrpIso_commGrpIsoOfIso (e : A ≅ B) : isoOfCommGrpIso (commGrpIsoOfIso e) = e :=
  Iso.ext (by simp)

@[simp]
theorem commGrpIsoOfIso_isoOfCommGrpIso (e : CommGrp.mk A.toOver ≅ CommGrp.mk B.toOver) :
    commGrpIsoOfIso (isoOfCommGrpIso e) = e :=
  Iso.ext (by simp)

end TauCeti.AlgebraicGeometry.AbelianScheme

end
