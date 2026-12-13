/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.LocallyInduced.Adjunction
public import TauCeti.CategoryTheory.Bicategory.Adj.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Bicategory

/-!
# Adjunction transfer through a horizontal representation

An adjunction between singleton paths corresponds to an adjunction between the same generators
in the represented horizontal bicategory. The correspondence includes the specified unit and
counit, conjugated by the binary and nullary comparison cells. Its inverse is the action of
singleton inclusion on adjunctions, and the two round trips recover the entire adjunction data.
The identity and composite comparisons are isomorphisms of specified adjunctions, with the
given nullary and binary representation cells as their components.

Only a horizontal representation is needed. In particular the construction applies when the
vertical generating quiver is empty; it does not ask for nonexistent vertical identity
generators. Applying the same construction to the transpose transfers vertical adjunctions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.7.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory.HorizontalRepresentation

open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory

variable {O : Type u} {H : Quiver.{h} O} {V : Category.{v} O}
  {D : StrictDoubleCategory.{s} O (pathCategory O H) V}
  (R : D.HorizontalRepresentation) {a b : R.GeneratorBicategory}
  {f : a ⟶ b} {g : b ⟶ a}

/-- Transfer specified adjunctions between singleton paths to adjunctions between generators.
The inverse is Mathlib's action of the singleton inclusion pseudofunctor on adjunctions. -/
def singletonAdjunctionEquiv :
    (R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g) ≃ (f ⊣ g) :=
  R.inductionData.adjunctionEquiv.symm

/-- The transferred unit starts at the chosen identity generator and ends at the chosen
composite, using the inverse nullary comparison and the forward binary comparison. -/
@[simp]
theorem singletonAdjunctionEquiv_unit_hom
    (adj : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g) :
    (R.singletonAdjunctionEquiv adj).unit.hom =
      (R.unitIso a.obj).inv ≫ adj.unit ≫ (R.mulIso f g).hom :=
  (congrArg (fun adj ↦ adj.unit.hom)
    (R.inductionData.adjunctionEquiv_symm_apply adj)).trans
      (R.inductionData.liftAdjunction_unit_hom adj)

/-- The transferred counit uses the inverse binary comparison and the forward nullary
comparison. The right adjoint occurs first in this binary composite. -/
@[simp]
theorem singletonAdjunctionEquiv_counit_hom
    (adj : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g) :
    (R.singletonAdjunctionEquiv adj).counit.hom =
      (R.mulIso g f).inv ≫ adj.counit ≫ (R.unitIso b.obj).hom :=
  (congrArg (fun adj ↦ adj.counit.hom)
    (R.inductionData.adjunctionEquiv_symm_apply adj)).trans
      (R.inductionData.liftAdjunction_counit_hom adj)

/-- The inverse transfer is the existing pseudofunctor action on specified adjunctions. -/
@[simp]
theorem singletonAdjunctionEquiv_symm_apply (adj : f ⊣ g) :
    R.singletonAdjunctionEquiv.symm adj = R.singletonPseudofunctor.mapAdjunction adj :=
  R.inductionData.adjunctionEquiv_apply adj

/-- The singleton pseudofunctor on specified adjunction arrows is inverse transfer,
including the adjoint-arrow wrappers. -/
theorem singletonPseudofunctor_mapAdj_map {a b : Adj R.GeneratorBicategory} (A : a ⟶ b) :
    R.singletonPseudofunctor.mapAdj.map A =
      Adj.Hom.mk (R.singletonAdjunctionEquiv.symm A.adj) := by
  rw [singletonAdjunctionEquiv_symm_apply]
  -- By definition, `mapAdj.map A` is `Adj.Hom.mk (mapAdjunction A.adj)`.
  rfl

/-- The unit on singleton paths reverses the changes made by the forward transfer. -/
theorem singletonAdjunctionEquiv_symm_unit (adj : f ⊣ g) :
    (R.singletonAdjunctionEquiv.symm adj).unit =
      (R.unitIso a.obj).hom ≫ adj.unit.hom ≫ (R.mulIso f g).inv := by
  rw [singletonAdjunctionEquiv_symm_apply]
  rfl

/-- The counit on singleton paths reverses the changes made by the forward transfer. -/
theorem singletonAdjunctionEquiv_symm_counit (adj : f ⊣ g) :
    (R.singletonAdjunctionEquiv.symm adj).counit =
      (R.mulIso g f).hom ≫ adj.counit.hom ≫ (R.unitIso b.obj).inv := by
  rw [singletonAdjunctionEquiv_symm_apply]
  rfl

/-- The identity adjunction on generators transfers to the identity path adjunction through
the chosen nullary comparison. This is an isomorphism of full specified adjunctions. -/
def singletonAdjunctionIdIso (a : R.GeneratorBicategory) :
    @Iso ((Adj.mk (R.singletonPseudofunctor.obj a) : Adj D.HorizontalBicategory) ⟶
        Adj.mk (R.singletonPseudofunctor.obj a)) inferInstance
      (Adj.Hom.mk (R.singletonAdjunctionEquiv.symm (Adjunction.id a)))
      (𝟙 (Adj.mk (R.singletonPseudofunctor.obj a))) :=
  Adj.iso₂Mk (R.unitIso a.obj).symm (R.unitIso a.obj) (by
    simpa only [Pseudofunctor.mapAdjunctionIdIso_hom_τl,
      Pseudofunctor.mapAdjunctionIdIso_hom_τr, ← singletonAdjunctionEquiv_symm_apply,
      BicategoryInductionData.inclusion_mapId, inductionData_mapUnit, Iso.symm_hom,
      Iso.symm_inv] using
      (R.singletonPseudofunctor.mapAdjunctionIdIso a).hom.conjugateEquiv_τl)

@[simp]
theorem singletonAdjunctionIdIso_hom_τl (a : R.GeneratorBicategory) :
    (R.singletonAdjunctionIdIso a).hom.τl = (R.unitIso a.obj).inv := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_hom_τr (a : R.GeneratorBicategory) :
    (R.singletonAdjunctionIdIso a).hom.τr = (R.unitIso a.obj).hom := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_inv_τl (a : R.GeneratorBicategory) :
    (R.singletonAdjunctionIdIso a).inv.τl = (R.unitIso a.obj).hom := (rfl)

@[simp]
theorem singletonAdjunctionIdIso_inv_τr (a : R.GeneratorBicategory) :
    (R.singletonAdjunctionIdIso a).inv.τr = (R.unitIso a.obj).inv := (rfl)

variable {c : R.GeneratorBicategory} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- Transfer two singleton-path adjunctions to generators, compose there, and transfer back.
The result is isomorphic to their path composite through the chosen binary comparisons,
including the specified units and counits. -/
def singletonAdjunctionCompIso
    (adj₁ : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g)
    (adj₂ : R.singletonPseudofunctor.map f₂ ⊣ R.singletonPseudofunctor.map g₂) :
    @Iso ((Adj.mk (R.singletonPseudofunctor.obj a) : Adj D.HorizontalBicategory) ⟶
        Adj.mk (R.singletonPseudofunctor.obj c)) inferInstance
      (Adj.Hom.mk (R.singletonAdjunctionEquiv.symm
        ((R.singletonAdjunctionEquiv adj₁).comp (R.singletonAdjunctionEquiv adj₂))))
      (Adj.Hom.mk adj₁ ≫ Adj.Hom.mk adj₂) :=
  Adj.iso₂Mk (R.mulIso f f₂).symm (R.mulIso g₂ g) (by
    simpa only [Adj.comp_adj, Adj.comp_l, Adj.comp_r, ← singletonAdjunctionEquiv_symm_apply,
      Equiv.symm_apply_apply, BicategoryInductionData.inclusion_mapComp,
      inductionData_mapMul, Iso.symm_hom, Iso.symm_inv] using
      R.singletonPseudofunctor.conjugateEquiv_mapComp
        (R.singletonAdjunctionEquiv adj₁) (R.singletonAdjunctionEquiv adj₂))

@[simp]
theorem singletonAdjunctionCompIso_hom_τl
    (adj₁ : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g)
    (adj₂ : R.singletonPseudofunctor.map f₂ ⊣ R.singletonPseudofunctor.map g₂) :
    (R.singletonAdjunctionCompIso adj₁ adj₂).hom.τl = (R.mulIso f f₂).inv := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_hom_τr
    (adj₁ : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g)
    (adj₂ : R.singletonPseudofunctor.map f₂ ⊣ R.singletonPseudofunctor.map g₂) :
    (R.singletonAdjunctionCompIso adj₁ adj₂).hom.τr = (R.mulIso g₂ g).hom := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_inv_τl
    (adj₁ : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g)
    (adj₂ : R.singletonPseudofunctor.map f₂ ⊣ R.singletonPseudofunctor.map g₂) :
    (R.singletonAdjunctionCompIso adj₁ adj₂).inv.τl = (R.mulIso f f₂).hom := (rfl)

@[simp]
theorem singletonAdjunctionCompIso_inv_τr
    (adj₁ : R.singletonPseudofunctor.map f ⊣ R.singletonPseudofunctor.map g)
    (adj₂ : R.singletonPseudofunctor.map f₂ ⊣ R.singletonPseudofunctor.map g₂) :
    (R.singletonAdjunctionCompIso adj₁ adj₂).inv.τr = (R.mulIso g₂ g).inv := (rfl)

end TauCeti.StrictDoubleCategory.HorizontalRepresentation
