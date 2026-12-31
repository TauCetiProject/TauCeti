/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict

/-!
# Strict double functors and strict pseudo double functors

A strict double category `S` gives the strict pseudo double category `OfStrictDouble S`, and a
strict pseudo double category `D` gives the strict double category
`PseudoDoubleCategory.Strict.toStrictDoubleCategory D`. This file makes both constructions
functorial.

A strict pseudo double functor preserves loose identities and loose composition on the nose, and
its comparison cells are the corresponding equality cells; consequently it preserves unit cells
and loose composition of cells up to these equalities
(`TauCeti.StrictPseudoDoubleFunctor.mapCell_unitCell_heq` and
`TauCeti.StrictPseudoDoubleFunctor.mapCell_hcomp_heq`). Between strict pseudo double categories
these properties of a prelax double functor suffice: the constructor
`TauCeti.StrictPseudoDoubleFunctor.ofPrelax` takes the equality cells as comparison cells, whose
coherence laws hold because the associators and unitors on both sides are equality cells.

## Main declarations

* `TauCeti.StrictPseudoDoubleFunctor.ofPrelax`: a strict pseudo double functor between strict
  pseudo double categories from a prelax double functor preserving loose identities, loose
  composition, unit cells and loose composition of cells.
* `TauCeti.StrictDoubleFunctor.toStrictPseudoDoubleFunctor`: the strict pseudo double functor
  `OfStrictDouble S ⥤ OfStrictDouble T` induced by a strict double functor `S ⥤ T`. Vertical
  edges become tight arrows and horizontal edges become loose arrows; to take the horizontal edges
  as tight arrows instead, apply the construction to `TauCeti.StrictDoubleFunctor.transpose`. It
  preserves identities and composition by equality
  (`TauCeti.StrictDoubleFunctor.id_toStrictPseudoDoubleFunctor` and
  `TauCeti.StrictDoubleFunctor.comp_toStrictPseudoDoubleFunctor`).
* `TauCeti.OfStrictDouble.mapIso`: the isomorphism of pseudo double categories induced by a
  double isomorphism of strict double categories.
* `TauCeti.StrictPseudoDoubleFunctor.toStrictDoubleFunctor`: the strict double functor between
  the associated strict double categories induced by a strict pseudo double functor between
  strict pseudo double categories, with `TauCeti.StrictPseudoDoubleFunctor.id_toStrictDoubleFunctor`
  and `TauCeti.StrictPseudoDoubleFunctor.comp_toStrictDoubleFunctor`, and the induced double
  isomorphism `TauCeti.PseudoDoubleIso.toStrictDoubleIso`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §2 and
  Definition 6.1.
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

/-! ### Strict pseudo double functors between strict pseudo double categories -/

namespace StrictPseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  [PseudoDoubleCategory.Strict D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [PseudoDoubleCategory.Strict E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  [PseudoDoubleCategory.Strict K]

/-- A strict pseudo double functor between strict pseudo double categories, from a prelax double
functor that preserves loose identities, loose composition, unit cells and loose composition of
cells. The comparison cells are the equality cells of `mapLoose_id` and `mapLoose_comp`. -/
-- Exposed so that the projections of `ofPrelax F ...` reduce to those of `F` in the dependent
-- types of cells.
@[expose]
def ofPrelax (F : PrelaxDoubleFunctor D E)
    (mapLoose_id : ∀ a : D, F.mapLoose (looseId a) = looseId (F.obj a))
    (mapLoose_comp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
      F.mapLoose (m ⊙ n) = F.mapLoose m ⊙ F.mapLoose n)
    (mapCell_unitCell : ∀ {a c : D} (f : a ⟶ c), F.mapCell (unitCell f) ≍ unitCell (F.map f))
    (mapCell_hcomp : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
      {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
      (α : Cell m n f g) (β : Cell m' n' g h),
      F.mapCell (hcomp α β) ≍ hcomp (F.mapCell α) (F.mapCell β)) :
    StrictPseudoDoubleFunctor D E where
  toPrelaxDoubleFunctor := F
  mapUnit a := GlobularIso.eqToIso (mapLoose_id a).symm
  mapComp m n := GlobularIso.eqToIso (mapLoose_comp m n).symm
  mapUnit_naturality f := by
    rw [GlobularIso.eqToIso_hom, GlobularIso.eqToIso_hom]
    exact (vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq _ _ _ _).2 (mapCell_unitCell f).symm
  mapComp_naturality α β := by
    rw [GlobularIso.eqToIso_hom, GlobularIso.eqToIso_hom]
    exact (vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq _ _ _ _).2 (mapCell_hcomp α β).symm
  -- In both strict pseudo double categories every cell in the three coherence laws is an
  -- equality morphism of `LooseHom`, so each side is a single equality morphism.
  mapComp_assoc m n p := by
    simp only [GlobularIso.eqToIso_hom, Strict.associator_eqToHom,
      Globular.eqToHom_whiskerRight, Globular.whiskerLeft_eqToHom,
      PrelaxDoubleFunctor.mapGlobular_eqToHom, Globular.comp_def, ← LooseHom.comp_def,
      eqToHom_trans]
  mapUnit_left m := by
    simp only [GlobularIso.eqToIso_hom, Strict.leftUnitor_eqToHom,
      Globular.eqToHom_whiskerRight, PrelaxDoubleFunctor.mapGlobular_eqToHom,
      Globular.comp_def, ← LooseHom.comp_def, eqToHom_trans]
  mapUnit_right m := by
    simp only [GlobularIso.eqToIso_hom, Strict.rightUnitor_eqToHom,
      Globular.whiskerLeft_eqToHom, PrelaxDoubleFunctor.mapGlobular_eqToHom,
      Globular.comp_def, ← LooseHom.comp_def, eqToHom_trans]
  mapLoose_id := mapLoose_id
  mapLoose_comp := mapLoose_comp
  mapUnit_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

@[simp]
theorem ofPrelax_toPrelaxDoubleFunctor (F : PrelaxDoubleFunctor D E)
    (mapLoose_id : ∀ a : D, F.mapLoose (looseId a) = looseId (F.obj a))
    (mapLoose_comp : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
      F.mapLoose (m ⊙ n) = F.mapLoose m ⊙ F.mapLoose n)
    (mapCell_unitCell : ∀ {a c : D} (f : a ⟶ c), F.mapCell (unitCell f) ≍ unitCell (F.map f))
    (mapCell_hcomp : ∀ {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
      {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
      (α : Cell m n f g) (β : Cell m' n' g h),
      F.mapCell (hcomp α β) ≍ hcomp (F.mapCell α) (F.mapCell β)) :
    (ofPrelax F mapLoose_id mapLoose_comp mapCell_unitCell mapCell_hcomp).toPrelaxDoubleFunctor =
      F :=
  (rfl)

/-- The strict double functor between the associated strict double categories induced by a
strict pseudo double functor between strict pseudo double categories. It acts as `F` on objects,
on tight arrows (the vertical edges), on loose arrows (the horizontal edges) and on cells. -/
-- Exposed so that the edge and cell maps reduce to those of `F` in the dependent types of cells.
@[expose]
def toStrictDoubleFunctor (F : StrictPseudoDoubleFunctor D E) :
    StrictDoubleFunctor (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)
      (PseudoDoubleCategory.Strict.toStrictDoubleCategory E) where
  obj := F.obj
  hMap m := F.mapLoose m
  hMap_id := F.mapLoose_id
  hMap_comp := F.mapLoose_comp
  vMap f := F.map f
  vMap_id := F.map_id
  vMap_comp := F.map_comp
  map α := F.mapCell α
  map_hId f := (DoubleCategoryStruct.Cell.eq_cast_iff_heq
      (D := PseudoDoubleCategory.Strict.toStrictDoubleStruct E) _ _ _ _ _ _).2
    (F.mapCell_unitCell_heq f)
  map_vId m := (DoubleCategoryStruct.Cell.eq_cast_iff_heq
      (D := PseudoDoubleCategory.Strict.toStrictDoubleStruct E) _ _ _ _ _ _).2
    ((heq_of_eq (F.mapCell_id m)).trans (PseudoDoubleCategoryStruct.Cell.cast_heq _ _ _))
  map_hComp α β := (DoubleCategoryStruct.Cell.eq_cast_iff_heq
      (D := PseudoDoubleCategory.Strict.toStrictDoubleStruct E) _ _ _ _ _ _).2
    (F.mapCell_hcomp_heq α β)
  map_vComp α β := (DoubleCategoryStruct.Cell.eq_cast_iff_heq
      (D := PseudoDoubleCategory.Strict.toStrictDoubleStruct E) _ _ _ _ _ _).2
    ((heq_of_eq (F.mapCell_vcomp α β rfl rfl)).trans (vcomp_heq_vcomp _ _ _ _ rfl rfl))

@[simp]
theorem toStrictDoubleFunctor_obj (F : StrictPseudoDoubleFunctor D E) (a : D) :
    F.toStrictDoubleFunctor.obj a = F.obj a :=
  (rfl)

@[simp]
theorem toStrictDoubleFunctor_hMap (F : StrictPseudoDoubleFunctor D E) {a b : D}
    (m : Loose a b) : F.toStrictDoubleFunctor.hMap m = F.mapLoose m :=
  (rfl)

@[simp]
theorem toStrictDoubleFunctor_vMap (F : StrictPseudoDoubleFunctor D E) {a b : D} (f : a ⟶ b) :
    F.toStrictDoubleFunctor.vMap f = F.map f :=
  (rfl)

@[simp]
theorem toStrictDoubleFunctor_map (F : StrictPseudoDoubleFunctor D E) {a b c d : D}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    F.toStrictDoubleFunctor.map α = F.mapCell α :=
  (rfl)

/-- The identity strict pseudo double functor induces the identity strict double functor. -/
@[simp]
theorem id_toStrictDoubleFunctor :
    (id D).toStrictDoubleFunctor = StrictDoubleFunctor.id _ :=
  have h := id_toPrelaxDoubleFunctor (D := D)
  StrictDoubleFunctor.hext (fun a ↦ congrArg (·.obj a) h) (fun m ↦ congr_arg_heq (·.mapLoose m) h)
    (fun f ↦ congr_arg_heq (·.map f) h) (fun α ↦ congr_arg_heq (·.mapCell α) h)

/-- `StrictPseudoDoubleFunctor.toStrictDoubleFunctor` preserves composition. -/
@[simp]
theorem comp_toStrictDoubleFunctor (F : StrictPseudoDoubleFunctor D E)
    (G : StrictPseudoDoubleFunctor E K) :
    (F.comp G).toStrictDoubleFunctor = F.toStrictDoubleFunctor.comp G.toStrictDoubleFunctor :=
  have h := comp_toPrelaxDoubleFunctor F G
  StrictDoubleFunctor.hext (fun a ↦ congrArg (·.obj a) h) (fun m ↦ congr_arg_heq (·.mapLoose m) h)
    (fun f ↦ congr_arg_heq (·.map f) h) (fun α ↦ congr_arg_heq (·.mapCell α) h)

end StrictPseudoDoubleFunctor

namespace PseudoDoubleIso

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  [PseudoDoubleCategory.Strict D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  [PseudoDoubleCategory.Strict E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  [PseudoDoubleCategory.Strict K]

/-- An isomorphism of strict pseudo double categories induces a double isomorphism of the
associated strict double categories. -/
def toStrictDoubleIso (e : PseudoDoubleIso D E) :
    StrictDoubleIso (PseudoDoubleCategory.Strict.toStrictDoubleCategory D)
      (PseudoDoubleCategory.Strict.toStrictDoubleCategory E) where
  hom := e.hom.toStrictDoubleFunctor
  inv := e.inv.toStrictDoubleFunctor
  hom_inv_id := by
    rw [← StrictPseudoDoubleFunctor.comp_toStrictDoubleFunctor, e.hom_inv_id,
      StrictPseudoDoubleFunctor.id_toStrictDoubleFunctor]
  inv_hom_id := by
    rw [← StrictPseudoDoubleFunctor.comp_toStrictDoubleFunctor, e.inv_hom_id,
      StrictPseudoDoubleFunctor.id_toStrictDoubleFunctor]

@[simp]
theorem toStrictDoubleIso_hom (e : PseudoDoubleIso D E) :
    e.toStrictDoubleIso.hom = e.hom.toStrictDoubleFunctor :=
  (rfl)

@[simp]
theorem toStrictDoubleIso_inv (e : PseudoDoubleIso D E) :
    e.toStrictDoubleIso.inv = e.inv.toStrictDoubleFunctor :=
  (rfl)

variable (D) in
@[simp]
theorem refl_toStrictDoubleIso : (refl D).toStrictDoubleIso = StrictDoubleIso.refl _ :=
  StrictDoubleIso.ext (by rw [toStrictDoubleIso_hom, refl_hom, StrictDoubleIso.refl_hom,
    StrictPseudoDoubleFunctor.id_toStrictDoubleFunctor])

@[simp]
theorem symm_toStrictDoubleIso (e : PseudoDoubleIso D E) :
    e.symm.toStrictDoubleIso = e.toStrictDoubleIso.symm :=
  StrictDoubleIso.ext (by rw [toStrictDoubleIso_hom, symm_hom, StrictDoubleIso.symm_hom,
    toStrictDoubleIso_inv])

@[simp]
theorem trans_toStrictDoubleIso (e : PseudoDoubleIso D E) (e' : PseudoDoubleIso E K) :
    (e.trans e').toStrictDoubleIso = e.toStrictDoubleIso.trans e'.toStrictDoubleIso :=
  StrictDoubleIso.ext (by rw [toStrictDoubleIso_hom, trans_hom, StrictDoubleIso.trans_hom,
    StrictPseudoDoubleFunctor.comp_toStrictDoubleFunctor, toStrictDoubleIso_hom,
    toStrictDoubleIso_hom])

end PseudoDoubleIso

/-! ### Strict double functors between strict double categories -/

namespace StrictDoubleFunctor

variable {O₁ : Type u₁} {H₁ : Category.{w₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{w₂} O₂} {V₂ : Category.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Category.{w₃} O₃} {V₃ : Category.{v₃} O₃}
  {S : StrictDoubleCategory.{x₁} O₁ H₁ V₁} {T : StrictDoubleCategory.{x₂} O₂ H₂ V₂}
  {U : StrictDoubleCategory.{x₃} O₃ H₃ V₃}

variable (F : StrictDoubleFunctor S T)

/-- A strict double functor acts on the associated pseudo double categories, with
comparison isomorphisms induced by its horizontal functor laws. -/
-- Expose the object and arrow maps in the dependent types of the cell and comparison formulas.
@[expose] def toStrictPseudoDoubleFunctor :
    StrictPseudoDoubleFunctor (OfStrictDouble S) (OfStrictDouble T) :=
  StrictPseudoDoubleFunctor.ofPrelax
    { obj a := ⟨F.obj a.obj⟩
      map f := F.vMap f
      map_id a := F.vMap_id a.obj
      map_comp f g := F.vMap_comp f g
      mapLoose m := F.hMap m
      mapCell α := F.map α
      mapCell_id m := by
        apply (Cell.eq_cast_iff_heq (D := OfStrictDouble T) _ _ _ _).2
        exact (heq_of_eq (F.map_vId m)).trans (DoubleCategoryStruct.Cell.cast_heq ..)
      mapCell_vcomp α β hf hg := by
        simp only [OfStrictDouble.vcomp_def, map_cast, map_vComp,
          DoubleCategoryStruct.Cell.cast_cast] }
    (fun a ↦ F.hMap_id a.obj) (fun m n ↦ F.hMap_comp m n)
    (fun f ↦ (heq_of_eq (F.map_hId f)).trans (DoubleCategoryStruct.Cell.cast_heq ..))
    (fun α β ↦ (heq_of_eq (F.map_hComp α β)).trans (DoubleCategoryStruct.Cell.cast_heq ..))

@[simp]
theorem toStrictPseudoDoubleFunctor_obj (a : OfStrictDouble S) :
    F.toStrictPseudoDoubleFunctor.obj a = ⟨F.obj a.obj⟩ := (rfl)

@[simp]
theorem toStrictPseudoDoubleFunctor_map {a b : OfStrictDouble S} (f : a ⟶ b) :
    F.toStrictPseudoDoubleFunctor.map f = F.vMap f := (rfl)

@[simp]
theorem toStrictPseudoDoubleFunctor_mapLoose {a b : OfStrictDouble S} (m : Loose a b) :
    F.toStrictPseudoDoubleFunctor.mapLoose m = F.hMap m := (rfl)

@[simp]
theorem toStrictPseudoDoubleFunctor_mapCell {a b c d : OfStrictDouble S}
    {m : Loose a b} {n : Loose c d} {f : a ⟶ c} {g : b ⟶ d} (α : Cell m n f g) :
    F.toStrictPseudoDoubleFunctor.mapCell α = F.map α := (rfl)

/-- Passage to the associated pseudo double category preserves the identity double functor. -/
@[simp]
theorem id_toStrictPseudoDoubleFunctor :
    (id S).toStrictPseudoDoubleFunctor = StrictPseudoDoubleFunctor.id (OfStrictDouble S) := by
  apply StrictPseudoDoubleFunctor.ext_toPrelax
  rw [StrictPseudoDoubleFunctor.id_toPrelaxDoubleFunctor]
  rfl

/-- Passage to the associated pseudo double categories preserves composition strictly. -/
@[simp]
theorem comp_toStrictPseudoDoubleFunctor (G : StrictDoubleFunctor T U) :
    (F.comp G).toStrictPseudoDoubleFunctor =
      F.toStrictPseudoDoubleFunctor.comp G.toStrictPseudoDoubleFunctor := by
  apply StrictPseudoDoubleFunctor.ext_toPrelax
  rw [StrictPseudoDoubleFunctor.comp_toPrelaxDoubleFunctor]
  rfl

end StrictDoubleFunctor

namespace OfStrictDouble

variable {O₁ : Type u₁} {H₁ : Category.{w₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{w₂} O₂} {V₂ : Category.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Category.{w₃} O₃} {V₃ : Category.{v₃} O₃}
  {S₁ : StrictDoubleCategory.{x₁} O₁ H₁ V₁} {S₂ : StrictDoubleCategory.{x₂} O₂ H₂ V₂}
  {S₃ : StrictDoubleCategory.{x₃} O₃ H₃ V₃}

/-- A double isomorphism of strict double categories induces an isomorphism of the associated
pseudo double categories. -/
def mapIso (e : StrictDoubleIso S₁ S₂) :
    PseudoDoubleIso (OfStrictDouble S₁) (OfStrictDouble S₂) where
  hom := e.hom.toStrictPseudoDoubleFunctor
  inv := e.inv.toStrictPseudoDoubleFunctor
  hom_inv_id := by
    rw [← StrictDoubleFunctor.comp_toStrictPseudoDoubleFunctor, e.hom_inv_id,
      StrictDoubleFunctor.id_toStrictPseudoDoubleFunctor]
  inv_hom_id := by
    rw [← StrictDoubleFunctor.comp_toStrictPseudoDoubleFunctor, e.inv_hom_id,
      StrictDoubleFunctor.id_toStrictPseudoDoubleFunctor]

@[simp]
theorem mapIso_hom (e : StrictDoubleIso S₁ S₂) :
    (mapIso e).hom = e.hom.toStrictPseudoDoubleFunctor :=
  (rfl)

@[simp]
theorem mapIso_inv (e : StrictDoubleIso S₁ S₂) :
    (mapIso e).inv = e.inv.toStrictPseudoDoubleFunctor :=
  (rfl)

variable (S₁) in
@[simp]
theorem mapIso_refl : mapIso (StrictDoubleIso.refl S₁) = PseudoDoubleIso.refl _ :=
  PseudoDoubleIso.ext_hom (by
    rw [mapIso_hom, StrictDoubleIso.refl_hom, PseudoDoubleIso.refl_hom,
      StrictDoubleFunctor.id_toStrictPseudoDoubleFunctor])

@[simp]
theorem mapIso_symm (e : StrictDoubleIso S₁ S₂) : mapIso e.symm = (mapIso e).symm :=
  PseudoDoubleIso.ext_hom (by
    rw [mapIso_hom, StrictDoubleIso.symm_hom, PseudoDoubleIso.symm_hom, mapIso_inv])

@[simp]
theorem mapIso_trans (e : StrictDoubleIso S₁ S₂) (e' : StrictDoubleIso S₂ S₃) :
    mapIso (e.trans e') = (mapIso e).trans (mapIso e') :=
  PseudoDoubleIso.ext_hom (by
    rw [mapIso_hom, StrictDoubleIso.trans_hom, PseudoDoubleIso.trans_hom,
      StrictDoubleFunctor.comp_toStrictPseudoDoubleFunctor, mapIso_hom, mapIso_hom])

end OfStrictDouble

end TauCeti
