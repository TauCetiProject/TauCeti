/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Strict

/-!
# Strict double functors as strict pseudo double functors

`StrictDoubleFunctor.toStrictPseudoDoubleFunctor` extends `OfStrictDouble` to functors.
Vertical edges become tight arrows and horizontal edges become loose arrows. The original cell map
acts on cells with arbitrary frames, and the horizontal functor laws give the comparison
isomorphisms. The construction preserves identities and composition by equality.

To take the horizontal edges as tight arrows instead, apply the construction to
`StrictDoubleFunctor.transpose`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, arXiv:0706.1286v2, Definition 6.1.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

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
    StrictPseudoDoubleFunctor (OfStrictDouble S) (OfStrictDouble T) where
  obj a := ⟨F.obj a.obj⟩
  map f := F.vMap f
  map_id a := F.vMap_id a.obj
  map_comp f g := F.vMap_comp f g
  mapLoose m := F.hMap m
  mapCell α := F.map α
  mapCell_id m := by
    apply (Cell.eq_cast_iff_heq (D := OfStrictDouble T) _ _ _ _).2
    exact (heq_of_eq (F.map_vId m)).trans (DoubleCategoryStruct.Cell.cast_heq ..)
  mapCell_vcomp α β hf hg := by
    simp only [OfStrictDouble.vcomp_def, map_cast, map_vComp, DoubleCategoryStruct.Cell.cast_cast]
  mapUnit a := GlobularIso.eqToIso (F.hMap_id a.obj).symm
  mapComp m n := GlobularIso.eqToIso (F.hMap_comp m n).symm
  mapUnit_naturality f := by
    simp only [GlobularIso.eqToIso_hom, vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq,
      OfStrictDouble.unitCell_def, map_hId]
    exact (DoubleCategoryStruct.Cell.cast_heq ..).symm
  mapComp_naturality α β := by
    simp only [GlobularIso.eqToIso_hom, vcomp_eqToHom_eq_eqToHom_vcomp_iff_heq,
      OfStrictDouble.hcomp_def, map_hComp]
    exact (DoubleCategoryStruct.Cell.cast_heq ..).symm
  -- In each coherence diagram the image of a structural cell is again an equality cell.
  mapComp_assoc m n p := by
    simp only [Strict.associator_eqToHom, ← GlobularIso.eqToIso_hom,
      ← PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobularIso_eqToIso]
    simp
  mapUnit_left m := by
    simp only [Strict.leftUnitor_eqToHom, ← GlobularIso.eqToIso_hom,
      ← PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobularIso_eqToIso]
    simp
  mapUnit_right m := by
    simp only [Strict.rightUnitor_eqToHom, ← GlobularIso.eqToIso_hom,
      ← PrelaxDoubleFunctor.mapGlobularIso_hom, PrelaxDoubleFunctor.mapGlobularIso_eqToIso]
    simp
  mapLoose_id a := F.hMap_id a.obj
  mapLoose_comp m n := F.hMap_comp m n
  mapUnit_eq_eqToIso _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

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

@[simp]
theorem toStrictPseudoDoubleFunctor_mapUnit (a : OfStrictDouble S) :
    F.toStrictPseudoDoubleFunctor.mapUnit a = GlobularIso.eqToIso (F.hMap_id a.obj).symm :=
  F.toStrictPseudoDoubleFunctor.mapUnit_eq_eqToIso a

@[simp]
theorem toStrictPseudoDoubleFunctor_mapComp {a b c : OfStrictDouble S}
    (m : Loose a b) (n : Loose b c) :
    F.toStrictPseudoDoubleFunctor.mapComp m n = GlobularIso.eqToIso (F.hMap_comp m n).symm :=
  F.toStrictPseudoDoubleFunctor.mapComp_eq_eqToIso m n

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

end TauCeti
