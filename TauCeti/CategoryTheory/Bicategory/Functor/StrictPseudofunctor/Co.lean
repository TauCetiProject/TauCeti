/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Co
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict 2-functors on 2-cell duals

The 2-cell dual of a strict pseudofunctor is strict. Its underlying pseudofunctor is the
existing `CategoryTheory.Pseudofunctor.co`; the identity and composition comparisons remain
equality isomorphisms after inversion and taking opposites. No strictness of either
underlying bicategory is required.

Dualization commutes with identities and composition of strict pseudofunctors. This allows
equations of left and right tensoring 2-functors to pass to 2-cell duals with their strict
comparison data intact.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open Bicategory Opposite TauCeti.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The 2-cell dual of a strict pseudofunctor, retaining its strict comparison maps. -/
@[expose]
def co (F : StrictPseudofunctor B C) : StrictPseudofunctor (Co B) (Co C) where
  toPseudofunctor := F.toPseudofunctor.co
  map_id a := congrArg op (F.map_id a.unco)
  mapId_eq_eqToIso a := by
    apply Iso.ext
    change (F.mapId a.unco).inv.op =
      (eqToIso (congrArg op (F.map_id a.unco))).hom
    rw [F.mapId_eq_eqToIso]
    change (eqToHom (F.map_id a.unco).symm).op =
      eqToHom (congrArg op (F.map_id a.unco))
    exact eqToHom_op _
  map_comp f g := congrArg op (F.map_comp (unop f) (unop g))
  mapComp_eq_eqToIso f g := by
    apply Iso.ext
    change (F.mapComp (unop f) (unop g)).inv.op =
      (eqToIso (congrArg op (F.map_comp (unop f) (unop g)))).hom
    rw [F.mapComp_eq_eqToIso]
    change (eqToHom (F.map_comp (unop f) (unop g)).symm).op =
      eqToHom (congrArg op (F.map_comp (unop f) (unop g)))
    exact eqToHom_op _

@[simp]
theorem co_toPseudofunctor (F : StrictPseudofunctor B C) :
    F.co.toPseudofunctor = F.toPseudofunctor.co := rfl

/-- Dualizing the identity strict 2-functor gives the identity on the 2-cell dual. -/
@[simp]
theorem co_id : (StrictPseudofunctor.id B).co = StrictPseudofunctor.id (Co B) := by
  apply ext
  change (Pseudofunctor.id B).co.toPrelaxFunctor =
    (Pseudofunctor.id (Co B)).toPrelaxFunctor
  exact congrArg Pseudofunctor.toPrelaxFunctor Pseudofunctor.co_id

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Dualization commutes with composition of strict 2-functors, including comparison maps. -/
@[simp]
theorem co_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).co = F.co.comp G.co := by
  apply ext
  change (F.toPseudofunctor.comp G.toPseudofunctor).co.toPrelaxFunctor =
    (F.toPseudofunctor.co.comp G.toPseudofunctor.co).toPrelaxFunctor
  exact congrArg Pseudofunctor.toPrelaxFunctor (Pseudofunctor.co_comp _ _)

end CategoryTheory.StrictPseudofunctor
