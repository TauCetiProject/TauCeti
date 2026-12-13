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
def co (F : StrictPseudofunctor B C) : StrictPseudofunctor (Co B) (Co C) where
  toPseudofunctor := F.toPseudofunctor.co
  map_id a := by
    -- Normalize the inherited object fields before applying the dual hom extensionality.
    dsimp only [Pseudofunctor.co]
    apply Co.hom_ext
    simpa only [Co.unop_id₁, unop_op] using F.map_id a.unco
  mapId_eq_eqToIso a := by
    apply Iso.ext
    simp [Pseudofunctor.co_mapId, F.mapId_eq_eqToIso, eqToHom_op]
    -- The remaining equality transports have the same endpoints after op/unop cancels;
    -- their endpoint-proof arguments agree by proof irrelevance.
    rfl
  map_comp f g := by
    -- The object boundaries and inherited map fields normalize together.
    dsimp only [Pseudofunctor.co]
    apply Co.hom_ext
    simpa only [Co.unop_comp₁, unop_op] using
      F.map_comp (unop f) (unop g)
  mapComp_eq_eqToIso f g := by
    apply Iso.ext
    simp [Pseudofunctor.co_mapComp, F.mapComp_eq_eqToIso, eqToHom_op]
    -- Both residual maps are the same transported comparison in the opposite hom-category;
    -- op/unop cancels and the equality-proof arguments agree by proof irrelevance.
    rfl

/-- Forgetting strictness commutes with 2-cell dualization. -/
@[simp]
theorem co_toPseudofunctor (F : StrictPseudofunctor B C) :
    F.co.toPseudofunctor = F.toPseudofunctor.co := (rfl)

/-- Dualizing the identity strict 2-functor gives the identity on the 2-cell dual. -/
@[simp]
theorem co_id : (StrictPseudofunctor.id B).co = StrictPseudofunctor.id (Co B) := by
  apply ext
  have h : (StrictPseudofunctor.id B).co.toPseudofunctor =
      (StrictPseudofunctor.id (Co B)).toPseudofunctor := by
    simpa only [co_toPseudofunctor, id_toPseudofunctor] using (Pseudofunctor.co_id (B := B))
  exact congrArg Pseudofunctor.toPrelaxFunctor h

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Dualization commutes with composition of strict 2-functors, including comparison maps. -/
@[simp]
theorem co_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).co = F.co.comp G.co := by
  apply ext
  have h : (F.comp G).co.toPseudofunctor = (F.co.comp G.co).toPseudofunctor := by
    simpa only [co_toPseudofunctor, comp_toPseudofunctor] using
      (Pseudofunctor.co_comp F.toPseudofunctor G.toPseudofunctor)
  exact congrArg Pseudofunctor.toPrelaxFunctor h

end CategoryTheory.StrictPseudofunctor
