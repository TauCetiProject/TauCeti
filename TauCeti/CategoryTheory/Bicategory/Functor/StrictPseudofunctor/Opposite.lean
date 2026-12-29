/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Opposite
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Strict 2-functors on 1-cell opposites

The 1-cell opposite of a strict pseudofunctor is strict, without requiring either bicategory
to be strict. Its underlying pseudofunctor is the existing `CategoryTheory.Pseudofunctor.op`;
the identity and composition comparisons remain equality isomorphisms after wrapping, because
wrapping carries an equality 2-morphism to an equality 2-morphism.

Taking 1-cell opposites commutes with identities and composition of strict 2-functors, so
equations between strict 2-functors pass to the opposites with their strict comparison data
intact.

## Main results

* `CategoryTheory.StrictPseudofunctor.op`: the 1-cell opposite strict pseudofunctor.
* `CategoryTheory.StrictPseudofunctor.op_toPseudofunctor`: forgetting strictness commutes with
  taking 1-cell opposites, so the projections and the comparison lemmas of
  `CategoryTheory.Pseudofunctor.op` describe `F.op` as well.
* `CategoryTheory.StrictPseudofunctor.op_id`, `CategoryTheory.StrictPseudofunctor.op_comp`:
  compatibility with identity and composition.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The 1-cell opposite of a strict pseudofunctor, retaining its strict comparison maps. -/
def op (F : StrictPseudofunctor B C) : StrictPseudofunctor Bᵒᵖ Cᵒᵖ where
  toPseudofunctor := F.toPseudofunctor.op
  map_id a := congrArg Quiver.Hom.op (F.map_id a.unop)
  mapId_eq_eqToIso a := by
    apply Iso.ext
    simp only [Pseudofunctor.op_mapId, F.mapId_eq_eqToIso, Functor.mapIso_hom, eqToIso.hom,
      opFunctor_map, op2_eqToHom]
    -- Both sides are the same equality transport; their endpoint proofs agree by proof
    -- irrelevance.
    rfl
  map_comp f g := congrArg Quiver.Hom.op (F.map_comp g.unop f.unop)
  mapComp_eq_eqToIso f g := by
    apply Iso.ext
    simp only [Pseudofunctor.op_mapComp, F.mapComp_eq_eqToIso, Functor.mapIso_hom, eqToIso.hom,
      opFunctor_map, op2_eqToHom]
    -- As above, the residual transports differ only in their endpoint proofs.
    rfl

/-- Forgetting strictness commutes with taking the 1-cell opposite. -/
@[simp]
theorem op_toPseudofunctor (F : StrictPseudofunctor B C) :
    F.op.toPseudofunctor = F.toPseudofunctor.op := (rfl)

/-- Taking the 1-cell opposite preserves the identity strict 2-functor. -/
@[simp]
theorem op_id : (StrictPseudofunctor.id B).op = StrictPseudofunctor.id Bᵒᵖ := by
  apply ext
  have h : (StrictPseudofunctor.id B).op.toPseudofunctor =
      (StrictPseudofunctor.id Bᵒᵖ).toPseudofunctor := by
    simpa only [op_toPseudofunctor, id_toPseudofunctor] using (Pseudofunctor.op_id (B := B))
  exact congrArg Pseudofunctor.toPrelaxFunctor h

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Taking the 1-cell opposite preserves composition of strict 2-functors, including the
comparison maps. -/
@[simp]
theorem op_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).op = F.op.comp G.op := by
  apply ext
  have h : (F.comp G).op.toPseudofunctor = (F.op.comp G.op).toPseudofunctor := by
    simpa only [op_toPseudofunctor, comp_toPseudofunctor] using
      (Pseudofunctor.op_comp F.toPseudofunctor G.toPseudofunctor)
  exact congrArg Pseudofunctor.toPrelaxFunctor h

end CategoryTheory.StrictPseudofunctor
