/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
import TauCeti.CategoryTheory.Subfunctor.Representable

/-!
# Restricting natural isomorphisms to subfunctors

A natural isomorphism to a composite functor restricts to an isomorphism of subfunctors
when it preserves and reflects membership. Its component maps act by the original
component maps on the underlying elements.
-/

public section

noncomputable section

namespace CategoryTheory.Subfunctor

universe w

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ Type w} {G : D ⥤ Type w}
  {K : C ⥤ D} (e : F ≅ K ⋙ G) (P : Subfunctor F) (Q : Subfunctor G)
  (h : ∀ T I, I ∈ P.obj T ↔ e.hom.app T I ∈ Q.obj (K.obj T))

/-- A component of the ambient isomorphism restricts to an equivalence on the two subtypes. -/
def compEquiv (T : C) : P.toFunctor.obj T ≃ Q.toFunctor.obj (K.obj T) :=
  (e.app T).toEquiv.subtypeEquiv (h T)

/-- The restricted component equivalence acts by the ambient component on values. -/
@[simp↓]
theorem compEquiv_apply_val (T : C) (I : P.toFunctor.obj T) :
    (compEquiv e P Q h T I).val = e.hom.app T I.val := (rfl)

/-- Restrict a natural isomorphism to subfunctors whose membership it preserves and reflects. -/
def compIso : P.toFunctor ≅ K ⋙ Q.toFunctor :=
  NatIso.ofComponents (fun T ↦ (compEquiv e P Q h T).toIso) (by
    intro T T' φ
    apply ConcreteCategory.hom_ext
    intro I
    apply Subtype.ext
    simp only [types_comp_apply, Functor.comp_map, Equiv.toIso_hom_hom_apply]
    rw [Subfunctor.toFunctor_map_val, compEquiv_apply_val,
      compEquiv_apply_val, Subfunctor.toFunctor_map_val]
    exact e.hom.naturality_apply φ I.val)

/-- The restricted forward map acts by the ambient forward map on values. -/
@[simp↓]
theorem compIso_hom_app_val (T : C) (I : P.toFunctor.obj T) :
    ((compIso e P Q h).hom.app T I).val = e.hom.app T I.val := (rfl)

/-- The restricted inverse map acts by the ambient inverse map on values. -/
@[simp↓]
theorem compIso_inv_app_val (T : C) (I : Q.toFunctor.obj (K.obj T)) :
    ((compIso e P Q h).inv.app T I).val = e.inv.app T I.val := (rfl)

end CategoryTheory.Subfunctor
