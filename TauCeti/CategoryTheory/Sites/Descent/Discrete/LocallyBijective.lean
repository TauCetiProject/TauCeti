/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-!
# Locally bijective morphisms of presheaves and discrete pseudofunctors

Let `α : P ⟶ Q` be a morphism of presheaves of types. The strong transformation `ofPresheafMap α`
between the discrete pseudofunctors of `P` and `Q` is always faithful. It is locally full if `α` is
locally injective, and locally essentially surjective if `α` is locally surjective.
-/

public section

universe w' w v u

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor

open ofPresheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ Type w}
  (α : P ⟶ Q)

/-- A locally injective morphism of presheaves is locally full on discrete pseudofunctors. -/
instance isLocallyFull_ofPresheafMap [Presheaf.IsLocallyInjective J α] :
    (ofPresheafMap.{w'} α).IsLocallyFull J where
  exists_covering_lift {U M N} z :=
    ⟨_, Presheaf.equalizerSieve_mem J α (objEquiv (op U) M) (objEquiv (op U) N) (eq_of_hom z),
      fun _ f hf ↦ ⟨homMk ((objEquiv_map_toFunctor_obj f.op.toLoc M).trans
        (((Presheaf.equalizerSieve_apply _ _ _ f).to_iff.1 hf).trans
          (objEquiv_map_toFunctor_obj f.op.toLoc N).symm)), Subsingleton.elim _ _⟩⟩

/-- A locally surjective morphism of presheaves is locally essentially surjective on discrete
pseudofunctors. -/
instance isLocallyEssSurj_ofPresheafMap [Presheaf.IsLocallySurjective J α] :
    (ofPresheafMap.{w'} α).IsLocallyEssSurj J where
  exists_covering_lift {U} y :=
    ⟨_, Presheaf.imageSieve_mem J α (U := op U) (objEquiv (op U) y), fun V f ⟨x, hx⟩ ↦
      ⟨(objEquiv (op V)).symm x, ⟨isoMk (by
        rw [objEquiv_ofPresheafMap_app_toFunctor_obj, Equiv.apply_symm_apply, hx]
        exact (objEquiv_map_toFunctor_obj f.op.toLoc y).symm)⟩⟩⟩

end CategoryTheory.Pseudofunctor
