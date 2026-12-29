/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic

/-!
# Morphisms between the stacks of schemes

`StackInGroupoids.ofSchemeMap g` is the morphism of stacks `h_U ⟶ h_V` induced by a morphism of
schemes `g : U ⟶ V`. The fibres of the stack of a scheme are discrete, so isomorphic morphisms to it
are equal, and `ofSchemeMap` is functorial up to equality and not only up to isomorphism.
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {U V W : Scheme.{u}}

/-- The morphism of stacks induced by a morphism of schemes. -/
abbrev ofSchemeMap (g : U ⟶ V) :
    (ofScheme U).toSchPseudofunctor ⟶ (ofScheme V).toSchPseudofunctor :=
  ofSheafMap (Scheme.fppfTopology.yoneda.map g)

/-- Every morphism between the stacks of two schemes is induced by a morphism of schemes. -/
theorem exists_ofSchemeMap_eq
    (y : (ofScheme U).toSchPseudofunctor ⟶ (ofScheme V).toSchPseudofunctor) :
    ∃ g : U ⟶ V, y = ofSchemeMap g :=
  exists_ofSheafMap_yoneda_map_eq y

/-- A morphism of schemes is determined by the morphism of stacks it induces. -/
theorem ofSchemeMap_injective :
    Function.Injective (ofSchemeMap (U := U) (V := V)) := fun _ _ h ↦
  Scheme.fppfTopology.yoneda.map_injective (ofSheafMap_injective h)

@[simp]
theorem ofSchemeMap_id (U : Scheme.{u}) :
    ofSchemeMap (𝟙 U) = 𝟙 (ofScheme U).toSchPseudofunctor :=
  Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (eqToIso (congrArg ofSheafMap (Scheme.fppfTopology.yoneda.map_id U)) ≪≫ ofSheafMapId _)

theorem ofSchemeMap_comp (f : U ⟶ V) (g : V ⟶ W) :
    ofSchemeMap (f ≫ g) = ofSchemeMap f ≫ ofSchemeMap g :=
  Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (eqToIso (congrArg ofSheafMap (Scheme.fppfTopology.yoneda.map_comp f g)) ≪≫
      ofSheafMapComp _ _)

/-- A morphism of schemes induces a smooth atlas of the stack of its target exactly when it is
smooth and surjective. -/
theorem smoothAtlas_ofSchemeMap_iff {g : U ⟶ V} :
    SmoothAtlas (ofSchemeMap g) ↔ Smooth g ∧ Surjective g :=
  smoothAtlas_ofSheafMap_yoneda_map_iff g

/-- The identity of a scheme is a smooth atlas of its stack. -/
theorem smoothAtlas_id (U : Scheme.{u}) : SmoothAtlas (𝟙 (ofScheme U).toSchPseudofunctor) :=
  ofSchemeMap_id U ▸ smoothAtlas_ofSchemeMap_iff.2 ⟨inferInstance, inferInstance⟩

/-- For a fibre product `P` of schemes `U` and `W` over `V`, the 2-fibre product of the stacks of
`U` and `W` over that of `V` is presented by the stack of `P`, compatibly with the projection to
`W`. -/
theorem exists_isEquivalence_comp_snd_eq {P : Scheme.{u}} {p : P ⟶ U} {q : P ⟶ W} {g : U ⟶ V}
    {t : W ⟶ V} (h : IsPullback p q g t) :
    ∃ φ : (ofScheme P).toSchPseudofunctor ⟶
        Stack.twoFiberProduct.{u + 1, u} (ofSchemeMap g) (ofSchemeMap t),
      (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
        φ ≫ twoFiberProduct.snd.{u + 1, u} (ofSchemeMap g) (ofSchemeMap t) = ofSchemeMap q := by
  have w := congrArg Scheme.fppfTopology.yoneda.map h.w
  rw [Functor.map_comp, Functor.map_comp] at w
  let e := ofSheafMapCompIsoOfEq w
  exact ⟨twoFiberProduct.lift.{u + 1, u} _ _ _ _ e,
    fun S ↦ isEquivalence_lift_ofSheafMap_yoneda_map_app h e S.as.unop,
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ e)⟩

end TauCeti.AlgebraicGeometry.StackInGroupoids
