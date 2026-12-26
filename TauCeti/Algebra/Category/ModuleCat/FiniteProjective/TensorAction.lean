/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorAction
public import TauCeti.Algebra.Module.Opposite
public import TauCeti.CategoryTheory.Monoidal.Action.FullSubcategory
import Mathlib.CategoryTheory.CatCommSq
import TauCeti.RingTheory.TensorProduct.Finite

/-!
# Finite projective modules act on finite projective modules over an algebra

Let `A` be a commutative ring and `B` a possibly noncommutative `A`-algebra. If `X` is a finitely
generated projective `B`-module and `M` a finitely generated projective `A`-module, then `X ⊗[A] M`
is a finitely generated projective `B`-module. Hence the action `ModuleCat.tensorLeftAction A B` of
`A`-modules on `B`-modules restricts to an action, additive in both variables, of the monoidal
category of finitely generated projective `A`-modules on the category of finitely generated
projective `B`-modules. This file also restricts to these categories the comparisons of the action
with extension and restriction of scalars.

## Main definitions

* `TauCeti.FiniteProjectiveModules.tensorLeftAction A B`: the action `M ⊙ₗ X = X ⊗[A] M`. Like
  `ModuleCat.tensorLeftAction`, it is not an instance.
* `TauCeti.FiniteProjectiveModules.actionLeftCompιIso`: followed by the inclusion into all modules,
  the action of `M` is its action on all modules.
* `TauCeti.FiniteProjectiveModules.actionLeftCompExtendScalarsIso` and
  `TauCeti.FiniteProjectiveModules.actionLeftCompRestrictScalarsIso`: for a homomorphism `B → C` of
  `A`-algebras, the action of `M` commutes with extension and with restriction of scalars.
* `TauCeti.FiniteProjectiveModules.actionLeftExtendScalarsIso`: for commutative rings `A → A'` and
  an `A'`-algebra `B`, the extension `A' ⊗_A M` acts on `B`-modules as `M` does.
* `TauCeti.FiniteProjectiveModules.extendScalarsCompRestrictScalarsIso`: for a finite projective
  `A`-algebra `B`, extending and then restricting the scalars of right modules is the action of the
  `A`-module `B`.
* `TauCeti.FiniteProjectiveModules.extendScalarsCompActionLeftCompRestrictScalarsIso`: for
  commutative `B`, inserting the action of a `B`-module `Q` in between gives the action of `Q` as an
  `A`-module.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorProduct

universe u

namespace TauCeti.FiniteProjectiveModules

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

section Action

variable (A : Type u) [CommRing A] (B : Type u) [Ring B] [Algebra A B]

variable {A B} in
/-- The tensor product `X ⊗[A] M` of a finitely generated projective `B`-module with a finitely
generated projective `A`-module is a finitely generated projective `B`-module. -/
theorem prop_tensor {X : ModuleCat.{u} B} {M : ModuleCat.{u} A}
    (hX : finiteProjectiveModules B X) (hM : finiteProjectiveModules A M) :
    finiteProjectiveModules B (ModuleCat.of B (X ⊗[A] M)) := by
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hX
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hM
  exact finiteProjectiveModules_iff.mpr
    ⟨inferInstanceAs (Module.Finite B (X ⊗[A] M)), inferInstanceAs (Module.Projective B (X ⊗[A] M))⟩

/-- **Finitely generated projective modules act on finitely generated projective modules over an
algebra.** For a commutative ring `A` and an `A`-algebra `B`, a finitely generated projective
`A`-module `M` acts on a finitely generated projective `B`-module `X` by `M ⊙ₗ X = X ⊗[A] M`. This
is not an instance: for `B = A` the monoidal category of finitely generated projective `A`-modules
also acts on itself by its tensor product. -/
noncomputable abbrev tensorLeftAction :
    MonoidalLeftAction (finiteProjectiveModules A).FullSubcategory
      (finiteProjectiveModules B).FullSubcategory :=
  letI := ModuleCat.tensorLeftAction A B
  letI := (finiteProjectiveModules A).restrictMonoidalLeftAction (ModuleCat.{u} B)
  haveI : (finiteProjectiveModules B).IsStableUnderLeftAction
      (finiteProjectiveModules A).FullSubcategory := ⟨fun M _ hX ↦ prop_tensor hX M.property⟩
  (finiteProjectiveModules B).fullSubcategoryMonoidalLeftAction

attribute [local instance] tensorLeftAction

variable {A B}

/-! The lemmas on morphisms, associators and unitors below are not `@[simp]`: the projections of
`CategoryTheory.ObjectProperty.fullSubcategoryMonoidalLeftActionStruct` already rewrite their
left-hand sides, to a form that no longer mentions this action.

The underlying morphisms of the associators and unitors of a full subcategory are, by definition,
those of the ambient action, here the restriction of `ModuleCat.tensorLeftAction A B` to finitely
generated projective `A`-modules. -/

theorem tensorLeftAction_actionObj_obj (M : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) :
    (M ⊙ₗ X).obj = ModuleCat.of B (X.obj ⊗[A] M.obj) :=
  rfl

theorem tensorLeftAction_actionHomRight_hom_hom (M : (finiteProjectiveModules A).FullSubcategory)
    {X Y : (finiteProjectiveModules B).FullSubcategory} (f : X ⟶ Y) :
    (M ⊴ₗ f).hom.hom = AlgebraTensorModule.rTensor A M.obj f.hom.hom :=
  rfl

theorem tensorLeftAction_actionHomLeft_hom_hom {M N : (finiteProjectiveModules A).FullSubcategory}
    (f : M ⟶ N) (X : (finiteProjectiveModules B).FullSubcategory) :
    (f ⊵ₗ X).hom.hom = AlgebraTensorModule.lTensor B X.obj f.hom.hom :=
  rfl

theorem tensorLeftAction_actionAssocIso_hom_hom_hom_tmul
    (M N : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) (m : M.obj) (n : N.obj) :
    (αₗ M N X).hom.hom.hom (x ⊗ₜ[A] (m ⊗ₜ[A] n)) = (x ⊗ₜ[A] n) ⊗ₜ[A] m :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.restrictMonoidalLeftAction_actionAssocIso _ M N X.obj)).hom.hom
    (x ⊗ₜ[A] (m ⊗ₜ[A] n))).trans
      (ModuleCat.tensorLeftAction_actionAssocIso_hom_tmul M.obj N.obj X.obj x m n)

theorem tensorLeftAction_actionAssocIso_inv_hom_hom_tmul
    (M N : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) (m : M.obj) (n : N.obj) :
    (αₗ M N X).inv.hom.hom ((x ⊗ₜ[A] n) ⊗ₜ[A] m) = x ⊗ₜ[A] (m ⊗ₜ[A] n) :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.restrictMonoidalLeftAction_actionAssocIso _ M N X.obj)).inv.hom
    ((x ⊗ₜ[A] n) ⊗ₜ[A] m)).trans
      (ModuleCat.tensorLeftAction_actionAssocIso_inv_tmul M.obj N.obj X.obj x m n)

theorem tensorLeftAction_actionUnitIso_hom_hom_hom_tmul
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) (a : A) :
    (λₗ[(finiteProjectiveModules A).FullSubcategory] X).hom.hom.hom (x ⊗ₜ[A] a) = a • x :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.restrictMonoidalLeftAction_actionUnitIso
    (finiteProjectiveModules A) X.obj)).hom.hom (x ⊗ₜ[A] a)).trans
      (ModuleCat.tensorLeftAction_actionUnitIso_hom_tmul X.obj x a)

theorem tensorLeftAction_actionUnitIso_inv_hom_hom_apply
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) :
    (λₗ[(finiteProjectiveModules A).FullSubcategory] X).inv.hom.hom x = x ⊗ₜ[A] (1 : A) :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.restrictMonoidalLeftAction_actionUnitIso
    (finiteProjectiveModules A) X.obj)).inv.hom x).trans
      (ModuleCat.tensorLeftAction_actionUnitIso_inv_apply X.obj x)

instance (M : (finiteProjectiveModules A).FullSubcategory) :
    (actionLeft (finiteProjectiveModules B).FullSubcategory M).Additive :=
  letI := ModuleCat.tensorLeftAction A B
  letI := (finiteProjectiveModules A).restrictMonoidalLeftAction (ModuleCat.{u} B)
  haveI : (actionLeft (ModuleCat.{u} B) M).Additive := by
    rw [ObjectProperty.restrictMonoidalLeftAction_actionLeft]
    infer_instance
  inferInstance

instance (X : (finiteProjectiveModules B).FullSubcategory) :
    (actionRight (finiteProjectiveModules A).FullSubcategory X).Additive where
  map_add {_ _ f g} :=
    letI := ModuleCat.tensorLeftAction A B
    -- The restricted action on underlying morphisms is the action on all modules, by definition.
    ObjectProperty.hom_ext _
      (Functor.map_add (F := actionRight (ModuleCat.{u} A) X.obj) (f := f.hom) (g := g.hom))

end Action

attribute [local instance] ModuleCat.tensorLeftAction tensorLeftAction

variable {A : Type u} [CommRing A]

section Inclusion

variable (B : Type u) [Ring B] [Algebra A B] (M : (finiteProjectiveModules A).FullSubcategory)

/-- The action of a finitely generated projective `A`-module on finitely generated projective
`B`-modules, followed by the inclusion into all `B`-modules, is the inclusion followed by the action
on all `B`-modules. -/
-- Both composites send `X` to `X.obj ⊗[A] M.obj` and `f` to `f.hom ⊗ M.obj`, by the definition of
-- `tensorLeftAction` as a restriction of `ModuleCat.tensorLeftAction`.
noncomputable def actionLeftCompιIso :
    actionLeft (finiteProjectiveModules B).FullSubcategory M ⋙ (finiteProjectiveModules B).ι ≅
      (finiteProjectiveModules B).ι ⋙ actionLeft (ModuleCat.{u} B) M.obj :=
  Iso.refl _

@[simp]
theorem actionLeftCompιIso_hom_app (X : (finiteProjectiveModules B).FullSubcategory) :
    (actionLeftCompιIso B M).hom.app X = 𝟙 (ModuleCat.of B (X.obj ⊗[A] M.obj)) :=
  (rfl)

@[simp]
theorem actionLeftCompιIso_inv_app (X : (finiteProjectiveModules B).FullSubcategory) :
    (actionLeftCompιIso B M).inv.app X = 𝟙 (ModuleCat.of B (X.obj ⊗[A] M.obj)) :=
  (rfl)

end Inclusion

/-! ### Comparison with change of rings

Each isomorphism below is the one on all modules, transported along the squares that compare the
functors on finitely generated projective modules with those on all modules. Its lemmas
`_hom_app_hom` and `_inv_app_hom` say so for the components; on pure tensors the isomorphism of all
modules is computed by its lemmas in `ModuleCat`. They are not `@[simp]`, since their left-hand
sides mention composite functors, which `simp` unfolds.

A component is the preimage under the inclusion of a composite that also contains the associators
and the components of `TauCeti.FiniteProjectiveModules.actionLeftCompιIso`. These are identities,
and composing with an identity of modules changes nothing by definition, so the lemmas follow from
`CategoryTheory.Functor.map_preimage` by unfolding. -/

section Algebra

variable {B C : Type u} [Ring B] [Ring C] [Algebra A B] [Algebra A C] (f : B →ₐ[A] C)
  (M : (finiteProjectiveModules A).FullSubcategory)

/-- Extension of scalars along a homomorphism of `A`-algebras commutes with the action of a
finitely generated projective `A`-module. -/
noncomputable def actionLeftCompExtendScalarsIso :
    actionLeft (finiteProjectiveModules B).FullSubcategory M ⋙
        (f : B →+* C).finiteProjectiveModulesExtendScalars ≅
      (f : B →+* C).finiteProjectiveModulesExtendScalars ⋙
        actionLeft (finiteProjectiveModules C).FullSubcategory M :=
  let E := (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules C).ι <|
    (CatCommSq.hComp' ⟨actionLeftCompιIso B M⟩ ⟨E⟩).iso ≪≫
      Functor.isoWhiskerLeft _ (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj) ≪≫
        (CatCommSq.hComp' ⟨E⟩ ⟨actionLeftCompιIso C M⟩).iso.symm

theorem actionLeftCompExtendScalarsIso_hom_app_hom
    (X : (finiteProjectiveModules B).FullSubcategory) :
    ((actionLeftCompExtendScalarsIso f M).hom.app X).hom =
      (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.hom.app (M ⊙ₗ X) ≫
        (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj).hom.app X.obj ≫
          M.obj ⊴ₗ (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.inv.app X :=
  ((finiteProjectiveModules C).ι.map_preimage _).trans
    congr((f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.hom.app (M ⊙ₗ X) ≫
      $((BalancedExtension.functor.{u, u, u} (f : B →+* C)).map_id (M.obj ⊙ₗ X.obj)) ≫
        (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj).hom.app X.obj ≫
          M.obj ⊴ₗ (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.inv.app X)

theorem actionLeftCompExtendScalarsIso_inv_app_hom
    (X : (finiteProjectiveModules B).FullSubcategory) :
    ((actionLeftCompExtendScalarsIso f M).inv.app X).hom =
      M.obj ⊴ₗ (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.hom.app X ≫
        (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj).inv.app X.obj ≫
          (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.inv.app (M ⊙ₗ X) :=
  ((finiteProjectiveModules C).ι.map_preimage _).trans
    congr(M.obj ⊴ₗ (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.hom.app X ≫
      (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj).inv.app X.obj ≫
        $((BalancedExtension.functor.{u, u, u} (f : B →+* C)).map_id (M.obj ⊙ₗ X.obj)) ≫
          (f : B →+* C).finiteProjectiveModulesExtendScalarsCompιIso.inv.app (M ⊙ₗ X))

section RestrictScalars

variable (hfin : letI := (f : B →+* C).toModule; Module.Finite B C)
  (hproj : letI := (f : B →+* C).toModule; Module.Projective B C)

/-- Restriction of scalars along a finite projective homomorphism of `A`-algebras commutes with the
action of a finitely generated projective `A`-module. -/
noncomputable def actionLeftCompRestrictScalarsIso :
    actionLeft (finiteProjectiveModules C).FullSubcategory M ⋙
        (f : B →+* C).finiteProjectiveModulesRestrictScalars hfin hproj ≅
      (f : B →+* C).finiteProjectiveModulesRestrictScalars hfin hproj ⋙
        actionLeft (finiteProjectiveModules B).FullSubcategory M :=
  let R := (f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules B).ι <|
    (CatCommSq.hComp' ⟨actionLeftCompιIso C M⟩ ⟨R⟩).iso ≪≫
      Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsCompActionLeftIso f M.obj).symm ≪≫
        (CatCommSq.hComp' ⟨R⟩ ⟨actionLeftCompιIso B M⟩).iso.symm

theorem actionLeftCompRestrictScalarsIso_hom_app_hom
    (X : (finiteProjectiveModules C).FullSubcategory) :
    ((actionLeftCompRestrictScalarsIso f M hfin hproj).hom.app X).hom =
      ((f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj).hom.app (M ⊙ₗ X) ≫
        (ModuleCat.restrictScalarsCompActionLeftIso f M.obj).inv.app X.obj ≫
          M.obj ⊴ₗ ((f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso
            hfin hproj).inv.app X :=
  (finiteProjectiveModules B).ι.map_preimage _

theorem actionLeftCompRestrictScalarsIso_inv_app_hom
    (X : (finiteProjectiveModules C).FullSubcategory) :
    ((actionLeftCompRestrictScalarsIso f M hfin hproj).inv.app X).hom =
      M.obj ⊴ₗ ((f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso
          hfin hproj).hom.app X ≫
        (ModuleCat.restrictScalarsCompActionLeftIso f M.obj).hom.app X.obj ≫
          ((f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso
            hfin hproj).inv.app (M ⊙ₗ X) :=
  (finiteProjectiveModules B).ι.map_preimage _

end RestrictScalars

end Algebra

section BaseChange

variable {A' : Type u} [CommRing A'] [Algebra A A'] (B : Type u) [Ring B] [Algebra A B]
  [Algebra A' B] [IsScalarTower A A' B] (M : (finiteProjectiveModules A).FullSubcategory)

/-- For commutative rings `A → A'` and an `A'`-algebra `B`, the extension of scalars `A' ⊗_A M` of
a finitely generated projective `A`-module acts on finitely generated projective `B`-modules as `M`
does. -/
noncomputable def actionLeftExtendScalarsIso :
    actionLeft (finiteProjectiveModules B).FullSubcategory
        ((algebraMap A A').finiteProjectiveModulesExtendScalars.obj M) ≅
      actionLeft (finiteProjectiveModules B).FullSubcategory M :=
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules B).ι <|
    actionLeftCompιIso B _ ≪≫
      Functor.isoWhiskerLeft _ ((curriedAction (ModuleCat.{u} A') (ModuleCat.{u} B)).mapIso
        ((algebraMap A A').finiteProjectiveModulesExtendScalarsCompιIso.app M) ≪≫
          ModuleCat.actionLeftBalancedExtensionIso B M.obj) ≪≫
        (actionLeftCompιIso B M).symm

theorem actionLeftExtendScalarsIso_hom_app_hom
    (X : (finiteProjectiveModules B).FullSubcategory) :
    ((actionLeftExtendScalarsIso (A' := A') B M).hom.app X).hom =
      (algebraMap A A').finiteProjectiveModulesExtendScalarsCompιIso.hom.app M ⊵ₗ X.obj ≫
        (ModuleCat.actionLeftBalancedExtensionIso B M.obj).hom.app X.obj :=
  (finiteProjectiveModules B).ι.map_preimage _

theorem actionLeftExtendScalarsIso_inv_app_hom
    (X : (finiteProjectiveModules B).FullSubcategory) :
    ((actionLeftExtendScalarsIso (A' := A') B M).inv.app X).hom =
      (ModuleCat.actionLeftBalancedExtensionIso B M.obj).inv.app X.obj ≫
        (algebraMap A A').finiteProjectiveModulesExtendScalarsCompιIso.inv.app M ⊵ₗ X.obj :=
  (finiteProjectiveModules B).ι.map_preimage _

end BaseChange

section Projection

variable (A) (B : Type u) [Ring B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]

/-- **Extending and then restricting scalars tensors with the algebra.** For a finite projective
algebra `B` over a commutative ring `A`, extending the scalars of finitely generated projective
right `A`-modules to `B` and restricting them back is the action of the `A`-module `B`. -/
noncomputable def extendScalarsCompRestrictScalarsIso :
    (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars ⋙
        (RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalars
          (finite_op_algebraMap_iff.2 ‹_›) (projective_op_algebraMap_iff.2 ‹_›) ≅
      actionLeft (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory (of A B) :=
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules Aᵐᵒᵖ).ι <|
    (CatCommSq.hComp' ⟨(RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso⟩
      ⟨(RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _⟩).iso ≪≫
      Functor.isoWhiskerLeft _ (ModuleCat.balancedExtensionCompRestrictScalarsIso A B) ≪≫
        (actionLeftCompιIso Aᵐᵒᵖ (of A B)).symm

theorem extendScalarsCompRestrictScalarsIso_hom_app_hom
    (X : (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory) :
    ((extendScalarsCompRestrictScalarsIso A B).hom.app X).hom =
      ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _).hom.app
          ((RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars.obj X) ≫
        (ModuleCat.restrictScalars (RingHom.op (algebraMap A B))).map
          ((RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso.hom.app X) ≫
            (ModuleCat.balancedExtensionCompRestrictScalarsIso A B).hom.app X.obj :=
  (finiteProjectiveModules Aᵐᵒᵖ).ι.map_preimage _

theorem extendScalarsCompRestrictScalarsIso_inv_app_hom
    (X : (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory) :
    ((extendScalarsCompRestrictScalarsIso A B).inv.app X).hom =
      (ModuleCat.balancedExtensionCompRestrictScalarsIso A B).inv.app X.obj ≫
        (ModuleCat.restrictScalars (RingHom.op (algebraMap A B))).map
          ((RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso.inv.app X) ≫
            ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso
              _ _).inv.app _ :=
  (finiteProjectiveModules Aᵐᵒᵖ).ι.map_preimage _

end Projection

section ProjectionComm

variable (A) (B : Type u) [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
  (Q : (finiteProjectiveModules B).FullSubcategory)

/-- **The projection isomorphism.** For a finite projective commutative algebra `B` over a
commutative ring `A`, extending the scalars of finitely generated projective right `A`-modules to
`B`, acting by a finitely generated projective `B`-module `Q` and restricting back to `A` is the
action of `Q` regarded as an `A`-module. -/
noncomputable def extendScalarsCompActionLeftCompRestrictScalarsIso :
    (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars ⋙
        actionLeft (finiteProjectiveModules Bᵐᵒᵖ).FullSubcategory Q ⋙
          (RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalars
            (finite_op_algebraMap_iff.2 ‹_›) (projective_op_algebraMap_iff.2 ‹_›) ≅
      actionLeft (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory
        (((algebraMap A B).finiteProjectiveModulesRestrictScalars
          (by rwa [RingHom.toModule_algebraMap]) (by rwa [RingHom.toModule_algebraMap])).obj Q) :=
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules Aᵐᵒᵖ).ι <|
    (CatCommSq.hComp' ⟨(RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso⟩
      (CatCommSq.hComp' ⟨actionLeftCompιIso Bᵐᵒᵖ Q⟩
        ⟨(RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _⟩)).iso ≪≫
      Functor.isoWhiskerLeft _
        (ModuleCat.balancedExtensionCompActionLeftCompRestrictScalarsIso B Q.obj ≪≫
          (curriedAction (ModuleCat.{u} A) (ModuleCat.{u} Aᵐᵒᵖ)).mapIso
            (((algebraMap A B).finiteProjectiveModulesRestrictScalarsCompιIso _ _).app Q).symm) ≪≫
        (actionLeftCompιIso Aᵐᵒᵖ _).symm

theorem extendScalarsCompActionLeftCompRestrictScalarsIso_hom_app_hom
    (X : (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory) :
    ((extendScalarsCompActionLeftCompRestrictScalarsIso A B Q).hom.app X).hom =
      ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _).hom.app _ ≫
        (ModuleCat.restrictScalars (RingHom.op (algebraMap A B))).map (Q.obj ⊴ₗ
          (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso.hom.app X) ≫
            (ModuleCat.balancedExtensionCompActionLeftCompRestrictScalarsIso B Q.obj).hom.app
              X.obj ≫
                ((algebraMap A B).finiteProjectiveModulesRestrictScalarsCompιIso _ _).inv.app Q ⊵ₗ
                  X.obj :=
  (finiteProjectiveModules Aᵐᵒᵖ).ι.map_preimage _

theorem extendScalarsCompActionLeftCompRestrictScalarsIso_inv_app_hom
    (X : (finiteProjectiveModules Aᵐᵒᵖ).FullSubcategory) :
    ((extendScalarsCompActionLeftCompRestrictScalarsIso A B Q).inv.app X).hom =
      ((algebraMap A B).finiteProjectiveModulesRestrictScalarsCompιIso _ _).hom.app Q ⊵ₗ X.obj ≫
        (ModuleCat.balancedExtensionCompActionLeftCompRestrictScalarsIso B Q.obj).inv.app X.obj ≫
          (ModuleCat.restrictScalars (RingHom.op (algebraMap A B))).map (Q.obj ⊴ₗ
            (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalarsCompιIso.inv.app X) ≫
              ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso
                _ _).inv.app (Q ⊙ₗ
                  (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars.obj X) :=
  (finiteProjectiveModules Aᵐᵒᵖ).ι.map_preimage _

end ProjectionComm

end TauCeti.FiniteProjectiveModules
