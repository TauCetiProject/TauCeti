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
  letI := (finiteProjectiveModules A).monoidalLeftActionRestrict (ModuleCat.{u} B)
  haveI : (finiteProjectiveModules B).IsStableUnderLeftAction
      (finiteProjectiveModules A).FullSubcategory := ⟨fun M _ hX ↦ prop_tensor hX M.property⟩
  (finiteProjectiveModules B).fullSubcategoryMonoidalLeftAction

attribute [local instance] tensorLeftAction

variable {A B}

/-! The lemmas on morphisms, associators and unitors below are not `@[simp]`: the projections of
`CategoryTheory.ObjectProperty.fullSubcategoryMonoidalLeftActionStruct` already rewrite their
left-hand sides, to a form that no longer mentions this action. -/

theorem actionObj_obj (M : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) :
    (M ⊙ₗ X).obj = ModuleCat.of B (X.obj ⊗[A] M.obj) :=
  rfl

theorem actionHomRight_hom_hom (M : (finiteProjectiveModules A).FullSubcategory)
    {X Y : (finiteProjectiveModules B).FullSubcategory} (f : X ⟶ Y) :
    (M ⊴ₗ f).hom.hom = AlgebraTensorModule.rTensor A M.obj f.hom.hom :=
  rfl

theorem actionHomLeft_hom_hom {M N : (finiteProjectiveModules A).FullSubcategory} (f : M ⟶ N)
    (X : (finiteProjectiveModules B).FullSubcategory) :
    (f ⊵ₗ X).hom.hom = AlgebraTensorModule.lTensor B X.obj f.hom.hom :=
  rfl

theorem actionAssocIso_hom_hom_hom_tmul (M N : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) (m : M.obj) (n : N.obj) :
    (αₗ M N X).hom.hom.hom (x ⊗ₜ[A] (m ⊗ₜ[A] n)) = (x ⊗ₜ[A] n) ⊗ₜ[A] m :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.monoidalLeftActionRestrict_actionAssocIso _ M N X.obj)).hom.hom
    (x ⊗ₜ[A] (m ⊗ₜ[A] n)))

theorem actionAssocIso_inv_hom_hom_tmul (M N : (finiteProjectiveModules A).FullSubcategory)
    (X : (finiteProjectiveModules B).FullSubcategory) (x : X.obj) (m : M.obj) (n : N.obj) :
    (αₗ M N X).inv.hom.hom ((x ⊗ₜ[A] n) ⊗ₜ[A] m) = x ⊗ₜ[A] (m ⊗ₜ[A] n) :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.monoidalLeftActionRestrict_actionAssocIso _ M N X.obj)).inv.hom
    ((x ⊗ₜ[A] n) ⊗ₜ[A] m))

theorem actionUnitIso_hom_hom_hom_tmul (X : (finiteProjectiveModules B).FullSubcategory)
    (x : X.obj) (a : A) :
    (λₗ[(finiteProjectiveModules A).FullSubcategory] X).hom.hom.hom (x ⊗ₜ[A] a) = a • x :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.monoidalLeftActionRestrict_actionUnitIso
    (finiteProjectiveModules A) X.obj)).hom.hom (x ⊗ₜ[A] a)).trans
      (ModuleCat.actionUnitIso_hom_tmul X.obj x a)

theorem actionUnitIso_inv_hom_hom_apply (X : (finiteProjectiveModules B).FullSubcategory)
    (x : X.obj) :
    (λₗ[(finiteProjectiveModules A).FullSubcategory] X).inv.hom.hom x = x ⊗ₜ[A] (1 : A) :=
  letI := ModuleCat.tensorLeftAction A B
  congr(($(ObjectProperty.monoidalLeftActionRestrict_actionUnitIso
    (finiteProjectiveModules A) X.obj)).inv.hom x)

-- In the two instances below, the action and the sum of morphisms are computed on pure tensors by
-- definition, so additivity is that of `⊗ₜ` in each factor.
instance (M : (finiteProjectiveModules A).FullSubcategory) :
    (actionLeft (finiteProjectiveModules B).FullSubcategory M).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    AlgebraTensorModule.ext fun x m ↦ TensorProduct.add_tmul (f.hom x) (g.hom x) m

instance (X : (finiteProjectiveModules B).FullSubcategory) :
    (actionRight (finiteProjectiveModules A).FullSubcategory X).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <|
    AlgebraTensorModule.ext fun x m ↦ TensorProduct.tmul_add x (f.hom m) (g.hom m)

end Action

attribute [local instance] tensorLeftAction

variable {A : Type u} [CommRing A]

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
  letI := ModuleCat.tensorLeftAction A B
  letI := ModuleCat.tensorLeftAction A C
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules C).ι <|
    Functor.isoWhiskerLeft (finiteProjectiveModules B).ι
      (ModuleCat.actionLeftCompBalancedExtensionIso f M.obj)

/-- Restriction of scalars along a finite projective homomorphism of `A`-algebras commutes with the
action of a finitely generated projective `A`-module. -/
noncomputable def actionLeftCompRestrictScalarsIso
    (hfin : letI := (f : B →+* C).toModule; Module.Finite B C)
    (hproj : letI := (f : B →+* C).toModule; Module.Projective B C) :
    actionLeft (finiteProjectiveModules C).FullSubcategory M ⋙
        (f : B →+* C).finiteProjectiveModulesRestrictScalars hfin hproj ≅
      (f : B →+* C).finiteProjectiveModulesRestrictScalars hfin hproj ⋙
        actionLeft (finiteProjectiveModules B).FullSubcategory M :=
  letI := ModuleCat.tensorLeftAction A B
  letI := ModuleCat.tensorLeftAction A C
  let R := (f : B →+* C).finiteProjectiveModulesRestrictScalars hfin hproj
  let e := (f : B →+* C).finiteProjectiveModulesRestrictScalarsCompιIso hfin hproj
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules B).ι <|
    (Functor.isoWhiskerLeft (actionLeft (finiteProjectiveModules C).FullSubcategory M) e :
      (actionLeft (finiteProjectiveModules C).FullSubcategory M ⋙ R) ⋙
        (finiteProjectiveModules B).ι ≅ _) ≪≫
    (Functor.isoWhiskerLeft (finiteProjectiveModules C).ι
      (ModuleCat.restrictScalarsCompActionLeftIso f M.obj)).symm ≪≫
    (Functor.isoWhiskerRight e (actionLeft (ModuleCat.{u} B) M.obj)).symm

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
  letI := ModuleCat.tensorLeftAction A B
  letI := ModuleCat.tensorLeftAction A' B
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules B).ι <|
    Functor.isoWhiskerLeft (finiteProjectiveModules B).ι
      (ModuleCat.actionLeftBalancedExtensionIso B M.obj)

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
  letI := ModuleCat.tensorLeftAction A Aᵐᵒᵖ
  let E := (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules Aᵐᵒᵖ).ι <|
    (Functor.isoWhiskerLeft E
      ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _) :
        (E ⋙ _) ⋙ (finiteProjectiveModules Aᵐᵒᵖ).ι ≅ _) ≪≫
    Functor.isoWhiskerLeft (finiteProjectiveModules Aᵐᵒᵖ).ι
      (ModuleCat.balancedExtensionCompRestrictScalarsIso A B)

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
  letI := ModuleCat.tensorLeftAction A Aᵐᵒᵖ
  letI := ModuleCat.tensorLeftAction B Bᵐᵒᵖ
  let E := (RingHom.op (algebraMap A B)).finiteProjectiveModulesExtendScalars
  let T := actionLeft (finiteProjectiveModules Bᵐᵒᵖ).FullSubcategory Q
  Functor.fullyFaithfulCancelRight (finiteProjectiveModules Aᵐᵒᵖ).ι <|
    (Functor.isoWhiskerLeft (E ⋙ T)
      ((RingHom.op (algebraMap A B)).finiteProjectiveModulesRestrictScalarsCompιIso _ _) :
        (E ⋙ T ⋙ _) ⋙ (finiteProjectiveModules Aᵐᵒᵖ).ι ≅ _) ≪≫
    (Functor.isoWhiskerLeft (finiteProjectiveModules Aᵐᵒᵖ).ι
      (ModuleCat.balancedExtensionCompActionLeftCompRestrictScalarsIso B Q.obj)) ≪≫
    Functor.isoWhiskerLeft (finiteProjectiveModules Aᵐᵒᵖ).ι
      ((curriedAction (ModuleCat.{u} A) (ModuleCat.{u} Aᵐᵒᵖ)).mapIso
        (((algebraMap A B).finiteProjectiveModulesRestrictScalarsCompιIso _ _).app Q).symm)

end ProjectionComm

end TauCeti.FiniteProjectiveModules
