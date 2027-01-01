/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.SheafCompose
public import TauCeti.CategoryTheory.Sites.Pullback.SheafCompose
import TauCeti.AlgebraicGeometry.Sites.Small
import TauCeti.CategoryTheory.Sites.PreservesTerminal

/-!
# Extension by zero and change of coefficients on the small étale site

Let `R : A ⥤ B` be a functor between coefficient categories which sends étale sheaves to étale
sheaves, for instance the functor which forgets the action of a ring `Λ` on a module. For an étale
morphism `j : X ⟶ Y`, the inverse image `j^*` commutes with `R`
(`AlgebraicGeometry.Scheme.Hom.sheafComposeCompSmallEtalePullbackIso`). By adjunction there is a
natural map

  `j_! (R F) ⟶ R (j_! F)`.

It is the comparison of `R` with the sheaf pullback along `j.smallEtaleMap`, so it is an isomorphism
if `R` is a left adjoint and `j_!` exists for both coefficient categories. This applies to
restriction of scalars and to the functor which forgets the action of `Λ`. So extension by zero of a
sheaf of `Λ`-modules agrees with extension by zero of the underlying sheaf of abelian groups,
without assuming that `j` is a monomorphism.

For functors `R` which are not left adjoints, the map is an isomorphism if `j` is an étale
monomorphism, for instance an open immersion, `R` preserves filtered colimits, and isomorphisms of
étale sheaves with values in `B` can be tested on stalks. For the last condition we assume that `B`
is a concrete category whose forgetful functor reflects isomorphisms, preserves filtered colimits
and sends étale sheaves to sheaves of sets, as for abelian groups or modules; `A` and `B` also have
zero morphisms, products and colimits. Indeed, the map is an isomorphism after applying `j^*`, and
the stalks of both sides vanish off the image of `j`. Here `R 0 = 0`, because the value of a sheaf
on the empty scheme is zero.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroCoefficientMap`: the natural map
  `j_! (R F) ⟶ R (j_! F)`.
* `AlgebraicGeometry.Scheme.Hom.isIso_smallEtaleExtensionByZeroCoefficientMap_of_isLeftAdjoint`: it
  is an isomorphism for a left adjoint `R` and every étale morphism `j`.
* `AlgebraicGeometry.Scheme.Hom.isIso_smallEtaleExtensionByZeroCoefficientMap`: it is an isomorphism
  for an étale monomorphism `j`, under the conditions above on `R`, `A` and `B`.
* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroForgetIso`: extension by zero commutes with
  the forgetful functor from `Λ`-modules to abelian groups.

## References

* The Stacks Project, Section 59.70, Extension by zero (tag 03S2).
* The Stacks Project, Modules on Sites, Remark 18.19.6 (tag 08P4).
-/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] {A B : Type*} [Category* A] [Category* B]
  (R : A ⥤ B) [(smallEtaleTopology X).HasSheafCompose R] [(smallEtaleTopology Y).HasSheafCompose R]

variable [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]
  [(j.smallEtaleMap.sheafPushforwardContinuous B (smallEtaleTopology X)
    (smallEtaleTopology Y)).IsRightAdjoint]

/-- The natural map `j_! (R F) ⟶ R (j_! F)` for an étale morphism `j` and a functor `R` between the
coefficient categories. It is the mate of the isomorphism `R (j^* F) ≅ j^* (R F)`. -/
noncomputable def smallEtaleExtensionByZeroCoefficientMap :
    sheafCompose (smallEtaleTopology X) R ⋙ j.smallEtaleExtensionByZero B ⟶
      j.smallEtaleExtensionByZero A ⋙ sheafCompose (smallEtaleTopology Y) R :=
  (mateEquiv (j.smallEtaleExtensionByZeroAdjunction A)
    (j.smallEtaleExtensionByZeroAdjunction B)).symm (j.sheafComposeCompSmallEtalePullbackIso R).inv

/-- The transpose of `j_! (R F) ⟶ R (j_! F)` is the map `R F ⟶ R (j^* j_! F) ≅ j^* (R (j_! F))`
given by the unit. -/
@[reassoc]
theorem unit_smallEtaleExtensionByZeroCoefficientMap_app (F : Sheaf (smallEtaleTopology X) A) :
    (j.smallEtaleExtensionByZeroAdjunction B).unit.app
        ((sheafCompose (smallEtaleTopology X) R).obj F) ≫
        (j.smallEtalePullback B).map ((j.smallEtaleExtensionByZeroCoefficientMap R).app F) =
      (sheafCompose (smallEtaleTopology X) R).map
          ((j.smallEtaleExtensionByZeroAdjunction A).unit.app F) ≫
        (j.sheafComposeCompSmallEtalePullbackIso R).inv.app
          ((j.smallEtaleExtensionByZero A).obj F) :=
  (unit_mateEquiv_symm (j.smallEtaleExtensionByZeroAdjunction A)
    (j.smallEtaleExtensionByZeroAdjunction B) _ F).symm

/-- The map `j_! (R F) ⟶ R (j_! F)` is compatible with the counits: on `F = j^* G`, followed by `R`
of the counit `j_! j^* G ⟶ G`, it is the counit for `R G`. -/
@[reassoc]
theorem smallEtaleExtensionByZeroCoefficientMap_app_counit (G : Sheaf (smallEtaleTopology Y) A) :
    (j.smallEtaleExtensionByZeroCoefficientMap R).app ((j.smallEtalePullback A).obj G) ≫
        (sheafCompose (smallEtaleTopology Y) R).map
          ((j.smallEtaleExtensionByZeroAdjunction A).counit.app G) =
      (j.smallEtaleExtensionByZero B).map
          ((j.sheafComposeCompSmallEtalePullbackIso R).inv.app G) ≫
        (j.smallEtaleExtensionByZeroAdjunction B).counit.app
          ((sheafCompose (smallEtaleTopology Y) R).obj G) :=
  (mateEquiv_counit_symm (j.smallEtaleExtensionByZeroAdjunction A)
    (j.smallEtaleExtensionByZeroAdjunction B) _ G).symm

/-- The natural map `j_! (R F) ⟶ R (j_! F)` is the comparison of `R` with the sheaf pullback along
`j.smallEtaleMap`. -/
theorem smallEtaleExtensionByZeroCoefficientMap_eq :
    j.smallEtaleExtensionByZeroCoefficientMap R =
      j.smallEtaleMap.sheafComposeCompSheafPullbackHom R (smallEtaleTopology X)
        (smallEtaleTopology Y) := by
  ext1
  ext1 F
  refine ((j.smallEtaleExtensionByZeroAdjunction B).homEquiv _ _).injective ?_
  simp only [Adjunction.homEquiv_unit]
  refine (j.unit_smallEtaleExtensionByZeroCoefficientMap_app R F).trans ?_
  simp only [smallEtaleExtensionByZeroAdjunction_unit_app, Category.assoc, Functor.map_comp,
    sheafComposeCompSmallEtalePullbackIso_inv_app]
  rw [← NatTrans.naturality, Functor.unit_sheafComposeCompSheafPullbackHom_app_assoc,
    Functor.sheafComposeCompSheafPushforwardContinuousIso_inv_app]
  congr 1
  have h : (sheafCompose (smallEtaleTopology X) R).map
        ((j.smallEtalePullbackIsoMapPushforward A).inv.app
          ((j.smallEtaleExtensionByZero A).obj F)) ≫
      (sheafCompose (smallEtaleTopology X) R).map
        ((j.smallEtalePullbackIsoMapPushforward A).hom.app
          ((j.smallEtaleExtensionByZero A).obj F)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  -- `R` of the restriction of `j_! F` is by definition the restriction of `R (j_! F)`.
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)

/-- **Extension by zero commutes with a left adjoint change of coefficients.** For an étale morphism
`j` and a left adjoint functor `R : A ⥤ B` which sends étale sheaves to étale sheaves, for instance
restriction of scalars, `j_! (R F) ⟶ R (j_! F)` is an isomorphism. -/
instance isIso_smallEtaleExtensionByZeroCoefficientMap_of_isLeftAdjoint [R.IsLeftAdjoint] :
    IsIso (j.smallEtaleExtensionByZeroCoefficientMap R) := by
  rw [smallEtaleExtensionByZeroCoefficientMap_eq]
  infer_instance

/-- For an étale monomorphism `j`, the map `j_! (R F) ⟶ R (j_! F)` is an isomorphism over `X`. -/
instance isIso_smallEtalePullback_map_smallEtaleExtensionByZeroCoefficientMap_app [Mono j]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((j.smallEtalePullback B).map
      ((j.smallEtaleExtensionByZeroCoefficientMap R).app F)) := by
  have h := j.unit_smallEtaleExtensionByZeroCoefficientMap_app R F
  exact IsIso.of_isIso_fac_left h

/-- **Extension by zero along a monomorphism commutes with change of coefficients.** Let `j` be an
étale monomorphism, for instance an open immersion, and `R : A ⥤ B` a functor which preserves
filtered colimits and sends étale sheaves to étale sheaves. Let `A` and `B` have zero morphisms,
products and colimits, and let `B` be a concrete category whose forgetful functor reflects
isomorphisms, preserves filtered colimits and sends étale sheaves to sheaves of sets, as for abelian
groups or modules. Then `j_! (R F) ⟶ R (j_! F)` is an isomorphism. -/
instance isIso_smallEtaleExtensionByZeroCoefficientMap [Mono j]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [PreservesFilteredColimitsOfSize.{u, u} R]
    [HasProducts.{u} B] [HasColimitsOfSize.{u, u} B]
    {FB : B → B → Type*} {CB : B → Type u}
    [∀ M N, FunLike (FB M N) (CB M) (CB N)] [ConcreteCategory.{u} B FB]
    [(CategoryTheory.forget B).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget B)]
    [(smallEtaleTopology Y).HasSheafCompose (CategoryTheory.forget B)] :
    IsIso (j.smallEtaleExtensionByZeroCoefficientMap R) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun F ↦ ?_
  suffices h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      IsIso ((pointSmallEtale s).sheafFiber.map
        ((j.smallEtaleExtensionByZeroCoefficientMap R).app F)) by
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms B).isIso_iff]
    rintro ⟨_, ⟨y⟩⟩
    exact h _ _
  intro Ω _ _ s
  by_cases hs : s default ∈ Set.range j
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨t, rfl, -⟩ := exists_fac_of_etale_of_isSepClosed j s x hx
    exact (NatIso.isIso_map_iff (j.smallEtalePullbackCompSheafFiberIso B t) _).1
      (by rw [Functor.comp_map]; infer_instance)
  · let E : Y.Etale := Etale.mk (Scheme.emptyTo Y)
    -- The underlying scheme of `Etale.mk f` is by definition the source of `f`, here `∅`.
    have : IsEmpty E.left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
    have hE : ⊥ ∈ smallEtaleTopology Y E := bot_mem_smallGrothendieckTopology E
    have := GrothendieckTopology.preservesTerminal_of_hasSheafCompose hE R
    exact (j.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range B hs _).isIso
      (((j.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range A hs
        F).isTerminal.isTerminalObj R _).isZero.of_iso
          (((pointSmallEtale _).sheafFiberCompIso R).app _)) _

/-- **Agreement with extension by zero of abelian sheaves.** For an étale morphism `j`, the abelian
sheaf underlying the extension by zero of a sheaf of `Λ`-modules is the extension by zero of the
underlying abelian sheaf. -/
noncomputable def smallEtaleExtensionByZeroForgetIso (Λ : Type u) [Ring Λ]
    [(j.smallEtaleMap.sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u} (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    sheafCompose (smallEtaleTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        j.smallEtaleExtensionByZero AddCommGrpCat.{u} ≅
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) ⋙
        sheafCompose (smallEtaleTopology Y) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  asIso (j.smallEtaleExtensionByZeroCoefficientMap (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}))

/-- The isomorphism `smallEtaleExtensionByZeroForgetIso` is the natural map. -/
@[simp]
theorem smallEtaleExtensionByZeroForgetIso_hom (Λ : Type u) [Ring Λ]
    [(j.smallEtaleMap.sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u} (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    (j.smallEtaleExtensionByZeroForgetIso Λ).hom =
      j.smallEtaleExtensionByZeroCoefficientMap (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  (rfl)

/-- The inverse of `smallEtaleExtensionByZeroForgetIso` is the inverse of the natural map. -/
@[simp]
theorem smallEtaleExtensionByZeroForgetIso_inv (Λ : Type u) [Ring Λ]
    [(j.smallEtaleMap.sheafPushforwardContinuous (ModuleCat.{u} Λ) (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous AddCommGrpCat.{u} (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint] :
    (j.smallEtaleExtensionByZeroForgetIso Λ).inv =
      inv (j.smallEtaleExtensionByZeroCoefficientMap
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})) :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
