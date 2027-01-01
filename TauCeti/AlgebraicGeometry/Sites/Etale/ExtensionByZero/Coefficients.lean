/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.SheafCompose
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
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

It is an isomorphism if `j` is an étale monomorphism, for instance an open immersion, `R` preserves
filtered colimits, and isomorphisms of étale sheaves with values in `B` can be tested on stalks. For
the last condition we assume that `B` is a concrete category whose forgetful functor reflects
isomorphisms, preserves filtered colimits and sends étale sheaves to sheaves of sets, as for abelian
groups or modules; `A` and `B` also have zero morphisms, products and colimits. Indeed, the map is
an isomorphism after applying `j^*`, and the stalks of both sides vanish off the image of `j`. Here
`R 0 = 0`, because the value of a sheaf on the empty scheme is zero. In particular, extension by
zero of a sheaf of `Λ`-modules agrees with extension by zero of the underlying sheaf of abelian
groups.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroCoefficientMap`: the natural map
  `j_! (R F) ⟶ R (j_! F)`.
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

/-- For an étale monomorphism `j`, the map `j_! (R F) ⟶ R (j_! F)` is an isomorphism over `X`. -/
instance isIso_smallEtalePullback_map_smallEtaleExtensionByZeroCoefficientMap_app [Mono j]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((j.smallEtalePullback B).map
      ((j.smallEtaleExtensionByZeroCoefficientMap R).app F)) := by
  have h := j.unit_smallEtaleExtensionByZeroCoefficientMap_app R F
  exact IsIso.of_isIso_fac_left h

/-- **Extension by zero commutes with change of coefficients.** Let `j` be an étale monomorphism,
for instance an open immersion, and `R : A ⥤ B` a functor which preserves filtered colimits and
sends étale sheaves to étale sheaves. Let `A` and `B` have zero morphisms, products and colimits,
and let `B` be a concrete category whose forgetful functor reflects isomorphisms, preserves filtered
colimits and sends étale sheaves to sheaves of sets, as for abelian groups or modules. Then
`j_! (R F) ⟶ R (j_! F)` is an isomorphism. -/
instance isIso_smallEtaleExtensionByZeroCoefficientMap [Mono j]
    {A B : Type*} [Category* A] [Category.{u} B] (R : A ⥤ B)
    [(smallEtaleTopology X).HasSheafCompose R] [(smallEtaleTopology Y).HasSheafCompose R]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous B (smallEtaleTopology X)
      (smallEtaleTopology Y)).IsRightAdjoint]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A] [PreservesFilteredColimitsOfSize.{u, u} R]
    [HasProducts.{u} B] [HasColimitsOfSize.{u, u} B]
    {FB : B → B → Type*} {CB : B → Type u}
    [∀ M N, FunLike (FB M N) (CB M) (CB N)] [ConcreteCategory.{u} B FB]
    [(CategoryTheory.forget B).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget B)]
    [(smallEtaleTopology Y).HasSheafCompose (CategoryTheory.forget B)] :
    IsIso (j.smallEtaleExtensionByZeroCoefficientMap R) := by
  have : IsOpenImmersion j := .of_etale_of_universallyInjective j
  refine (NatTrans.isIso_iff_isIso_app _).2 fun F ↦ ?_
  have hp : ⋃ y : Y, Set.range (GeometricPoint.ofPoint y).hom = .univ :=
    Set.eq_univ_of_forall fun y ↦
      Set.mem_iUnion.mpr ⟨y, default, GeometricPoint.ofPoint_hom_apply y _⟩
  suffices h : ∀ y : Y, IsIso ((pointSmallEtale (GeometricPoint.ofPoint y).hom).sheafFiber.map
      ((j.smallEtaleExtensionByZeroCoefficientMap R).app F)) by
    rw [((isConservative_pointSmallEtale _ hp).jointlyReflectIsomorphisms B).isIso_iff]
    rintro ⟨_, ⟨y⟩⟩
    exact h y
  intro y
  by_cases hy : y ∈ Set.range j
  · have hl : Set.range (GeometricPoint.ofPoint y).hom ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rwa [GeometricPoint.ofPoint_hom_apply]
    have hs := IsOpenImmersion.lift_fac j _ hl
    generalize IsOpenImmersion.lift j _ hl = t at hs
    rw [← hs]
    exact (NatIso.isIso_map_iff (j.smallEtalePullbackCompSheafFiberIso B t) _).1
      (by rw [Functor.comp_map]; infer_instance)
  · have hy' : (GeometricPoint.ofPoint y).hom default ∉ Set.range j := by
      rwa [GeometricPoint.ofPoint_hom_apply]
    let E : Y.Etale := Etale.mk (Scheme.emptyTo Y)
    -- The underlying scheme of `Etale.mk f` is by definition the source of `f`, here `∅`.
    have : IsEmpty E.left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
    have hE : ⊥ ∈ smallEtaleTopology Y E := bot_mem_smallGrothendieckTopology E
    have := GrothendieckTopology.preservesTerminal_of_hasSheafCompose hE R
    exact (j.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range B hy' _).isIso
      (((j.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range A hy'
        F).isTerminal.isTerminalObj R _).isZero.of_iso
          (((pointSmallEtale _).sheafFiberCompIso R).app _)) _

/-- **Agreement with extension by zero of abelian sheaves.** For an étale monomorphism `j`, for
instance an open immersion, the abelian sheaf underlying the extension by zero of a sheaf of
`Λ`-modules is the extension by zero of the underlying abelian sheaf. -/
noncomputable def smallEtaleExtensionByZeroForgetIso [Mono j] (Λ : Type u) [Ring Λ] :
    sheafCompose (smallEtaleTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        j.smallEtaleExtensionByZero AddCommGrpCat.{u} ≅
      j.smallEtaleExtensionByZero (ModuleCat.{u} Λ) ⋙
        sheafCompose (smallEtaleTopology Y) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  asIso (j.smallEtaleExtensionByZeroCoefficientMap (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}))

/-- The isomorphism `smallEtaleExtensionByZeroForgetIso` is the natural map. -/
@[simp]
theorem smallEtaleExtensionByZeroForgetIso_hom [Mono j] (Λ : Type u) [Ring Λ] :
    (j.smallEtaleExtensionByZeroForgetIso Λ).hom =
      j.smallEtaleExtensionByZeroCoefficientMap (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
  (rfl)

/-- The inverse of `smallEtaleExtensionByZeroForgetIso` is the inverse of the natural map. -/
@[simp]
theorem smallEtaleExtensionByZeroForgetIso_inv [Mono j] (Λ : Type u) [Ring Λ] :
    (j.smallEtaleExtensionByZeroForgetIso Λ).inv =
      inv (j.smallEtaleExtensionByZeroCoefficientMap
        (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})) :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom
