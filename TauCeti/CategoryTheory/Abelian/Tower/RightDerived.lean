/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Abelian.Replete
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.CategoryTheory.Abelian.RightDerived.Kernel
public import TauCeti.CategoryTheory.Preadditive.Injective.FunctorCategory

/-!
# The right derived functors of the limit of a tower

Let `C` be an abelian category with enough injectives and exact countable products. This file
computes the right derived functors of `lim : (ℕᵒᵖ ⥤ C) ⥤ C`: the first one is `lim¹`, the cokernel
`CategoryTheory.Functor.towerLimOne` of the product–difference map, and those of degree at least two
vanish. So the cohomology of the derived limit of a tower lies in degrees `0` and `1`. (In degree
`0` it is `lim` itself, by `CategoryTheory.Functor.rightDerivedZeroIsoSelf`.)

## Main declarations

* `CategoryTheory.Functor.rightDerivedOneLimIsoTowerLimOne`: `R¹lim F ≅ lim¹ F`, natural in `F`
  (`CategoryTheory.Functor.rightDerivedOneLimIsoTowerLimOne_hom_naturality`).
* `CategoryTheory.Functor.isZero_rightDerived_lim_add_two`: `Rⁿlim = 0` for `n ≥ 2`.
* `CategoryTheory.Functor.isZero_rightDerived_one_lim_of_epi`: in a replete category, `R¹lim F = 0`
  if all transitions of `F` are epimorphisms.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
* B. Bhatt, P. Scholze, *The pro-étale topology for schemes*, Propositions 3.1.10 and 3.1.11.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti

universe v u

namespace CategoryTheory.Functor

/-- The limit functor on diagrams in a preadditive category is additive. -/
instance {J D : Type*} [Category J] [Category D] [Preadditive D] [HasLimitsOfShape J D] :
    (lim : (J ⥤ D) ⥤ D).Additive where
  map_add := limit.hom_ext fun j ↦ by simp

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

variable (C) in
/-- The product of the terms of a tower, as a functor. -/
private def towerProdFunctor : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj F := ∏ᶜ fun n : ℕ ↦ F.obj (op n)
  map f := Limits.Pi.map fun n ↦ f.app (op n)

variable [CountableAB4Star C]

variable (C) in
/-- The product of the terms of a tower is the limit of its restriction to the discrete category. -/
private def towerProdFunctorIso :
    (whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n) ⋙ lim ≅ towerProdFunctor C :=
  NatIso.ofComponents (fun F ↦ HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _))
    fun f ↦ by
      refine Pi.hom_ext _ _ fun n ↦ ?_
      simp [towerProdFunctor]

private instance : PreservesFiniteLimits (towerProdFunctor C) := by
  have : PreservesFiniteLimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteLimits_of_natIso (towerProdFunctorIso C)

private instance : PreservesFiniteColimits (towerProdFunctor C) := by
  have : PreservesFiniteColimits
      ((whiskeringLeft _ _ C).obj (Discrete.functor fun n : ℕ ↦ op n)) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact preservesFiniteColimits_of_natIso (towerProdFunctorIso C)

variable [HasLimitsOfShape ℕᵒᵖ C]

variable (C) in
/-- The inclusion of the limit of a tower into the product of its terms. -/
private def limToTowerProd : lim ⟶ towerProdFunctor C where
  app F := Pi.lift fun n ↦ limit.π F (op n)
  naturality F G f := Pi.hom_ext _ _ fun n ↦ by simp [towerProdFunctor]

variable (C) in
/-- The product–difference map, as a natural transformation. -/
private def towerDifferenceNatTrans : towerProdFunctor C ⟶ towerProdFunctor C where
  app F := F.towerDifference
  naturality _ _ f := (towerDifference_naturality f).symm

private instance (F : ℕᵒᵖ ⥤ C) : Mono ((limToTowerProd C).app F) :=
  mono_of_isLimit_fork (isLimitKernelForkOfIsLimit (limit.isLimit F))

omit [CountableAB4Star C] in
/-- The inclusion of the limit composed with the product–difference map is zero. -/
private lemma limToTowerProd_comp_towerDifference (F : ℕᵒᵖ ⥤ C) :
    (limToTowerProd C).app F ≫ (towerDifferenceNatTrans C).app F = 0 :=
  F.lift_π_app_towerDifference (limit.cone F)

omit [CountableAB4Star C] in
/-- The limit of a tower is the kernel of the product–difference map. -/
private lemma exact_limToTowerProd (F : ℕᵒᵖ ⥤ C) :
    (ShortComplex.mk _ _ (limToTowerProd_comp_towerDifference F)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitKernelForkOfIsLimit (limit.isLimit F))

omit [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C] in
/-- On an injective tower the product–difference map is an epimorphism. -/
private lemma epi_towerDifference_of_injective (I : ℕᵒᵖ ⥤ C) [Injective I] :
    Epi ((towerDifferenceNatTrans C).app I) := by
  have (n : ℕ) : IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) :=
    I.isSplitEpi_map_of_injective _
  have := I.isSplitEpi_towerDifference (fun n ↦ section_ (I.map (homOfLE (Nat.le_succ n)).op))
    fun n ↦ IsSplitEpi.id _
  exact inferInstanceAs (Epi I.towerDifference)

variable [EnoughInjectives C]

/-- **The first derived functor of the limit of a tower is `lim¹`**, the cokernel of the
product–difference map. -/
def rightDerivedOneLimIsoTowerLimOne (F : ℕᵒᵖ ⥤ C) :
    ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).obj F ≅ F.towerLimOne :=
  lim.rightDerivedOneIsoCokernelApp exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) F

/-- The isomorphism `R¹lim F ≅ lim¹ F` is natural in the tower `F`. -/
@[reassoc]
lemma rightDerivedOneLimIsoTowerLimOne_hom_naturality {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G) :
    ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).map f ≫ (rightDerivedOneLimIsoTowerLimOne G).hom =
      (rightDerivedOneLimIsoTowerLimOne F).hom ≫ towerLimOneMap f := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  exact (lim.rightDerivedOneIsoCokernelApp_inv_naturality exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) f).symm

/-- **The derived functors of the limit of a tower vanish in degrees at least two.** -/
theorem isZero_rightDerived_lim_add_two (n : ℕ) (F : ℕᵒᵖ ⥤ C) :
    IsZero (((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived (n + 2)).obj F) :=
  lim.isZero_rightDerived_add_two_of_kernel exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) n F

omit [CountableAB4Star C] in
/-- In a replete abelian category, `R¹lim F = 0` for a tower `F` whose transition maps are
epimorphisms. -/
theorem isZero_rightDerived_one_lim_of_epi [IsReplete C] (F : ℕᵒᵖ ⥤ C)
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).obj F) := by
  have := F.epi_towerDifference hF
  exact (isZero_cokernel_of_epi F.towerDifference).of_iso (rightDerivedOneLimIsoTowerLimOne F)

end CategoryTheory.Functor
