/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Abelian.Tower.MittagLeffler
public import TauCeti.CategoryTheory.Preadditive.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.Injective.FunctorCategory
import TauCeti.CategoryTheory.Abelian.RightDerived.Kernel

/-!
# The right derived functors of the limit of a tower

Let `C` be an abelian category with enough injectives and exact countable products. This file
computes the right derived functors of `lim : (ℕᵒᵖ ⥤ C) ⥤ C`: the first one is `lim¹`, the cokernel
`CategoryTheory.Functor.towerLimOne` of the product–difference map `1 - s` of `∏ₙ Fₙ`, and those of
degree at least two vanish. So the cohomology of the derived limit of a tower lies in degrees `0`
and `1`. (In degree `0` it is `lim` itself, by `CategoryTheory.Functor.rightDerivedZeroIsoSelf`.)

## Main declarations

* `CategoryTheory.Functor.rightDerivedOneLimIsoTowerLimOne`: `R¹lim F ≅ lim¹ F`, natural in `F`
  (`CategoryTheory.Functor.rightDerivedOneLimIsoTowerLimOne_hom_naturality`) and computed through
  lifts by `CategoryTheory.Functor.comp_π_rightDerivedOneLimIsoTowerLimOne_hom`.
* `CategoryTheory.Functor.isZero_rightDerived_add_two_lim`: `Rⁿlim = 0` for `n ≥ 2`.
* `CategoryTheory.Functor.IsMittagLefflerTower.isZero_rightDerived_one_lim`: if `C` is replete,
  `R¹lim F = 0` for a Mittag–Leffler tower `F`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
* B. Bhatt, P. Scholze, *The pro-étale topology for schemes*, Propositions 3.1.10 and 3.1.11.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti

universe v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [HasLimitsOfShape ℕᵒᵖ C]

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

/-- The inclusion of the limit of a tower into the product of its terms is a monomorphism. -/
private instance (F : ℕᵒᵖ ⥤ C) : Mono ((limToTowerProd C).app F) :=
  mono_of_isLimit_fork (isLimitKernelForkOfIsLimit (limit.isLimit F))

/-- The inclusion of the limit composed with the product–difference map is zero. -/
private lemma limToTowerProd_comp_towerDifference (F : ℕᵒᵖ ⥤ C) :
    (limToTowerProd C).app F ≫ (towerDifferenceNatTrans C).app F = 0 :=
  F.lift_π_app_towerDifference (limit.cone F)

/-- The limit of a tower is the kernel of the product–difference map. -/
private lemma exact_limToTowerProd (F : ℕᵒᵖ ⥤ C) :
    (ShortComplex.mk _ _ (limToTowerProd_comp_towerDifference F)).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitKernelForkOfIsLimit (limit.isLimit F))

omit [HasLimitsOfShape ℕᵒᵖ C] in
/-- On an injective tower the product–difference map is an epimorphism. -/
private lemma epi_towerDifference_of_injective (I : ℕᵒᵖ ⥤ C) [Injective I] :
    Epi ((towerDifferenceNatTrans C).app I) := by
  have (n : ℕ) : IsSplitEpi (I.map (homOfLE (Nat.le_succ n)).op) :=
    I.isSplitEpi_map_of_injective _
  have := I.isSplitEpi_towerDifference (fun n ↦ section_ (I.map (homOfLE (Nat.le_succ n)).op))
    fun n ↦ IsSplitEpi.id _
  exact inferInstanceAs (Epi I.towerDifference)

variable [EnoughInjectives C]

section Exact

variable [CountableAB4Star C]

/-- **The first derived functor of the limit of a tower is `lim¹`**, the cokernel of the
product–difference map. The isomorphism is computed through lifts by
`comp_π_rightDerivedOneLimIsoTowerLimOne_hom`. -/
def rightDerivedOneLimIsoTowerLimOne (F : ℕᵒᵖ ⥤ C) :
    ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).obj F ≅ F.towerLimOne :=
  lim.rightDerivedOneIsoCokernelApp exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) F

/-- **The isomorphism `R¹lim F₁ ≅ lim¹ F₁` through lifts.** Let `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` be a short
exact sequence of towers with `F₂` injective, so that `R¹lim F₁` is the cokernel of
`lim F₂ ⟶ lim F₃`. If `x₂` lifts `x₃ : A ⟶ lim F₃` to `∏ₙ F₂ₙ` and `x₁` lifts `(1 - s) ∘ x₂` to
`∏ₙ F₁ₙ`, then the isomorphism sends the class of `x₃` to the class of `x₁` in `lim¹ F₁`. -/
theorem comp_π_rightDerivedOneLimIsoTowerLimOne_hom {S : ShortComplex (ℕᵒᵖ ⥤ C)}
    (hS : S.ShortExact) [Injective S.X₂] {A : C} (x₃ : A ⟶ limit S.X₃)
    (x₂ : A ⟶ ∏ᶜ fun n : ℕ ↦ S.X₂.obj (op n)) (x₁ : A ⟶ ∏ᶜ fun n : ℕ ↦ S.X₁.obj (op n))
    (h₂ : x₂ ≫ Limits.Pi.map (fun n ↦ S.g.app (op n)) =
      x₃ ≫ Pi.lift fun n ↦ limit.π S.X₃ (op n))
    (h₁ : x₁ ≫ Limits.Pi.map (fun n ↦ S.f.app (op n)) = x₂ ≫ S.X₂.towerDifference) :
    x₃ ≫ cokernel.π (lim.map S.g) ≫ (lim.rightDerivedOneIsoCokernel hS).inv ≫
        (rightDerivedOneLimIsoTowerLimOne S.X₁).hom =
      x₁ ≫ cokernel.π S.X₁.towerDifference :=
  lim.comp_π_rightDerivedOneIsoCokernelApp_hom exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) hS x₃ x₂ x₁ h₂ h₁

/-- The isomorphism `R¹lim F ≅ lim¹ F` is natural in the tower `F`. -/
@[reassoc]
lemma rightDerivedOneLimIsoTowerLimOne_hom_naturality {F G : ℕᵒᵖ ⥤ C} (f : F ⟶ G) :
    ((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).map f ≫ (rightDerivedOneLimIsoTowerLimOne G).hom =
      (rightDerivedOneLimIsoTowerLimOne F).hom ≫ towerLimOneMap f := by
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq]
  exact (lim.rightDerivedOneIsoCokernelApp_inv_naturality exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) f).symm

/-- **The derived functors of the limit of a tower vanish in degrees at least two.** -/
theorem isZero_rightDerived_add_two_lim (n : ℕ) (F : ℕᵒᵖ ⥤ C) :
    IsZero (((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived (n + 2)).obj F) :=
  lim.isZero_rightDerived_add_two_of_kernel exact_limToTowerProd
    (fun I _ ↦ epi_towerDifference_of_injective I) n F

end Exact

/-- In a replete abelian category, `R¹lim F = 0` for a Mittag–Leffler tower `F`, for instance for a
tower with epimorphic transitions (`isMittagLefflerTower_of_epi`). -/
theorem IsMittagLefflerTower.isZero_rightDerived_one_lim [IsReplete C] {F : ℕᵒᵖ ⥤ C}
    (hF : F.IsMittagLefflerTower) : IsZero (((lim : (ℕᵒᵖ ⥤ C) ⥤ C).rightDerived 1).obj F) :=
  hF.isZero_towerLimOne.of_iso (rightDerivedOneLimIsoTowerLimOne F)

end CategoryTheory.Functor
