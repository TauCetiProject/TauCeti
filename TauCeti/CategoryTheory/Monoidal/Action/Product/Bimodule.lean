/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Bimodule.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions

/-!
# The bimodule action of a product action

A left action of `C × Dᴹᵒᵖ` on `M` restricts to a left action of `C`
(`MonoidalLeftAction.productFirstLeftAction`) and a right action of `D`
(`MonoidalLeftAction.productSecondRightAction`). The two restricted actions commute through
`MonoidalLeftAction.productActionCommute`, and the mixed pentagons and unit triangles of
`Product.Restrictions` make this a bimodule action
(`TauCeti.productBimoduleAction`, with `TauCeti.productBimoduleAction_χ`).

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, AMS Mathematical Surveys
  and Monographs 205 (2015), Definition 7.1.7.

AI assistance: aided by Muse Spark and Codex; Claude also assisted.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- The product coherence yields the left mixed pentagon of the restricted actions. -/
private theorem productBimodule_pentagonLeft (c c' : C) (m : M) (d : D) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    (productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d)).hom.app m ≫
      (αₗ c c' (m ⊙ᵣ d)).hom =
    (αₗ c c' m).hom ⊵ᵣ d ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app (c' ⊙ₗ m) ≫
      c ⊴ₗ (productActionCommute M c' (MonoidalOpposite.mop d)).hom.app m := by
  let := productFirstLeftAction C Dᴹᵒᵖ M
  let := productSecondRightAction C D M
  rw [productFirstLeft_actionAssocIso_hom, productFirstLeft_actionAssocIso_hom]
  -- The restricted whiskerings `c ⊴ₗ -` and `- ⊵ᵣ d` are by construction the maps of the
  -- product action endofunctors. Rewriting them one at a time leaves goals that are not
  -- type-correct at instance transparency, so the whole goal is restated in the endofunctor form
  -- of `productRestricted_mixedPentagonC`.
  change (productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d)).hom.app m ≫
      (productRestrictedCActionTensor C Dᴹᵒᵖ M c c').hom.app
        ((actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).obj m) =
    (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).map
        ((productRestrictedCActionTensor C Dᴹᵒᵖ M c c').hom.app m) ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app
        ((actionLeft M (c', 𝟙_ Dᴹᵒᵖ)).obj m) ≫
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).map
        ((productActionCommute M c' (MonoidalOpposite.mop d)).hom.app m)
  have h := congrArg (fun e ↦ e.hom.app m)
    (productRestricted_mixedPentagonC C D M c c' d)
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] using h

/-- The product coherence yields the right mixed pentagon of the restricted actions. -/
private theorem productBimodule_pentagonRight (c : C) (m : M) (d d' : D) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    (productActionCommute M c (MonoidalOpposite.mop (d ⊗ d'))).hom.app m ≫
      c ⊴ₗ (αᵣ m d d').hom =
    (αᵣ (c ⊙ₗ m) d d').hom ≫
      (productActionCommute M c (MonoidalOpposite.mop d)).hom.app m ⊵ᵣ d' ≫
      (productActionCommute M c (MonoidalOpposite.mop d')).hom.app (m ⊙ᵣ d) := by
  let := productFirstLeftAction C Dᴹᵒᵖ M
  let := productSecondRightAction C D M
  rw [productSecondRight_actionAssocIso_hom, productSecondRight_actionAssocIso_hom]
  -- As in `productBimodule_pentagonLeft`, the goal is restated in the endofunctor form of
  -- `productRestricted_mixedPentagonD`, since the restricted whiskerings are by construction the
  -- maps of the product action endofunctors.
  change (productActionCommute M c (MonoidalOpposite.mop (d ⊗ d'))).hom.app m ≫
      (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).map
        ((productRestrictedDActionTensor C D M d d').hom.app m) =
    (productRestrictedDActionTensor C D M d d').hom.app
        ((actionLeft M (c, 𝟙_ Dᴹᵒᵖ)).obj m) ≫
      (actionLeft M (𝟙_ C, MonoidalOpposite.mop d')).map
        ((productActionCommute M c (MonoidalOpposite.mop d)).hom.app m) ≫
      (productActionCommute M c (MonoidalOpposite.mop d')).hom.app
        ((actionLeft M (𝟙_ C, MonoidalOpposite.mop d)).obj m)
  have h := congrArg (fun e ↦ e.hom.app m)
    (productRestricted_mixedPentagonD C D M c d d')
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] using h

/-- The product unit conjugacy yields the right unit triangle of the restricted actions. -/
private theorem productBimodule_unitRight (c : C) (m : M) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    (productActionCommute M c (𝟙_ Dᴹᵒᵖ)).hom.app m ≫
      c ⊴ₗ (ρᵣ[D] m).hom = (ρᵣ[D] (c ⊙ₗ m)).hom := by
  let := productFirstLeftAction C Dᴹᵒᵖ M
  let := productSecondRightAction C D M
  rw [productSecondRight_actionUnitIso_hom, productSecondRight_actionUnitIso_hom,
    productRestrictedDUnit_eq, actionUnitNatIso_hom_app, actionUnitNatIso_hom_app]
  -- `c ⊴ₗ -` is by definition `(c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ -` (`productFirstLeft_actionLeft_eq`).
  exact productActionCommute_unitRight_hom M c m

/-- The product unit conjugacy yields the left unit triangle of the restricted actions. -/
private theorem productBimodule_unitLeft (m : M) (d : D) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    (productActionCommute M (𝟙_ C) (MonoidalOpposite.mop d)).hom.app m ≫
      (λₗ[C] (m ⊙ᵣ d)).hom = (λₗ[C] m).hom ⊵ᵣ d := by
  let := productFirstLeftAction C Dᴹᵒᵖ M
  let := productSecondRightAction C D M
  rw [productFirstLeft_actionUnitIso_hom, productFirstLeft_actionUnitIso_hom,
    productRestrictedCUnit_eq, actionUnitNatIso_hom_app, actionUnitNatIso_hom_app]
  -- `- ⊵ᵣ d` is by definition `(𝟙_ C, mop d) ⊴ₗ -` (`productSecondRight_actionRight_eq`).
  exact productActionCommute_unitLeft_hom M (MonoidalOpposite.mop d) m

/-- The restrictions of a left action of `C × Dᴹᵒᵖ` form a bimodule action, with middle
associativity constraint `productActionCommute`. -/
@[instance_reducible]
def productBimoduleAction :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    BimoduleAction C D M :=
  letI := productFirstLeftAction C Dᴹᵒᵖ M
  letI := productSecondRightAction C D M
  { χ c m d := (productActionCommute M c (MonoidalOpposite.mop d)).app m
    naturality f h g := by
      rw [productSecondRight_actionHom_eq, productFirstLeft_actionHom_eq,
        productFirstLeft_actionHom_eq, productSecondRight_actionHom_eq]
      exact productActionCommute_naturality M f g.mop h
    pentagonLeft := productBimodule_pentagonLeft C D M
    pentagonRight := productBimodule_pentagonRight C D M
    unitRight := productBimodule_unitRight C D M
    unitLeft := productBimodule_unitLeft C D M }

/-- The middle associativity constraint of `productBimoduleAction` is `productActionCommute`. -/
@[simp]
theorem productBimoduleAction_χ (c : C) (m : M) (d : D) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    letI := productSecondRightAction C D M
    letI := productBimoduleAction C D M
    BimoduleAction.χ c m d = (productActionCommute M c (MonoidalOpposite.mop d)).app m :=
  (rfl)

end TauCeti
