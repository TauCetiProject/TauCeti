/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The diagonal action of a monoidal category on a product

If a monoidal category `C` acts on the left on categories `D` and `D'`, then it acts on the
product `D × D'` componentwise, `c ⊙ₗ (d, d') = (c ⊙ₗ d, c ⊙ₗ d')`, with the associator and unitor
isomorphisms taken in each factor. No braiding on `C` is needed. The two projections out of
`D × D'` are left-linear for this action, with identity lineators, and so is the swap
`D × D' ⥤ D' × D` for the diagonal actions on both sides.

## Main definitions

* `CategoryTheory.MonoidalCategory.MonoidalLeftAction.prod`: the diagonal left action of `C` on
  `D × D'`.
* `CategoryTheory.Prod.fst` and `CategoryTheory.Prod.snd` are left-linear for it (instances).
* `CategoryTheory.Prod.swapLeftLinear`: the swap `D × D' ⥤ D' × D` is left-linear (instance),
  as are its lax and oplax parts `CategoryTheory.Prod.swapLaxLeftLinear` and
  `CategoryTheory.Prod.swapOplaxLeftLinear`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.7.1, p. IV.41.
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- The diagonal left action of a monoidal category `C` on a product `D × D'` of categories on
which it acts: `c ⊙ₗ (d, d') = (c ⊙ₗ d, c ⊙ₗ d')`, with structure isomorphisms taken in each
factor. -/
@[simps!]
instance MonoidalLeftAction.prod : MonoidalLeftAction C (D × D') where
  actionObj c d := (c ⊙ₗ d.1, c ⊙ₗ d.2)
  actionHomLeft f d := (f ⊵ₗ d.1, f ⊵ₗ d.2)
  actionHomRight c _ _ f := (c ⊴ₗ f.1, c ⊴ₗ f.2)
  actionHom f g := (f ⊙ₗₘ g.1, f ⊙ₗₘ g.2)
  actionAssocIso c c' d := Iso.prod (αₗ c c' d.1) (αₗ c c' d.2)
  actionUnitIso d := Iso.prod (λₗ d.1) (λₗ d.2)
  actionHom_def f g := Prod.hom_ext (actionHom_def _ _) (actionHom_def _ _)
  actionAssocIso_hom_naturality f g h :=
    Prod.hom_ext (actionAssocIso_hom_naturality _ _ _) (actionAssocIso_hom_naturality _ _ _)
  actionUnitIso_hom_naturality f :=
    Prod.hom_ext (actionUnitIso_hom_naturality _) (actionUnitIso_hom_naturality _)
  whiskerLeft_actionHomLeft c _ _ f d :=
    Prod.hom_ext (whiskerLeft_actionHomLeft _ _ _) (whiskerLeft_actionHomLeft _ _ _)
  whiskerRight_actionHomLeft c f d :=
    Prod.hom_ext (whiskerRight_actionHomLeft _ _ _) (whiskerRight_actionHomLeft _ _ _)
  associator_actionHom c₁ c₂ c₃ d :=
    Prod.hom_ext (associator_actionHom _ _ _ _) (associator_actionHom _ _ _ _)
  leftUnitor_actionHom c d :=
    Prod.hom_ext (leftUnitor_actionHom _ _) (leftUnitor_actionHom _ _)
  rightUnitor_actionHom c d :=
    Prod.hom_ext (rightUnitor_actionHom _ _) (rightUnitor_actionHom _ _)

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Prod

open MonoidalCategory MonoidalLeftAction

variable (C : Type*) [Category* C] [MonoidalCategory C] (D : Type*) [Category* D]
  (D' : Type*) [Category* D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- The first projection `D × D' ⥤ D` is lax left-linear for the diagonal action, with identity
lineators. -/
@[simps]
instance fstLaxLeftLinear : (Prod.fst D D').LaxLeftLinear C where
  μₗ _ _ := 𝟙 _

/-- The first projection `D × D' ⥤ D` is oplax left-linear for the diagonal action, with identity
lineators. -/
@[simps]
instance fstOplaxLeftLinear : (Prod.fst D D').OplaxLeftLinear C where
  δₗ _ _ := 𝟙 _

/-- The first projection `D × D' ⥤ D` is left-linear for the diagonal action. -/
instance fstLeftLinear : (Prod.fst D D').LeftLinear C where
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The second projection `D × D' ⥤ D'` is lax left-linear for the diagonal action, with identity
lineators. -/
@[simps]
instance sndLaxLeftLinear : (Prod.snd D D').LaxLeftLinear C where
  μₗ _ _ := 𝟙 _

/-- The second projection `D × D' ⥤ D'` is oplax left-linear for the diagonal action, with
identity lineators. -/
@[simps]
instance sndOplaxLeftLinear : (Prod.snd D D').OplaxLeftLinear C where
  δₗ _ _ := 𝟙 _

/-- The second projection `D × D' ⥤ D'` is left-linear for the diagonal action. -/
instance sndLeftLinear : (Prod.snd D D').LeftLinear C where
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The swap `D × D' ⥤ D' × D` is lax left-linear for the diagonal actions, with identity
lineators: `c ⊙ₗ (d', d) = (c ⊙ₗ d', c ⊙ₗ d)` is the swap of `c ⊙ₗ (d, d')`. -/
@[simps]
instance swapLaxLeftLinear : (Prod.swap D D').LaxLeftLinear C where
  μₗ _ _ := 𝟙 _

/-- The swap `D × D' ⥤ D' × D` is oplax left-linear for the diagonal actions, with identity
lineators. -/
@[simps]
instance swapOplaxLeftLinear : (Prod.swap D D').OplaxLeftLinear C where
  δₗ _ _ := 𝟙 _

/-- The swap `D × D' ⥤ D' × D` is left-linear for the diagonal actions. -/
instance swapLeftLinear : (Prod.swap D D').LeftLinear C where
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

end CategoryTheory.Prod
