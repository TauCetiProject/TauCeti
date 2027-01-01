/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Homology
public import TauCeti.Algebra.Homology.Ext.Corepresentable

/-!
# The cohomology of the derived functor of a corepresentable functor

Let `G : C ⥤ Ab` be an additive functor on an abelian category with enough injectives, corepresented
by an object `P`. For an object `F` of `C` placed in degree zero, the cohomology of `RG(F)` is
`Extⁿ(P, F)`, naturally in `F` and in `G`. This combines the two identifications of
`Hⁿ(RG(F))` and of `Extⁿ(P, F)` with the classical right derived functor `(RⁿG)(F)`.

## Main declarations

* `CategoryTheory.Functor.rightDerivedFunctorPlusHomologyAddEquivExt`: the isomorphism
  `Hⁿ(RG(F)) ≃+ Extⁿ(P, F)`;
* `CategoryTheory.Functor.rightDerivedFunctorPlusHomologyAddEquivExt_naturality`: naturality in `F`;
* `CategoryTheory.Functor.rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor`: naturality
  in `G`.
-/

public section

open CategoryTheory Limits Abelian DerivedCategory

universe w w₁ w₂ t v u

namespace CategoryTheory.Functor

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} AddCommGrpCat.{t}]
  (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] {P : C}
  (R : (G ⋙ forget AddCommGrpCat).CorepresentableBy P)

/-- **The cohomology of the derived functor of a corepresentable functor is `Ext`**: if the additive
functor `G : C ⥤ Ab` is corepresented by `P`, then `Hⁿ(RG(F)) ≃+ Extⁿ(P, F)` for an object `F`
placed in degree zero. -/
def rightDerivedFunctorPlusHomologyAddEquivExt (F : C) (n : ℕ) :
    (Plus.homologyFunctor AddCommGrpCat.{t} n).obj
        (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj F)) ≃+ Ext.{w} P F n :=
  ((G.rightDerivedFunctorPlusHomologyIso n).app F).addCommGroupIsoToAddEquiv.trans
    (G.extAddEquivRightDerived R F n).symm

/-- `rightDerivedFunctorPlusHomologyAddEquivExt` is the identification of the cohomology of `RG(F)`
with the classical right derived functor, followed by the inverse of `extAddEquivRightDerived`. -/
lemma extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt (F : C) (n : ℕ)
    (x : (Plus.homologyFunctor AddCommGrpCat.{t} n).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj F))) :
    G.extAddEquivRightDerived R F n
        (G.rightDerivedFunctorPlusHomologyAddEquivExt.{w} R F n x) =
      (G.rightDerivedFunctorPlusHomologyIso n).hom.app F x :=
  AddEquiv.apply_symm_apply _ _

/-- `rightDerivedFunctorPlusHomologyAddEquivExt` is natural in the object. -/
theorem rightDerivedFunctorPlusHomologyAddEquivExt_naturality {F F' : C} (φ : F ⟶ F') (n : ℕ)
    (x : (Plus.homologyFunctor AddCommGrpCat.{t} n).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj F))) :
    G.rightDerivedFunctorPlusHomologyAddEquivExt R F' n
        ((Plus.homologyFunctor AddCommGrpCat.{t} n).map
          (G.rightDerivedFunctorPlus.map ((Plus.singleFunctor C 0).map φ)) x) =
      (G.rightDerivedFunctorPlusHomologyAddEquivExt.{w} R F n x).comp (Ext.mk₀ φ) (add_zero n) := by
  apply (G.extAddEquivRightDerived R F' n).injective
  rw [extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt,
    extAddEquivRightDerived_comp_mk₀,
    extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt]
  exact ConcreteCategory.congr_hom ((G.rightDerivedFunctorPlusHomologyIso n).hom.naturality φ) x

/-- `rightDerivedFunctorPlusHomologyAddEquivExt` is natural in the corepresented functor: if
`τ : G ⟶ G'` corresponds to precomposition with `a : P' ⟶ P`, then `Rτ` corresponds to
precomposition with `a` on `Extⁿ`. -/
theorem rightDerivedFunctorPlusHomologyAddEquivExt_naturality_functor {P' : C} (a : P' ⟶ P)
    {G' : C ⥤ AddCommGrpCat.{t}} [G'.Additive]
    (R' : (G' ⋙ forget AddCommGrpCat).CorepresentableBy P') (τ : G ⟶ G')
    (hτ : ∀ {X : C} (f : P ⟶ X), R'.homEquiv (a ≫ f) = τ.app X (R.homEquiv f)) (F : C) (n : ℕ)
    (x : (Plus.homologyFunctor AddCommGrpCat.{t} n).obj
      (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj F))) :
    G'.rightDerivedFunctorPlusHomologyAddEquivExt R' F n
        ((Plus.homologyFunctor AddCommGrpCat.{t} n).map
          ((NatTrans.rightDerivedFunctorPlus τ).app ((Plus.singleFunctor C 0).obj F)) x) =
      (Ext.mk₀ a).comp (G.rightDerivedFunctorPlusHomologyAddEquivExt.{w} R F n x)
        (zero_add n) := by
  apply (G'.extAddEquivRightDerived R' F n).injective
  rw [extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt,
    G.extAddEquivRightDerived_mk₀_comp R a R' τ hτ,
    extAddEquivRightDerived_rightDerivedFunctorPlusHomologyAddEquivExt]
  exact ConcreteCategory.congr_hom
    (rightDerivedFunctorPlusHomologyIso_hom_app_naturality_functor τ n F) x

end

end CategoryTheory.Functor
