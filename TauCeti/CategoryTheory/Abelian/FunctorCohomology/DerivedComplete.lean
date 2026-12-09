/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.NatEnd
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Ext
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# Derived completeness of the cohomology of functors

Let `R` be a commutative ring. A functor `Φ : C ⥤ ModuleCat R` gives the coefficient functor
`Φ ⋙ forget₂ (ModuleCat R) AddCommGrpCat` with the action `CategoryTheory.Functor.smulEnd Φ` of
`R` by scalar multiplication, so its cohomology groups `Extⁿ(N, Φ)` are `R`-modules
(`TauCeti.Abelian.ExtWithAction`). If every value `Φ(A)` is derived `I`-complete, so is every
`Extⁿ(N, Φ)` (`TauCeti.isDerivedComplete_extWithAction_smulEnd`). Products of functors to abelian
groups are computed objectwise, so they are exact, and the telescope maps of the values of `Φ`
assemble into an isomorphism of the coefficient `∏_ℕ Φ`; derived completeness then passes to `Ext`
by `TauCeti.Abelian.ExtWithAction.isDerivedComplete_of_isIso`.

Together with the adic step
`CategoryTheory.Functor.IsExtComparisonBijective.of_shortExact`, in
`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Adic`, this reduces the bijectivity of
a comparison map with `a`-adically complete coefficients to its bijectivity modulo `a`.

## Main results

* `TauCeti.isDerivedComplete_extWithAction_smulEnd`: cohomology with derived complete
  coefficients is derived complete.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Completion.lean` (declaration
  `New.Variety.IsDerivedComplete.cohomology`); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  statement is adapted from this declaration, for functors to modules over a commutative ring, and
  the proof follows its method.
* [Stacks Project, Tag 091N](https://stacks.math.columbia.edu/tag/091N), for derived
  completeness.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TauCeti TauCeti.Abelian

universe t w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] {R : Type*} [CommRing R]

/-- The endomorphism of `∏_ℕ Φ` with components `πⱼ - πⱼ₊₁ ≫ f` is an isomorphism when the
telescope map of `f` is bijective on every value of `Φ`. -/
private lemma isIso_lift_telescope (Φ : C ⥤ ModuleCat.{w} R) (f : R)
    (h : ∀ A, Function.Bijective (telescope (Φ.obj A) f)) :
    IsIso (Fan.IsLimit.lift (productIsProduct
      fun _ : ℕ ↦ Φ ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})
      fun j ↦ Pi.π _ j - Pi.π _ (j + 1) ≫ (Φ.smulEnd f).asHom) := by
  set G := fun _ : ℕ ↦ Φ ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  set T := Fan.IsLimit.lift (productIsProduct G)
    fun j ↦ Pi.π G j - Pi.π G (j + 1) ≫ (Φ.smulEnd f).asHom
  have hT (j : ℕ) : T ≫ Pi.π G j = Pi.π G j - Pi.π G (j + 1) ≫ (Φ.smulEnd f).asHom :=
    Fan.IsLimit.fac _ _ j
  have (A : C) : IsIso (T.app A) := by
    -- The coordinates of a point of `(∏ G)(A)`, which identify it with `ℕ → Φ(A)`.
    let ev : ToType ((∏ᶜ G).obj A) → (ℕ → Φ.obj A) := fun x j ↦ (Pi.π G j).app A x
    have hev : Function.Bijective ev := by
      have he : ev = Concrete.productEquiv (fun j ↦ (G j).obj A) ∘ (piObjIso G A).hom := by
        ext x j
        simp [ev, ← ConcreteCategory.comp_apply]
      rw [he]
      exact (Concrete.productEquiv _).bijective.comp (ConcreteCategory.bijective_of_isIso _)
    -- Evaluation at `A` of the morphisms `∏ G ⟶ G j`, as an additive map.
    let evA (j : ℕ) : (∏ᶜ G ⟶ G j) →+ ((∏ᶜ G).obj A →+ (G j).obj A) :=
      AddCommGrpCat.homAddEquiv.toAddMonoidHom.comp (NatTrans.appHom A)
    have hsq : ev ∘ T.app A = telescope (Φ.obj A) f ∘ ev := by
      ext x j
      -- The `j`-th coordinate of `T x` is `(T ≫ πⱼ)(x)`, which is additive in `T ≫ πⱼ`.
      change evA j (T ≫ Pi.π G j) x = telescope (Φ.obj A) f (ev x) j
      rw [hT, map_sub, AddMonoidHom.sub_apply, telescope_apply]
      exact congrArg (ev x j - ·) (Φ.smulEnd_asHom_app_apply f A _)
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (Function.Bijective.of_comp_iff' hev _).1 (hsq ▸ (h A).comp hev)
  exact NatIso.isIso_of_isIso_app T

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [EnoughInjectives (C ⥤ AddCommGrpCat.{w})]

/-- **Derived completeness of the cohomology of functors.** If every value of a functor `Φ` to
`R`-modules is derived `I`-complete, then so is every cohomology group `Extⁿ(N, Φ)`. -/
theorem isDerivedComplete_extWithAction_smulEnd {I : Ideal R} {Φ : C ⥤ ModuleCat.{w} R}
    (hΦ : ∀ A, IsDerivedComplete I (Φ.obj A)) (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    IsDerivedComplete I (ExtWithAction Φ.smulEnd N n) :=
  ExtWithAction.isDerivedComplete_of_isIso _ (productIsProduct _)
    (fun f hf ↦ isIso_lift_telescope Φ f fun A ↦ (hΦ A).bijective hf) N n

end TauCeti
