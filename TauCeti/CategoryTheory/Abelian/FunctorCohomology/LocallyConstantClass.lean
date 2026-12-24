/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing

/-!
# The class in `H⁰` of a locally constant function

For a ring `R` and an abelian group `Λ`, a locally constant function `g : Spec R → Λ` gives a map
`ℤ[Hom(R, -)|_Test] ⟶ LC_Λ` of functors on test rings, sending the generator of `φ : R ⟶ A` to
the pull-back of `g` along `Spec A → Spec R` (`TauCeti.TestRingCat.locallyConstantFreeHom`), and
so a class in `H⁰_Λ(Hom(R, -))`. For a map `q : Y ⟶ Hom(R, -)` of functors on rings, its
pull-back along `q` is the class `locallyConstantClass Λ q g` in `H⁰_Λ(Y)`. These classes are
natural in `Y` over maps of rings (`cohomologyMap_locallyConstantClass`).

`q` is *acyclic* for `Λ` (`IsAcyclicOver`) if every class in `H⁰_Λ(Y)` is the class of exactly one
locally constant function on `Spec R`, and `Y` has no cohomology in positive degrees. When `R` is a
test ring this holds as soon as `q` is bijective at every test ring
(`isAcyclicOver_of_bijective`), by the additive Yoneda lemma: on test rings `Hom(R, -)` is then
corepresented by `R` (`locallyConstantFreeHom_eq`). The ring `R` need not be a test ring in the
definition, so that acyclicity can be stated for quotients `B / J B` of arbitrary absolutely
integrally closed subrings `B` of a field: `B / J B` is a test ring when `B` is a valuation ring
and `J` a radical ideal of an absolutely integrally closed ring `D`, but need not be one in general.

## Main definitions and results

* `TauCeti.TestRingCat.locallyConstantFreeHom`, `locallyConstantClass`: the class of a locally
  constant function.
* `TauCeti.TestRingCat.cohomologyMap_locallyConstantClass`: naturality.
* `TauCeti.TestRingCat.IsAcyclicOver`, `isAcyclicOver_of_bijective`: acyclic maps.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), file `src/Lib/Cohomology/Etale/FilteredLimits.lean` (`locConstClass`,
`IsAcyclicOver`, `map_locConstClass`, `IsAcyclicOver.of_bijective`). Here the class is defined by
the additive Yoneda lemma on rings, and the vanishing in positive degrees is stated as such
rather than as the surjectivity of the zero map.
-/

public section

noncomputable section

open CategoryTheory Opposite Abelian

universe t w u

namespace TauCeti.TestRingCat

variable (Λ : Type w) [AddCommGroup Λ]

/-- The map `ℤ[Hom(R, -)|_Test] ⟶ LC_Λ` of a locally constant function `g` on `Spec R`: it sends
the generator of `φ : R ⟶ A` to the pull-back of `g` along `Spec A → Spec R`. It is defined by the
additive Yoneda lemma for the corepresentation of `Hom(R, -)` on rings by `R`. -/
def locallyConstantFreeHom (R : CommRingCat.{u}) :
    LocallyConstant (PrimeSpectrum R) Λ →+
      ((CommRingCat.isTestRing.ι ⋙ uliftCoyoneda.{w}.obj (op R)) ⋙ AddCommGrpCat.free ⟶
        locallyConstant Λ) where
  toFun g := Functor.whiskerLeft CommRingCat.isTestRing.ι
    (((Functor.corepresentableByUliftFunctorEquiv.{w}.symm
      (Functor.CorepresentableBy.coyoneda (op R))).freeHomAddEquiv
        (CommRingCat.locallyConstantSpec Λ)).symm g)
  map_zero' := by
    rw [map_zero]
    rfl
  map_add' g g' := by
    rw [map_add]
    rfl

/-- The map of `g` is the whiskering by the inclusion of test rings of the map that the
corepresentation of `Hom(R, -)` by `R` attaches to `g`. -/
theorem locallyConstantFreeHom_apply (R : CommRingCat.{u})
    (g : LocallyConstant (PrimeSpectrum R) Λ) :
    locallyConstantFreeHom Λ R g = Functor.whiskerLeft CommRingCat.isTestRing.ι
      (((Functor.corepresentableByUliftFunctorEquiv.{w}.symm
        (Functor.CorepresentableBy.coyoneda (op R))).freeHomAddEquiv
          (CommRingCat.locallyConstantSpec Λ)).symm g) :=
  (rfl)

/-- The map of a locally constant function `g` on `Spec R` sends the generator of `φ : R ⟶ A` to
the pull-back of `g` along `Spec A → Spec R`. -/
theorem locallyConstantFreeHom_app_freeMk (R : CommRingCat.{u})
    (g : LocallyConstant (PrimeSpectrum R) Λ)
    {A : TestRingCat.{u}} (φ : ULift.{w} (R ⟶ A.obj)) :
    (locallyConstantFreeHom Λ R g).app A (AddCommGrpCat.freeMk φ) =
      (CommRingCat.locallyConstantSpec Λ).map φ.down g :=
  uliftCoyoneda_freeHomAddEquiv_symm_app_freeMk (CommRingCat.locallyConstantSpec Λ) g φ

/-- For a test ring `B`, the map of `g` is the one that the corepresentation of `Hom(B, -)|_Test`
by `B` attaches to `g`. -/
theorem locallyConstantFreeHom_eq (B : TestRingCat.{u})
    (g : LocallyConstant (PrimeSpectrum B.obj) Λ) :
    locallyConstantFreeHom Λ B.obj g =
      ((corepresentableByUliftCoyoneda.{w} B).freeHomAddEquiv (locallyConstant Λ)).symm g := by
  apply ((corepresentableByUliftCoyoneda.{w} B).freeHomAddEquiv _).injective
  rw [AddEquiv.apply_symm_apply, Functor.CorepresentableBy.freeHomAddEquiv_apply,
    corepresentableByUliftCoyoneda_homEquiv, ← AddCommGrpCat.freeMk_eq_of,
    locallyConstantFreeHom_app_freeMk]
  exact congr($(CommRingCat.locallyConstantSpec Λ |>.map_id B.obj) g)

variable [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]

/-- For a map `q : Y ⟶ Hom(R, -)` of functors on rings, the class in `H⁰_Λ(Y)` of a locally
constant function `g` on `Spec R`: the pull-back along `q` of the class of
`locallyConstantFreeHom Λ R g`. -/
def locallyConstantClass {Y : CommRingCat.{u} ⥤ Type (max w u)} {R : CommRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op R)) :
    LocallyConstant (PrimeSpectrum R) Λ →+ cohomology.{t} Λ Y 0 :=
  (cohomologyMap Λ q 0).comp (Ext.addEquiv₀.symm.toAddMonoidHom.comp (locallyConstantFreeHom Λ R))

/-- The class of `g` is the pull-back along `q` of the class of `locallyConstantFreeHom Λ R g`. -/
theorem locallyConstantClass_apply {Y : CommRingCat.{u} ⥤ Type (max w u)} {R : CommRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op R)) (g : LocallyConstant (PrimeSpectrum R) Λ) :
    locallyConstantClass.{t} Λ q g = cohomologyMap Λ q 0 (Ext.mk₀ (locallyConstantFreeHom Λ R g)) :=
  (rfl)

/-- **Naturality of `locallyConstantClass`.** If `e : Y' ⟶ Y` lies over `φ : R ⟶ R'`, then `e`
pulls the class of `g` back to the class of the pull-back of `g` along `Spec R' → Spec R`. -/
theorem cohomologyMap_locallyConstantClass {Y Y' : CommRingCat.{u} ⥤ Type (max w u)}
    {R R' : CommRingCat.{u}} (q : Y ⟶ uliftCoyoneda.{w}.obj (op R))
    (q' : Y' ⟶ uliftCoyoneda.{w}.obj (op R')) (e : Y' ⟶ Y) (φ : R ⟶ R')
    (h : e ≫ q = q' ≫ uliftCoyoneda.{w}.map φ.op) (g : LocallyConstant (PrimeSpectrum R) Λ) :
    cohomologyMap Λ e 0 (locallyConstantClass.{t} Λ q g) =
      locallyConstantClass.{t} Λ q' ((CommRingCat.locallyConstantSpec Λ).map φ g) := by
  rw [locallyConstantClass_apply, locallyConstantClass_apply, ← AddMonoidHom.comp_apply,
    ← cohomologyMap_comp, h, cohomologyMap_comp, AddMonoidHom.comp_apply]
  congr 1
  rw [cohomologyMap_apply, Ext.mk₀_comp_mk₀]
  congr 1
  -- whiskering by `ι` commutes with whiskering by `free` up to the associator, which is the
  -- identity by definition
  have hw : Functor.whiskerRight (Functor.whiskerLeft CommRingCat.isTestRing.ι
      (uliftCoyoneda.{w}.map φ.op)) AddCommGrpCat.free = Functor.whiskerLeft
        CommRingCat.isTestRing.ι (Functor.whiskerRight (uliftCoyoneda.{w}.map φ.op)
          AddCommGrpCat.free) := rfl
  rw [locallyConstantFreeHom_apply, locallyConstantFreeHom_apply, hw,
    ← Functor.whiskerLeft_comp]
  congr 1
  apply ((Functor.corepresentableByUliftFunctorEquiv.{w}.symm
    (Functor.CorepresentableBy.coyoneda (op R'))).freeHomAddEquiv _).injective
  rw [AddEquiv.apply_symm_apply, Functor.CorepresentableBy.freeHomAddEquiv_whiskerRight_comp
    (Functor.corepresentableByUliftFunctorEquiv.{w}.symm
      (Functor.CorepresentableBy.coyoneda (op R)))
    (Functor.corepresentableByUliftFunctorEquiv.{w}.symm
      (Functor.CorepresentableBy.coyoneda (op R'))),
    AddEquiv.apply_symm_apply]
  -- the left side is the map of `homEquiv.symm (Hom(φ, -) (homEquiv (𝟙 R')))`, which is
  -- `φ ≫ 𝟙 R'`, that is `φ`, by the definition of the corepresentation by `ULift.up`
  rfl

/-- A map `q : Y ⟶ Hom(R, -)` is *acyclic* for `Λ` if the classes of the locally constant
functions on `Spec R` are exactly `H⁰_Λ(Y)`, each once, and `Y` has no cohomology in positive
degrees. -/
def IsAcyclicOver {Y : CommRingCat.{u} ⥤ Type (max w u)} {R : CommRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op R)) : Prop :=
  Function.Bijective (locallyConstantClass.{t} Λ q) ∧
    ∀ n, Subsingleton (cohomology.{t} Λ Y (n + 1))

/-- Unfolds `TauCeti.TestRingCat.IsAcyclicOver`. -/
theorem isAcyclicOver_iff {Y : CommRingCat.{u} ⥤ Type (max w u)} {R : CommRingCat.{u}}
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op R)) :
    IsAcyclicOver.{t} Λ q ↔ Function.Bijective (locallyConstantClass.{t} Λ q) ∧
      ∀ n, Subsingleton (cohomology.{t} Λ Y (n + 1)) :=
  Iff.rfl

/-- A map `q : Y ⟶ Hom(B, -)` to the functor of a test ring `B` that is bijective at every test
ring is acyclic. -/
theorem isAcyclicOver_of_bijective {Y : CommRingCat.{u} ⥤ Type (max w u)} (B : TestRingCat.{u})
    (q : Y ⟶ uliftCoyoneda.{w}.obj (op B.obj))
    (hq : ∀ A : TestRingCat.{u}, Function.Bijective (q.app A.obj)) :
    IsAcyclicOver.{t} Λ q := by
  refine ⟨?_, subsingleton_cohomology_of_bijective Λ q hq⟩
  convert bijective_cohomologyMap_mk₀_of_bijective.{t} Λ q hq using 2 with g
  rw [locallyConstantClass_apply, locallyConstantFreeHom_eq]

end TauCeti.TestRingCat


