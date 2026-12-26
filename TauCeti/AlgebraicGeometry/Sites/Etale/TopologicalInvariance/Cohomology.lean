/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.OverBase
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Bijective

/-!
# Topological invariance of étale cohomology

Let `f : X ⟶ Y` be a surjective morphism of schemes such that base change along `f` is an
equivalence from étale `Y`-schemes to étale `X`-schemes, for instance a thickening, a universal
homeomorphism in characteristic `p`, or the projection `Y_L ⟶ Y` for a purely inseparable field
extension `L / K` and a `K`-scheme `Y`. Then pullback along `f` is an isomorphism on étale
cohomology:

* `AlgebraicGeometry.Scheme.Hom.bijective_pullback_smallEtalePullback`: for every abelian sheaf `F`
  on `Y`, torsion or not, `Hⁿ(Y, F) → Hⁿ(X, f⁻¹ F)` is bijective;
* `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_bijective` and
  `AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMapOver_bijective`: the same for the maps of covers
  along `f`, with coefficients pulled back from a base;
* `AlgebraicGeometry.Scheme.Hom.bijective_mapExtLinearMap_smallEtalePullback`: for a commutative
  ring `Λ` and étale sheaves of `Λ`-modules `M` and `N` on `Y`, the `Λ`-linear map
  `Extⁿ(M, N) → Extⁿ(f⁻¹ M, f⁻¹ N)` is bijective; for the constant sheaf `M = Λ`, whose inverse
  image is the constant sheaf `Λ`, this is
  `AlgebraicGeometry.Scheme.Hom.bijective_mapExtLinearMap_smallEtalePullback_constantSheaf`,
  `Extⁿ(Λ, N) ≃ Extⁿ(Λ, f⁻¹ N)`;
* `AlgebraicGeometry.Scheme.Hom.isEquivalence_mapDerivedCategory_smallEtalePullback`: for every ring
  `Λ`, the inverse image `D(Y, Λ) ⥤ D(X, Λ)` of unbounded derived categories is an equivalence.

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe w w' u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

noncomputable section

section Abelian

/-- **Topological invariance of étale cohomology.** Let `f : X ⟶ Y` be a surjective morphism along
which base change is an equivalence of étale schemes. For every abelian sheaf `F` on the small étale
site of `Y`, the pullback `Hⁿ(Y, F) → Hⁿ(X, f⁻¹ F)` is bijective. -/
theorem bijective_pullback_smallEtalePullback {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    [f.smallEtaleBaseChange.IsEquivalence]
    [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
    [HasExt.{w'} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (Sheaf.H.pullback (f.smallEtalePullback AddCommGrpCat.{u})
      (f.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
        (AddCommGrpCat.of (ULift ℤ))).inv F n) :=
  Sheaf.H.pullback_bijective _ _ F n

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

/-- For a square `h ≫ p = p' ≫ g` in which `h` is surjective and base change along `h` is an
equivalence of étale schemes, the map of covers `Hⁿ(Y, p⁻¹ F) → Hⁿ(Y', p'⁻¹ g⁻¹ F)` is
bijective. -/
theorem smallEtaleCoverMap_bijective (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y) [Surjective h]
    [h.smallEtaleBaseChange.IsEquivalence] (w : h ≫ p = p' ≫ g)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (smallEtaleCoverMap p p' g h w F n) := by
  rw [smallEtaleCoverMap_eq_coverMap]
  exact Sheaf.H.coverMap_bijective ..

/-- For a surjective morphism `h : Y' ⟶ Y` over `X` along which base change is an equivalence of
étale schemes, the pullback `Hⁿ(Y, p⁻¹ F) → Hⁿ(Y', p'⁻¹ F)` is bijective. -/
theorem smallEtaleCoverMapOver_bijective (p' : Y' ⟶ X) (h : Y' ⟶ Y) [Surjective h]
    [h.smallEtaleBaseChange.IsEquivalence] (w : h ≫ p = p')
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (smallEtaleCoverMapOver p p' h w F n) := by
  have hmap := Sheaf.H.map_bijective_of_isIso ((p'.smallEtalePullback AddCommGrpCat.{u}).map
    ((smallEtalePullbackId X AddCommGrpCat.{u}).hom.app F)) n
  have hcov := smallEtaleCoverMap_bijective p p' (𝟙 X) h (w.trans (Category.comp_id p').symm) F n
  have heq : ⇑(smallEtaleCoverMapOver p p' h w F n) = _ :=
    funext fun x ↦ smallEtaleCoverMapOver_apply p p' h w F x
  exact heq ▸ hmap.comp hcov

end Abelian

section Module

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

section Linear

variable (Λ : Type u) [CommRing Λ]

/-- Inverse image of étale sheaves of `Λ`-modules is a `Λ`-linear functor. -/
instance linear_smallEtalePullback : (f.smallEtalePullback (ModuleCat.{u} Λ)).Linear Λ :=
  have : (f.smallEtalePushforward (ModuleCat.{u} Λ)).Linear Λ := { map_smul _ _ := rfl }
  (f.smallEtaleAdjunction (ModuleCat.{u} Λ)).left_adjoint_linear Λ

variable [Surjective f] [f.smallEtaleBaseChange.IsEquivalence]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasExt.{w'} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

variable {Λ} in
/-- **Topological invariance of `Ext` groups of étale sheaves of modules.** Let `f : X ⟶ Y` be a
surjective morphism along which base change is an equivalence of étale schemes. For étale sheaves of
`Λ`-modules `M` and `N` on `Y`, inverse image is a `Λ`-linear bijection
`Extⁿ(M, N) → Extⁿ(f⁻¹ M, f⁻¹ N)`. -/
theorem bijective_mapExtLinearMap_smallEtalePullback
    (M N : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) (n : ℕ) :
    Function.Bijective ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapExtLinearMap Λ M N n) := by
  have : (f.smallEtalePullback (ModuleCat.{u} Λ)).asEquivalence.functor.Additive :=
    inferInstanceAs (f.smallEtalePullback (ModuleCat.{u} Λ)).Additive
  exact (f.smallEtalePullback (ModuleCat.{u} Λ)).asEquivalence.mapExtAddHom_bijective M N n

/-- **Topological invariance of étale cohomology with `Λ`-module coefficients**, for cohomology
computed in sheaves of `Λ`-modules. Let `f : X ⟶ Y` be a surjective morphism along which base change
is an equivalence of étale schemes. For an étale sheaf of `Λ`-modules `N` on `Y`, the `Λ`-linear map
`Extⁿ(Λ, N) → Extⁿ(Λ, f⁻¹ N)` given by inverse image and the identification `Λ ≅ f⁻¹ Λ` of constant
sheaves is bijective. -/
theorem bijective_mapExtLinearMap_smallEtalePullback_constantSheaf
    (N : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) (n : ℕ) :
    Function.Bijective
      ((Ext.bilinearCompOfLinear Λ _ _ _ 0 n n (zero_add n)
          (Ext.mk₀ (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (.of Λ Λ)).inv)).comp
        ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapExtLinearMap Λ
          ((constantSheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)).obj (.of Λ Λ)) N n)) := by
  rw [LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ (f.bijective_mapExtLinearMap_smallEtalePullback _ N n)
  exact (isExtEquivFor_of_isIso
    (f.smallEtalePullbackConstantSheafIso (ModuleCat.{u} Λ) (.of Λ Λ)).inv).bijective n

end Linear

variable (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w'} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- **Topological invariance of the derived category.** Let `f : X ⟶ Y` be a surjective morphism
along which base change is an equivalence of étale schemes. Then inverse image is an equivalence
`D(Y, Λ) ⥤ D(X, Λ)` of the unbounded derived categories of étale sheaves of `Λ`-modules. -/
instance isEquivalence_mapDerivedCategory_smallEtalePullback [Surjective f]
    [f.smallEtaleBaseChange.IsEquivalence] :
    (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.IsEquivalence :=
  have : (f.smallEtalePullback (ModuleCat.{u} Λ)).asEquivalence.functor.Additive :=
    inferInstanceAs (f.smallEtalePullback (ModuleCat.{u} Λ)).Additive
  (f.smallEtalePullback (ModuleCat.{u} Λ)).asEquivalence.mapDerivedCategory.isEquivalence_functor

end Module

end

end AlgebraicGeometry.Scheme.Hom
