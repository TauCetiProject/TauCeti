/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OverMap.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Exact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Homology.DerivedCategory.Mate

/-!
# Derived base change for extension by zero on slice sites

Suppose the four slice sites of a pullback square admit sheafification of abelian groups with
the locally bijective criterion, and their module sheaves admit derived categories. For two left
adjoints to restriction that preserve finite limits, the classical slice isomorphism induces an
isomorphism of derived functors. The direct images need not be exact.

## Main definitions and results

Under the hypotheses above:

* `CategoryTheory.Sheaf.overMapDerivedExtensionByZeroIso`: base change for the derived functors.
* `CategoryTheory.Sheaf.overMapDerivedExtensionByZeroIso_hom`: its forward map is the derived
  square of the classical base change map.
* `CategoryTheory.Sheaf.overMapDerivedExtensionByZeroIso_unit`: its transpose under the derived
  adjunctions is the derived square of restrictions, on each derived object.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Definition/Proposition 19.1,
  pp. 107–108, for the geometric base change formula.
* `CategoryTheory.Sheaf.overMapExtensionByZeroIso_mate` for the classical slice comparison.
* `CategoryTheory.TwoSquare.mateEquiv_mapDerivedCategory` for mates of derived squares.
-/

public noncomputable section

open CategoryTheory Limits Functor SheafOfModules

namespace CategoryTheory.Sheaf

universe u v u₁ v₁ w₁ w₂ w₃ w₄

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {P X Y Z : C}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Z)}
  {L' : SheafOfModules.{v} (R.over P) ⥤ SheafOfModules.{v} (R.over Y)}
  (a : L ⊣ overMap R f) (b : L' ⊣ overMap R snd) (sq : IsPullback fst snd f g)
  [HasSheafify (J.over P) AddCommGrpCat.{v}] [(J.over P).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over X) AddCommGrpCat.{v}] [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Y) AddCommGrpCat.{v}] [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasSheafify (J.over Z) AddCommGrpCat.{v}] [(J.over Z).WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w₁} (SheafOfModules.{v} (R.over P))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{v} (R.over X))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{v} (R.over Y))]
  [HasDerivedCategory.{w₄} (SheafOfModules.{v} (R.over Z))]
  [PreservesFiniteLimits L] [PreservesFiniteLimits L']

/-- Base change for the derived functors of exact extension by zero and restriction. The left
adjoints are additive and preserve finite colimits because they are left adjoints that preserve
finite limits. -/
def overMapDerivedExtensionByZeroIso :
    haveI := a.isLeftAdjoint
    haveI := b.isLeftAdjoint
    haveI := L.additive_of_preserves_binary_products
    haveI := L'.additive_of_preserves_binary_products
    (overMap R fst).mapDerivedCategory ⋙ L'.mapDerivedCategory ≅
      L.mapDerivedCategory ⋙ (overMap R g).mapDerivedCategory :=
  haveI := a.isLeftAdjoint
  haveI := b.isLeftAdjoint
  haveI := L.additive_of_preserves_binary_products
  haveI := L'.additive_of_preserves_binary_products
  mapDerivedCategoryCompIso (overMap R fst) L' ≪≫
    NatIso.mapDerivedCategory (overMapExtensionByZeroIso R a b sq) ≪≫
    (mapDerivedCategoryCompIso L (overMap R g)).symm

/-- Derived base change is the classical isomorphism between the two composition comparisons. -/
theorem overMapDerivedExtensionByZeroIso_def :
    haveI := a.isLeftAdjoint
    haveI := b.isLeftAdjoint
    haveI := L.additive_of_preserves_binary_products
    haveI := L'.additive_of_preserves_binary_products
    overMapDerivedExtensionByZeroIso R a b sq =
      mapDerivedCategoryCompIso (overMap R fst) L' ≪≫
        NatIso.mapDerivedCategory (overMapExtensionByZeroIso R a b sq) ≪≫
        (mapDerivedCategoryCompIso L (overMap R g)).symm :=
  (rfl)

/-- The forward derived base change map is the derived square of the classical map. -/
theorem overMapDerivedExtensionByZeroIso_hom :
    haveI := a.isLeftAdjoint
    haveI := b.isLeftAdjoint
    haveI := L.additive_of_preserves_binary_products
    haveI := L'.additive_of_preserves_binary_products
    (overMapDerivedExtensionByZeroIso R a b sq).hom =
      TwoSquare.mapDerivedCategory (T := overMap R fst) (L := L) (R := L') (S := overMap R g)
        (overMapExtensionByZeroIso R a b sq).hom := by
  simp only [overMapDerivedExtensionByZeroIso, TwoSquare.mapDerivedCategory_def, Iso.trans_hom,
    Iso.symm_hom, NatIso.mapDerivedCategory_hom]

/-- The derived base change map transposes to the derived restriction square
after the unit of the first derived adjunction. -/
theorem overMapDerivedExtensionByZeroIso_unit
    (K : DerivedCategory (SheafOfModules.{v} (R.over X))) :
    haveI := a.isLeftAdjoint
    haveI := b.isLeftAdjoint
    haveI := L.additive_of_preserves_binary_products
    haveI := L'.additive_of_preserves_binary_products
    (overMap R fst).mapDerivedCategory.map (a.mapDerivedCategory.unit.app K) ≫
        (TwoSquare.mapDerivedCategory (T := overMap R f) (L := overMap R g) (R := overMap R fst)
          (S := overMap R snd) (overMapRestrictionSquareIso R sq.w).hom).app
            (L.mapDerivedCategory.obj K) =
      b.mapDerivedCategory.unit.app ((overMap R fst).mapDerivedCategory.obj K) ≫
        (overMap R snd).mapDerivedCategory.map
          ((overMapDerivedExtensionByZeroIso R a b sq).hom.app K) := by
  have := a.isLeftAdjoint
  have := b.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := L'.additive_of_preserves_binary_products
  rw [overMapDerivedExtensionByZeroIso_hom, ← overMapExtensionByZeroIso_mate R a b sq,
    ← TwoSquare.mateEquiv_mapDerivedCategory]
  exact unit_mateEquiv a.mapDerivedCategory b.mapDerivedCategory _ K

end CategoryTheory.Sheaf
