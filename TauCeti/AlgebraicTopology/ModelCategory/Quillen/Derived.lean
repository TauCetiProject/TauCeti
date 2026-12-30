/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.AlgebraicTopology.ModelCategory.BrownLemma
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen.Basic
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# The derived adjunction of a Quillen adjunction

Let `F : C ⥤ D` be a left Quillen functor on a model category `C`. The target `D` only needs classes
of cofibrations and weak equivalences. Ken Brown's lemma shows that, if `L : D ⥤ H` inverts the weak
equivalences of `D`, then `F ⋙ L` inverts the weak equivalences between cofibrant objects. So
`F ⋙ L` has a pointwise left derived functor, and left derived functors of `F ⋙ L` are absolute:
they are preserved by postcomposition with any functor. Dually for right Quillen functors.

For a Quillen adjunction `adj : F ⊣ G` this absoluteness is the hypothesis of Mathlib's
`CategoryTheory.Adjunction.derived`. So any left derived functor `(LF, α)` of `F` is left adjoint to
any right derived functor `(RG, β)` of `G`, by an adjunction whose unit and counit are compatible
with those of `adj` (`CategoryTheory.Adjunction.quillenDerived`).

## Main definitions and results

* `CategoryTheory.Functor.IsLeftQuillen.hasPointwiseLeftDerivedFunctor`,
  `CategoryTheory.Functor.IsRightQuillen.hasPointwiseRightDerivedFunctor`: existence of the derived
  functors.
* `CategoryTheory.Functor.IsLeftQuillen.isLeftDerivedFunctor_comp`,
  `CategoryTheory.Functor.IsRightQuillen.isRightDerivedFunctor_comp`: they are absolute.
* `CategoryTheory.Adjunction.quillenDerived`: the derived adjunction.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 2.3.9.
* M. Hovey, *Model categories*, Lemma 1.3.10.
-/

public section

open HomotopicalAlgebra

namespace CategoryTheory

variable {C D HC HD H E : Type*} [Category* C] [Category* D]
  [Category* HC] [Category* HD] [Category* H] [Category* E]

namespace Functor

namespace IsLeftQuillen

variable [ModelCategory C] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  (F : C ⥤ D) [F.IsLeftQuillen] {L : D ⥤ H}

/-- If `F` is left Quillen and `L` inverts the weak equivalences of its target, then `F ⋙ L` is
derived by the inclusion of cofibrant objects. -/
lemma cofibrantObject_localizerMorphism_derives_comp (hL : (weakEquivalences D).IsInvertedBy L) :
    (CofibrantObject.localizerMorphism C).Derives (F ⋙ L) :=
  F.cofibrantObject_localizerMorphism_derives_comp
    (fun _ _ f _ _ _ _ ↦ mem_weakEquivalences (F.map f)) hL

/-- If `F` is left Quillen and `L` is a localization functor for the weak equivalences of its
target, then `F ⋙ L` has a pointwise left derived functor. -/
instance hasPointwiseLeftDerivedFunctor (L : D ⥤ H) [L.IsLocalization (weakEquivalences D)] :
    (F ⋙ L).HasPointwiseLeftDerivedFunctor (weakEquivalences C) :=
  (cofibrantObject_localizerMorphism_derives_comp F
    (Localization.inverts L _)).hasPointwiseLeftDerivedFunctor

variable {F} in
/-- Let `F` be left Quillen and let `L` invert the weak equivalences of its target. Then left
derived functors of `F ⋙ L` are absolute: if `(LF, α)` is one, then `LF ⋙ K` is a left derived
functor of `(F ⋙ L) ⋙ K` for every functor `K`. -/
lemma isLeftDerivedFunctor_comp (hL : (weakEquivalences D).IsInvertedBy L) {LC : C ⥤ HC}
    [LC.IsLocalization (weakEquivalences C)] {LF : HC ⥤ H} (α : LC ⋙ LF ⟶ F ⋙ L)
    [LF.IsLeftDerivedFunctor α (weakEquivalences C)] (K : H ⥤ E) :
    (LF ⋙ K).IsLeftDerivedFunctor ((associator LC LF K).inv ≫ whiskerRight α K)
      (weakEquivalences C) :=
  (cofibrantObject_localizerMorphism_derives_comp F hL).isLeftDerivedFunctor_comp α K

end IsLeftQuillen

namespace IsRightQuillen

variable [ModelCategory D] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  (G : D ⥤ C) [G.IsRightQuillen] {L : C ⥤ H}

/-- If `G` is right Quillen and `L` inverts the weak equivalences of its target, then `G ⋙ L` is
derived by the inclusion of fibrant objects. -/
lemma fibrantObject_localizerMorphism_derives_comp (hL : (weakEquivalences C).IsInvertedBy L) :
    (FibrantObject.localizerMorphism D).Derives (G ⋙ L) :=
  G.fibrantObject_localizerMorphism_derives_comp
    (fun _ _ f _ _ _ _ ↦ mem_weakEquivalences (G.map f)) hL

/-- If `G` is right Quillen and `L` is a localization functor for the weak equivalences of its
target, then `G ⋙ L` has a pointwise right derived functor. -/
instance hasPointwiseRightDerivedFunctor (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] :
    (G ⋙ L).HasPointwiseRightDerivedFunctor (weakEquivalences D) :=
  (fibrantObject_localizerMorphism_derives_comp G
    (Localization.inverts L _)).hasPointwiseRightDerivedFunctor

variable {G} in
/-- Let `G` be right Quillen and let `L` invert the weak equivalences of its target. Then right
derived functors of `G ⋙ L` are absolute: if `(RG, β)` is one, then `RG ⋙ K` is a right derived
functor of `(G ⋙ L) ⋙ K` for every functor `K`. -/
lemma isRightDerivedFunctor_comp (hL : (weakEquivalences C).IsInvertedBy L) {LD : D ⥤ HD}
    [LD.IsLocalization (weakEquivalences D)] {RG : HD ⥤ H} (β : G ⋙ L ⟶ LD ⋙ RG)
    [RG.IsRightDerivedFunctor β (weakEquivalences D)] (K : H ⥤ E) :
    (RG ⋙ K).IsRightDerivedFunctor (whiskerRight β K ≫ (associator LD RG K).hom)
      (weakEquivalences D) :=
  (fibrantObject_localizerMorphism_derives_comp G hL).isRightDerivedFunctor_comp β K

end IsRightQuillen

end Functor

namespace Adjunction

variable [ModelCategory C] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [adj.IsQuillen]
  {LC : C ⥤ HC} [LC.IsLocalization (weakEquivalences C)]
  {LD : D ⥤ HD} [LD.IsLocalization (weakEquivalences D)]
  {LF : HC ⥤ HD} (α : LC ⋙ LF ⟶ F ⋙ LD) [LF.IsLeftDerivedFunctor α (weakEquivalences C)]
  {RG : HD ⥤ HC} (β : G ⋙ LC ⟶ LD ⋙ RG) [RG.IsRightDerivedFunctor β (weakEquivalences D)]

/-- **The derived adjunction.** For a Quillen adjunction `F ⊣ G`, a left derived functor `LF` of `F`
is left adjoint to a right derived functor `RG` of `G`, on any localizations of the two model
categories at their weak equivalences. -/
noncomputable def quillenDerived : LF ⊣ RG :=
  have : F.IsLeftQuillen := IsQuillen.isLeftQuillen adj
  have : G.IsRightQuillen := adj.isRightQuillen
  have := Functor.IsLeftQuillen.isLeftDerivedFunctor_comp
    (Localization.inverts LD (weakEquivalences D)) α RG
  have := Functor.IsRightQuillen.isRightDerivedFunctor_comp
    (Localization.inverts LC (weakEquivalences C)) β LF
  adj.derived (weakEquivalences C) (weakEquivalences D) α β

/-- The unit of the derived adjunction is compatible with the unit of the Quillen adjunction. -/
@[reassoc (attr := simp)]
lemma quillenDerived_unit_app_map (X : C) :
    (adj.quillenDerived α β).unit.app (LC.obj X) ≫ RG.map (α.app X) =
      LC.map (adj.unit.app X) ≫ β.app (F.obj X) := by
  have : F.IsLeftQuillen := IsQuillen.isLeftQuillen adj
  have := Functor.IsLeftQuillen.isLeftDerivedFunctor_comp
    (Localization.inverts LD (weakEquivalences D)) α RG
  exact adj.derivedη_fac_app (weakEquivalences C) α β X

/-- The counit of the derived adjunction is compatible with the counit of the Quillen
adjunction. -/
@[reassoc (attr := simp)]
lemma map_quillenDerived_counit_app (Y : D) :
    LF.map (β.app Y) ≫ (adj.quillenDerived α β).counit.app (LD.obj Y) =
      α.app (G.obj Y) ≫ LD.map (adj.counit.app Y) := by
  have : G.IsRightQuillen := adj.isRightQuillen
  have := Functor.IsRightQuillen.isRightDerivedFunctor_comp
    (Localization.inverts LC (weakEquivalences C)) β LF
  exact adj.derivedε_fac_app (weakEquivalences D) α β Y

end Adjunction

end CategoryTheory
