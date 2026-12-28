/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
import TauCeti.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Derived functors on model categories

Let `C` be a model category and `G : C ⥤ H` a functor which inverts the weak equivalences between
cofibrant objects. By Ken Brown's lemma it is enough that `G` inverts the trivial cofibrations
between cofibrant objects (`CategoryTheory.Functor.cofibrantObject_localizerMorphism_derives`).
Since the inclusion of cofibrant objects is a left derivability structure, `G` has a pointwise left
derived functor (`CategoryTheory.LocalizerMorphism.Derives.hasPointwiseLeftDerivedFunctor`), which
is preserved by postcomposition with any functor
(`CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_comp`). This file adds that the left
derived functors are the pairs `(LG, α)` with `α` invertible on cofibrant objects, and that left
derived functors compose when the first functor preserves cofibrant objects. The dual statements are
about right derived functors and fibrant objects.

## Main results

* `CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_iff_isIso_of_isCofibrant`,
  `CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_iff_isIso_of_isFibrant`:
  recognition of derived functors on cofibrant and on fibrant objects.
* `HomotopicalAlgebra.CofibrantObject.isLeftDerivedFunctor_vComp`,
  `HomotopicalAlgebra.FibrantObject.isRightDerivedFunctor_hComp`: composition of derived functors.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Propositions 2.3.3 and 2.3.6.
* M. Hovey, *Model categories*, Theorem 1.3.7.
-/

public section

open CategoryTheory
open scoped TwoSquare

namespace HomotopicalAlgebra

variable {C C' D H H' H'' : Type*} [Category* C] [ModelCategory C] [Category* C'] [ModelCategory C']
  [Category* D] [Category* H] [Category* H'] [Category* H'']
  {L : C ⥤ H} [L.IsLocalization (weakEquivalences C)]

/-- Let `G` invert the weak equivalences between cofibrant objects. A functor `LG` on the homotopy
category with `α : L ⋙ LG ⟶ G` is a left derived functor of `G` if and only if `α` is invertible on
cofibrant objects. -/
lemma _root_.CategoryTheory.LocalizerMorphism.Derives.isLeftDerivedFunctor_iff_isIso_of_isCofibrant
    {G : C ⥤ H'}
    (hG : (CofibrantObject.localizerMorphism C).Derives G) {LG : H ⥤ H'} (α : L ⋙ LG ⟶ G) :
    LG.IsLeftDerivedFunctor α (weakEquivalences C) ↔
      ∀ (X : C) [IsCofibrant X], IsIso (α.app X) :=
  (hG.isLeftDerivedFunctor_iff_isIso α).trans
    ⟨fun h X _ ↦ h (.mk X), fun h X ↦ h ((CofibrantObject.localizerMorphism C).functor.obj X)⟩

/-- Let `G` invert the weak equivalences between fibrant objects. A functor `RG` on the homotopy
category with `α : G ⟶ L ⋙ RG` is a right derived functor of `G` if and only if `α` is invertible on
fibrant objects. -/
lemma _root_.CategoryTheory.LocalizerMorphism.Derives.isRightDerivedFunctor_iff_isIso_of_isFibrant
    {G : C ⥤ H'}
    (hG : (FibrantObject.localizerMorphism C).Derives G) {RG : H ⥤ H'} (α : G ⟶ L ⋙ RG) :
    RG.IsRightDerivedFunctor α (weakEquivalences C) ↔
      ∀ (X : C) [IsFibrant X], IsIso (α.app X) :=
  (hG.isRightDerivedFunctor_iff_isIso α).trans
    ⟨fun h X _ ↦ h (.mk X), fun h X ↦ h ((FibrantObject.localizerMorphism C).functor.obj X)⟩

variable {L' : C' ⥤ H'} [L'.IsLocalization (weakEquivalences C')] {L'' : D ⥤ H''}

/-- **Composition of left derived functors.** Let `F : C ⥤ C'` preserve cofibrant objects and send
trivial cofibrations between cofibrant objects to weak equivalences. Let `F' : C' ⥤ D` send trivial
cofibrations between cofibrant objects into a class `W` which `L''` inverts. If `(LF, α)` and
`(LF', α')` are left derived functors of `F ⋙ L'` and `F' ⋙ L''`, then `LF ⋙ LF'` is a left derived
functor of `(F ⋙ F') ⋙ L''`, with counit `LF'.map (α.app X) ≫ α'.app (F.obj X)` at `X`. -/
theorem CofibrantObject.isLeftDerivedFunctor_vComp {F : C ⥤ C'} {F' : C' ⥤ D}
    (hF₀ : ∀ (X : C) [IsCofibrant X], IsCofibrant (F.obj X))
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [Cofibration f]
      [WeakEquivalence f], WeakEquivalence (F.map f))
    {W : MorphismProperty D}
    (hF' : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y) [IsCofibrant X] [IsCofibrant Y] [Cofibration f]
      [WeakEquivalence f], W (F'.map f))
    (hL'' : W.IsInvertedBy L'')
    {LF : H ⥤ H'} {LF' : H' ⥤ H''} (α : TwoSquare L F LF L') (α' : TwoSquare L' F' LF' L'')
    [LF.IsLeftDerivedFunctor α (weakEquivalences C)]
    [LF'.IsLeftDerivedFunctor α' (weakEquivalences C')] :
    (LF ⋙ LF').IsLeftDerivedFunctor (α ≫ᵥ α') (weakEquivalences C) :=
  LocalizerMorphism.Derives.isLeftDerivedFunctor_vComp
    (F.cofibrantObject_localizerMorphism_derives_comp
      (fun _ _ f _ _ _ _ ↦ (weakEquivalence_iff _).1 (hF f))
      (Localization.inverts L' (weakEquivalences C')))
    (F'.cofibrantObject_localizerMorphism_derives_comp hF' hL'')
    (fun X ↦
      have := hF₀ ((localizerMorphism C).functor.obj X)
      (localizerMorphism C').functor.obj_mem_essImage (.mk (F.obj _))) α α'

/-- **Composition of right derived functors.** Let `F : C ⥤ C'` preserve fibrant objects and send
trivial fibrations between fibrant objects to weak equivalences. Let `F' : C' ⥤ D` send trivial
fibrations between fibrant objects into a class `W` which `L''` inverts. If `(RF, α)` and
`(RF', α')` are right derived functors of `F ⋙ L'` and `F' ⋙ L''`, then `RF ⋙ RF'` is a right
derived functor of `(F ⋙ F') ⋙ L''`, with unit `α'.app (F.obj X) ≫ RF'.map (α.app X)` at `X`. -/
theorem FibrantObject.isRightDerivedFunctor_hComp {F : C ⥤ C'} {F' : C' ⥤ D}
    (hF₀ : ∀ (X : C) [IsFibrant X], IsFibrant (F.obj X))
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration f]
      [WeakEquivalence f], WeakEquivalence (F.map f))
    {W : MorphismProperty D}
    (hF' : ∀ ⦃X Y : C'⦄ (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] [Fibration f]
      [WeakEquivalence f], W (F'.map f))
    (hL'' : W.IsInvertedBy L'')
    {RF : H ⥤ H'} {RF' : H' ⥤ H''} (α : TwoSquare F L L' RF) (α' : TwoSquare F' L' L'' RF')
    [RF.IsRightDerivedFunctor α (weakEquivalences C)]
    [RF'.IsRightDerivedFunctor α' (weakEquivalences C')] :
    (RF ⋙ RF').IsRightDerivedFunctor (α ≫ₕ α') (weakEquivalences C) :=
  LocalizerMorphism.Derives.isRightDerivedFunctor_hComp
    (F.fibrantObject_localizerMorphism_derives_comp
      (fun _ _ f _ _ _ _ ↦ (weakEquivalence_iff _).1 (hF f))
      (Localization.inverts L' (weakEquivalences C')))
    (F'.fibrantObject_localizerMorphism_derives_comp hF' hL'')
    (fun X ↦
      have := hF₀ ((localizerMorphism C).functor.obj X)
      (localizerMorphism C').functor.obj_mem_essImage (.mk (F.obj _))) α α'

end HomotopicalAlgebra
