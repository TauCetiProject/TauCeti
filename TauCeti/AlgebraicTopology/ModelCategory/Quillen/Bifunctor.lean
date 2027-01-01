/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import TauCeti.AlgebraicTopology.ModelCategory.DerivedFunctor
public import TauCeti.AlgebraicTopology.ModelCategory.Quillen.Basic
import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Product

/-!
# Left Quillen bifunctors

A bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` is *left Quillen* (`CategoryTheory.Functor.IsLeftQuillenBifunctor`)
if it preserves initial objects in each variable and if the pushout-product of a cofibration of `C₁`
and a cofibration of `C₂` is a cofibration, which is a weak equivalence as soon as one of the two
is. Pushout-products are Mathlib's `CategoryTheory.Functor.PushoutObjObj`. The definition only needs
classes of cofibrations and weak equivalences. It does not require `F` to be part of an adjunction
of two variables, as Hovey's Definition 4.2.1 does, nor to preserve colimits other than initial
objects.

The pushout-product of `∅ ⟶ X₁` with `f` is `F(X₁, f)`. So for a cofibrant object `X₁` the functor
`F.obj X₁` is left Quillen, and likewise in the other variable. By Ken Brown's lemma `F`, followed
by a localization functor for the weak equivalences of `C₃`, has a left derived bifunctor if `C₁`
and `C₂` are model categories.

## Main definitions and results

* `CategoryTheory.Functor.IsLeftQuillenBifunctor`: left Quillen bifunctors.
* `CategoryTheory.Functor.IsLeftQuillenBifunctor.isLeftQuillen_obj`,
  `CategoryTheory.Functor.IsLeftQuillenBifunctor.isLeftQuillen_flip_obj`: a left Quillen bifunctor
  with a cofibrant object put in one variable is a left Quillen functor.
* `CategoryTheory.Functor.IsLeftQuillenBifunctor.hasLeftDerivedFunctor₂`: existence of the left
  derived bifunctor.

## References

* M. Hovey, *Model categories*, Definition 4.2.1 and Proposition 4.3.1.
* J. Lurie, *Higher Topos Theory*, Definition A.3.1.1.
-/

public section

open HomotopicalAlgebra

namespace CategoryTheory.Functor

open Limits

variable {C₁ C₂ C₃ H : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* H]

/-- A bifunctor `F : C₁ ⥤ C₂ ⥤ C₃` is left Quillen if it preserves initial objects in each variable
and if the pushout-product of two cofibrations is a cofibration, which is a weak equivalence if one
of the two cofibrations is. The definition only needs classes of cofibrations and weak equivalences,
not model structures. -/
class IsLeftQuillenBifunctor [CategoryWithCofibrations C₁] [CategoryWithWeakEquivalences C₁]
    [CategoryWithCofibrations C₂] [CategoryWithWeakEquivalences C₂]
    [CategoryWithCofibrations C₃] [CategoryWithWeakEquivalences C₃]
    (F : C₁ ⥤ C₂ ⥤ C₃) : Prop where
  /-- Every functor `F.obj X₁` preserves initial objects. -/
  preservesInitial_obj (F) (X₁ : C₁) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.obj X₁)
  /-- Every functor `F.flip.obj X₂` preserves initial objects. -/
  preservesInitial_flip_obj (F) (X₂ : C₂) :
    PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj X₂)
  /-- The pushout-product of two cofibrations is a cofibration. -/
  cofibration_ι {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂}
    (sq : F.PushoutObjObj f₁ f₂) [Cofibration f₁] [Cofibration f₂] : Cofibration sq.ι
  /-- The pushout-product of a trivial cofibration and a cofibration is a weak equivalence. -/
  weakEquivalence_ι_of_left {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂}
    (sq : F.PushoutObjObj f₁ f₂) [Cofibration f₁] [WeakEquivalence f₁] [Cofibration f₂] :
    WeakEquivalence sq.ι
  /-- The pushout-product of a cofibration and a trivial cofibration is a weak equivalence. -/
  weakEquivalence_ι_of_right {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂}
    (sq : F.PushoutObjObj f₁ f₂) [Cofibration f₁] [Cofibration f₂] [WeakEquivalence f₂] :
    WeakEquivalence sq.ι

namespace IsLeftQuillenBifunctor

attribute [instance] preservesInitial_obj preservesInitial_flip_obj cofibration_ι
  weakEquivalence_ι_of_left weakEquivalence_ι_of_right

section

variable [CategoryWithCofibrations C₁] [CategoryWithWeakEquivalences C₁]
  [CategoryWithCofibrations C₂] [CategoryWithWeakEquivalences C₂]
  [CategoryWithCofibrations C₃] [CategoryWithWeakEquivalences C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) [F.IsLeftQuillenBifunctor]

/-- The definition is symmetric in the two variables. -/
instance flip : F.flip.IsLeftQuillenBifunctor where
  preservesInitial_obj := preservesInitial_flip_obj F
  preservesInitial_flip_obj := preservesInitial_obj F
  -- `sq.flip` is a pushout-product for `F.flip.flip`, which is `F` by definition.
  cofibration_ι sq _ _ := cofibration_ι (F := F) sq.flip
  weakEquivalence_ι_of_left sq _ _ _ := weakEquivalence_ι_of_right (F := F) sq.flip
  weakEquivalence_ι_of_right sq _ _ _ := weakEquivalence_ι_of_left (F := F) sq.flip

/-- A left Quillen bifunctor with a cofibrant object put in the first variable is a left Quillen
functor. -/
instance isLeftQuillen_obj [HasInitial C₁] (X₁ : C₁) [IsCofibrant X₁] :
    (F.obj X₁).IsLeftQuillen :=
  -- By the definition of `ofIsInitialLeft`, this pushout-product of `∅ ⟶ X₁` and `f` is the map
  -- `(F.obj X₁).map f`. This is used in `hc` and `hw`.
  let sq {X Y : C₂} (f : X ⟶ Y) :=
    PushoutObjObj.ofIsInitialLeft F (initial.to X₁) f initialIsInitial
  have hc {X Y : C₂} (f : X ⟶ Y) [Cofibration f] : Cofibration ((F.obj X₁).map f) :=
    cofibration_ι (sq f)
  have hw {X Y : C₂} (f : X ⟶ Y) [Cofibration f] [WeakEquivalence f] :
      WeakEquivalence ((F.obj X₁).map f) :=
    weakEquivalence_ι_of_right (sq f)
  { cofibrations_le _ _ f hf :=
      have : Cofibration f := ⟨hf⟩
      (cofibration_iff _).1 (hc f)
    trivialCofibrations_le _ _ f hf :=
      have : Cofibration f := ⟨hf.1⟩
      have : WeakEquivalence f := ⟨hf.2⟩
      ⟨(cofibration_iff _).1 (hc f), (weakEquivalence_iff _).1 (hw f)⟩ }

/-- A left Quillen bifunctor with a cofibrant object put in the second variable is a left Quillen
functor. -/
instance isLeftQuillen_flip_obj [HasInitial C₂] (X₂ : C₂) [IsCofibrant X₂] :
    (F.flip.obj X₂).IsLeftQuillen :=
  isLeftQuillen_obj F.flip X₂

end

variable [ModelCategory C₁] [ModelCategory C₂]
  [CategoryWithCofibrations C₃] [CategoryWithWeakEquivalences C₃]
  (F : C₁ ⥤ C₂ ⥤ C₃) [F.IsLeftQuillenBifunctor]

/-- If `F` is a left Quillen bifunctor and `L` inverts the weak equivalences of its target, then `F`
followed by `L` is derived by the product of the inclusions of cofibrant objects. -/
lemma cofibrantObject_prod_localizerMorphism_derives_comp {L : C₃ ⥤ H}
    (hL : (weakEquivalences C₃).IsInvertedBy L) :
    ((CofibrantObject.localizerMorphism C₁).prod (CofibrantObject.localizerMorphism C₂)).Derives
      (uncurry.obj (F ⋙ (whiskeringRight C₂ C₃ H).obj L)) :=
  F.cofibrantObject_prod_localizerMorphism_derives_comp
    (fun X₁ _ _ _ f _ _ _ _ ↦ mem_weakEquivalences ((F.obj X₁).map f))
    (fun X₂ _ _ _ f _ _ _ _ ↦ mem_weakEquivalences ((F.flip.obj X₂).map f)) hL

/-- If `F` is a left Quillen bifunctor and `L` is a localization functor for the weak equivalences
of its target, then `F` followed by `L` has a left derived bifunctor. -/
instance hasLeftDerivedFunctor₂ (L : C₃ ⥤ H) [L.IsLocalization (weakEquivalences C₃)] :
    (F ⋙ (whiskeringRight C₂ C₃ H).obj L).HasLeftDerivedFunctor₂
      (weakEquivalences C₁) (weakEquivalences C₂) :=
  (cofibrantObject_prod_localizerMorphism_derives_comp F
    (Localization.inverts L _)).hasLeftDerivedFunctor₂

end IsLeftQuillenBifunctor

end CategoryTheory.Functor
