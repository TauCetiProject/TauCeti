/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Localization.Preadditive

/-!
# Localization of preadditive categories

Let `L : C ⥤ D` be a localization functor. Natural transformations between functors on `C` which
lift to `D` induce natural transformations between the lifts
(`CategoryTheory.Localization.liftNatTrans`). This file shows that composites which vanish, and
sequences which are exact, at every object of `C` remain so at every object of `D`.

If `C` is preadditive with finite products and the class of morphisms is stable under finite
products, then `L` is additive for every preadditive structure on `D`, since it preserves finite
products.

## Main results

* `CategoryTheory.Localization.additive_of_isStableUnderFiniteProducts`: a localization functor at a
  class of morphisms stable under finite products is additive.
* `CategoryTheory.Localization.liftNatTrans_app_comp_liftNatTrans_app_eq_zero`: if a composite
  `F₁ ⟶ F₂ ⟶ F₃` of transformations between functors on `C` is zero at every object of `C`, the
  composite it induces between functors on `D` is zero at every object of `D`.
* `CategoryTheory.Localization.exact_liftNatTrans_app`: if a sequence `F₁ ⟶ F₂ ⟶ F₃` of functors on
  `C` is exact at every object of `C`, the sequence it induces between functors on `D` is exact at
  every object of `D`.
-/

public section

namespace CategoryTheory.Localization

open Limits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasZeroMorphisms E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {F₁ F₂ F₃ : C ⥤ E} (F₁' F₂' F₃' : D ⥤ E)
  [Lifting L W F₁ F₁'] [Lifting L W F₂ F₂'] [Lifting L W F₃ F₃'] (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)

/-- The natural transformations induced on a localized category compose to zero if the original
ones do. -/
lemma liftNatTrans_app_comp_liftNatTrans_app_eq_zero (w : ∀ X, α.app X ≫ β.app X = 0) (Y : D) :
    (liftNatTrans L W F₁ F₂ F₁' F₂' α).app Y ≫ (liftNatTrans L W F₂ F₃ F₂' F₃' β).app Y = 0 := by
  have h : α ≫ β = 0 := by ext X; exact w X
  rw [← NatTrans.comp_app, comp_liftNatTrans, h, liftNatTrans_zero, zero_app]

/-- A sequence `F₁ ⟶ F₂ ⟶ F₃` of functors inverting `W` that is exact at every object induces a
sequence of functors on the localized category that is exact at every object. -/
lemma exact_liftNatTrans_app (w : ∀ X, α.app X ≫ β.app X = 0)
    (h : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact) (Y : D) :
    (ShortComplex.mk _ _
      (liftNatTrans_app_comp_liftNatTrans_app_eq_zero L W F₁' F₂' F₃' α β w Y)).Exact := by
  have := essSurj L W
  let S (Y : D) : ShortComplex E := ShortComplex.mk _ _
    (liftNatTrans_app_comp_liftNatTrans_app_eq_zero L W F₁' F₂' F₃' α β w Y)
  let e : S (L.obj (L.objPreimage Y)) ≅ S Y :=
    ShortComplex.isoMk (F₁'.mapIso (L.objObjPreimageIso Y)) (F₂'.mapIso (L.objObjPreimageIso Y))
      (F₃'.mapIso (L.objObjPreimageIso Y)) (by simp [S]) (by simp [S])
  let e' : S (L.obj (L.objPreimage Y)) ≅ ShortComplex.mk _ _ (w (L.objPreimage Y)) :=
    ShortComplex.isoMk ((Lifting.iso L W F₁ F₁').app _) ((Lifting.iso L W F₂ F₂').app _)
      ((Lifting.iso L W F₃ F₃').app _) (by simp [S]) (by simp [S])
  exact ShortComplex.exact_of_iso (e'.symm ≪≫ e) (h _)

include W in
/-- Let `L : C ⥤ D` be a localization functor at a class of morphisms stable under finite products.
If `C` is preadditive with finite products, then `L` is additive for every preadditive structure on
`D`. -/
theorem additive_of_isStableUnderFiniteProducts [Preadditive C] [Preadditive D]
    [HasFiniteProducts C] [W.ContainsIdentities] [W.IsStableUnderFiniteProducts] : L.Additive := by
  have := hasFiniteProducts L W
  have := preservesFiniteProducts L W
  have := hasZeroObject_of_hasTerminal_object (C := C)
  have := hasZeroObject_of_hasTerminal_object (C := D)
  exact L.additive_of_preserves_binary_products

end CategoryTheory.Localization
