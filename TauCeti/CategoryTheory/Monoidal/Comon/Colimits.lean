/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Opposites
import Mathlib.CategoryTheory.Monoidal.Internal.Limits

/-!
# Colimits of comonoid objects

The forgetful functor from comonoid objects of a monoidal category `C` to `C` creates all colimits:
a colimit in `C` of the underlying objects of a diagram of comonoids has a unique comonoid structure
for which the coprojections are morphisms of comonoids. No compatibility of the tensor product with
colimits is needed, because the comultiplication maps out of the colimit.

Comonoid objects of `C` are the opposite of monoid objects of `Cᵒᵖ`, so this follows from the
creation of limits by the forgetful functor from monoid objects, in
`Mathlib/CategoryTheory/Monoidal/Internal/Limits.lean`. The case of filtered colimits is the one
used in the reconstruction of a coalgebra from its finite pieces.

## Main definitions and results

* `CategoryTheory.Comon.forgetCreatesColimitsOfShape`,
  `CategoryTheory.Comon.forgetCreatesColimitsOfSize`: the forgetful functor creates colimits.
* `CategoryTheory.Limits.Cocone.map_hom_comp_ι_app_hom`: compatibility of the coprojections of a
  cocone of comonoids with the transition morphisms, on underlying objects.
* The instance `HasColimitsOfShape J (Comon C)`, if `C` has colimits of shape `J`.
-/

public section

open CategoryTheory Limits

universe w w' v₁ v₂ u₁ u₂

namespace CategoryTheory.Comon

variable {J : Type u₂} [Category.{v₂} J] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The coprojections of a cocone of comonoids are compatible with the transition morphisms, on
underlying objects. -/
@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.Limits.Cocone.map_hom_comp_ι_app_hom {K : J ⥤ Comon C} (c : Cocone K)
    {i j : J} (u : i ⟶ j) : (K.map u).hom ≫ (c.ι.app j).hom = (c.ι.app i).hom :=
  ((Comon.forget C).mapCocone c).w u

/-- The forgetful functor from comonoids creates colimits of any shape. -/
@[no_expose]
noncomputable instance forgetCreatesColimitsOfShape : CreatesColimitsOfShape J (Comon.forget C) :=
  letI := createsColimitsOfShapeLeftOp J (Mon.forget Cᵒᵖ)
  letI : CreatesColimitsOfShape J (Comon_EquivMon_OpOp C).functor :=
    (Functor.createsColimitsOfIsEquivalence _).CreatesColimitsOfShape
  -- The forgetful functor from comonoids of `C` is the opposite of that from monoids of `Cᵒᵖ`.
  createsColimitsOfShapeOfNatIso (F := (Comon_EquivMon_OpOp C).functor ⋙ (Mon.forget Cᵒᵖ).leftOp)
    (NatIso.ofComponents (fun X => Iso.refl X.X) fun {X Y} f => by
      -- `Comon_EquivMon_OpOp` sends `f` to `f.hom.op`, which `leftOp` turns back into `f.hom`. Its
      -- source and target are then `unop (op X.X)` and `unop (op Y.X)` in the types of the
      -- morphisms, so `simp` cannot cancel the identities of `X.X` and `Y.X`.
      change f.hom ≫ 𝟙 Y.X = 𝟙 X.X ≫ f.hom
      rw [Category.comp_id, Category.id_comp])

/-- The forgetful functor from comonoids creates colimits of any size. -/
noncomputable instance forgetCreatesColimitsOfSize :
    CreatesColimitsOfSize.{w, w'} (Comon.forget C) :=
  ⟨inferInstance⟩

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Comon C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Comon.forget C)

end CategoryTheory.Comon
