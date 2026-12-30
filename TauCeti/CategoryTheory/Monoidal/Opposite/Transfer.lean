/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Transfer of properties to the monoidal opposite

The monoidal opposite `Cᴹᵒᵖ` is equivalent to `C` as a category, by `MonoidalOpposite.mopEquiv`.
This file records what this equivalence transfers:

* if `F : C ⥤ D` is full or faithful, then so is `F.opMop : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ`;
* if `C` has colimits of shape `J`, then so has `Cᴹᵒᵖ`;
* if the tensor product of `C` preserves colimits of shape `J` in one variable, then the tensor
  product of `Cᴹᵒᵖ` preserves them in the other variable;
* if `X` is finitely presentable in `C`, then `mop X` is finitely presentable in `Cᴹᵒᵖ`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]

namespace Functor

variable {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- The monoidal opposite of a full functor is full. -/
instance full_opMop [F.Full] : F.opMop.Full where
  map_surjective f :=
    let ⟨g, hg⟩ := F.map_surjective f.unmop
    ⟨g.mop, Quiver.Hom.unmop_inj hg⟩

/-- The monoidal opposite of a faithful functor is faithful. -/
instance faithful_opMop [F.Faithful] : F.opMop.Faithful where
  map_injective h := Quiver.Hom.unmop_inj (F.map_injective (Quiver.Hom.mop_inj h))

end Functor

namespace MonoidalOpposite

/-- The monoidal opposite of a finitely presentable object is finitely presentable. -/
instance isFinitelyPresentable_mop (X : C) [IsFinitelyPresentable.{w} X] :
    IsFinitelyPresentable.{w} (mop X) :=
  -- The object `mop X` is the image of `X` under the equivalence `mopEquiv C`.
  inferInstanceAs (IsFinitelyPresentable.{w} ((mopEquiv C).functor.obj X))

variable {J : Type u} [Category.{v} J]

/-- The monoidal opposite has the colimits of the category. -/
instance hasColimitsOfShape [HasColimitsOfShape J C] : HasColimitsOfShape J Cᴹᵒᵖ :=
  Adjunction.hasColimitsOfShape_of_equivalence (mopEquiv C).inverse

variable [MonoidalCategory C] (X : Cᴹᵒᵖ)

/-- Tensoring on the left in `Cᴹᵒᵖ` is tensoring on the right in `C`, so it preserves the same
colimits. -/
instance preservesColimitsOfShape_tensorLeft [PreservesColimitsOfShape J (tensorRight (unmop X))] :
    PreservesColimitsOfShape J (tensorLeft X) :=
  have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  have : (unmopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_inverse
  preservesColimitsOfShape_of_natIso (tensorLeftIso X).symm

/-- Tensoring on the right in `Cᴹᵒᵖ` is tensoring on the left in `C`, so it preserves the same
colimits. -/
instance preservesColimitsOfShape_tensorRight [PreservesColimitsOfShape J (tensorLeft (unmop X))] :
    PreservesColimitsOfShape J (tensorRight X) :=
  have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  have : (unmopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_inverse
  preservesColimitsOfShape_of_natIso (tensorRightIso X).symm

end MonoidalOpposite

end CategoryTheory
