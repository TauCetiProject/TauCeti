/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.EndoFunctor
public import TauCeti.CategoryTheory.Inserter.Algebra
public import TauCeti.CategoryTheory.Inserter.Equifier
public import TauCeti.CategoryTheory.Inserter.Limits
public import TauCeti.CategoryTheory.Limits.FullSubcategory

/-!
# Limits and colimits of algebras and coalgebras

The forgetful functor from the algebras of an endofunctor creates all limits that exist in the base
category, and so does the one from the algebras of a pointed endofunctor. Dually, the forgetful
functors from the coalgebras of an endofunctor and of a copointed endofunctor create all colimits.
Nothing is assumed about the endofunctor. For a monad and a comonad these are Mathlib's
`Monad.forgetCreatesLimits` and `Comonad.forgetCreatesColimit`.

In the other direction, the forgetful functor from the algebras creates the colimits that the
endofunctor preserves, and the one from the coalgebras creates the limits that it preserves. For a
monad and a comonad the corresponding results in Mathlib are `Monad.forgetCreatesColimit` and
`Comonad.forgetCreatesLimit`.

An algebra is an object of the inserter of the endofunctor and the identity, whose projection
creates limits since the identity preserves them. The unit law of a pointed endofunctor is an
equality of two natural transformations into the projection, so it passes to these limits.

If the endofunctor preserves zero morphisms, its algebras and its coalgebras have a zero object
whenever the base category does. If it is an additive functor on a preadditive category, the same
holds for binary biproducts.

## Main results

* `Endofunctor.Algebra.forgetCreatesLimits`, `PointedEndofunctor.Algebra.forgetCreatesLimits`
* `Endofunctor.Coalgebra.forgetCreatesColimits`,
  `CopointedEndofunctor.Coalgebra.forgetCreatesColimits`
* `Endofunctor.Algebra.forgetCreatesColimit`, `Endofunctor.Coalgebra.forgetCreatesLimit`
* `Endofunctor.Algebra.hasZeroObject`, `Endofunctor.Algebra.hasBinaryBiproducts`,
  `Endofunctor.Coalgebra.hasZeroObject`, `Endofunctor.Coalgebra.hasBinaryBiproducts`

## References

* R. Garner, M. Kędziorek and E. Riehl, *Lifting accessible model structures*, proof of Lemma 2.11.
-/

public section

namespace CategoryTheory

open Limits

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : Type w} [Category.{w'} J]

namespace Endofunctor

/-- The forgetful functor from the algebras of an endofunctor creates the limit of every diagram. -/
noncomputable instance Algebra.forgetCreatesLimit (T : C ⥤ C) (K : J ⥤ Algebra T) :
    CreatesLimit K (forget T) :=
  have : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  createsLimitOfNatIso (eqToIso (toInserter_comp_proj T))

/-- The forgetful functor from the algebras of an endofunctor creates all limits. -/
noncomputable instance Algebra.forgetCreatesLimits (T : C ⥤ C) :
    CreatesLimitsOfSize.{w', w} (forget T) where
  CreatesLimitsOfShape := {}

/-- The forgetful functor from the coalgebras of an endofunctor creates the colimit of every
diagram. -/
noncomputable instance Coalgebra.forgetCreatesColimit (T : C ⥤ C) (K : J ⥤ Coalgebra T) :
    CreatesColimit K (forget T) :=
  have : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  createsColimitOfNatIso (eqToIso (toInserter_comp_proj T))

/-- The forgetful functor from the coalgebras of an endofunctor creates all colimits. -/
noncomputable instance Coalgebra.forgetCreatesColimits (T : C ⥤ C) :
    CreatesColimitsOfSize.{w', w} (forget T) where
  CreatesColimitsOfShape := {}

/-- The forgetful functor from the algebras of an endofunctor `T` creates every colimit that `T`
preserves. -/
noncomputable instance Algebra.forgetCreatesColimit (T : C ⥤ C) (K : J ⥤ Algebra T)
    [h : PreservesColimit (K ⋙ forget T) T] : CreatesColimit K (forget T) :=
  have : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  have : PreservesColimit ((K ⋙ toInserter T) ⋙ Inserter.proj T (𝟭 C)) T := by
    rwa [Functor.assoc, toInserter_comp_proj]
  createsColimitOfNatIso (eqToIso (toInserter_comp_proj T))

/-- The forgetful functor from the coalgebras of an endofunctor `T` creates every limit that `T`
preserves. -/
noncomputable instance Coalgebra.forgetCreatesLimit (T : C ⥤ C) (K : J ⥤ Coalgebra T)
    [h : PreservesLimit (K ⋙ forget T) T] : CreatesLimit K (forget T) :=
  have : (toInserter T).IsEquivalence := (inserterEquivalence T).isEquivalence_functor
  have : PreservesLimit ((K ⋙ toInserter T) ⋙ Inserter.proj (𝟭 C) T) T := by
    rwa [Functor.assoc, toInserter_comp_proj]
  createsLimitOfNatIso (eqToIso (toInserter_comp_proj T))

/-- The forgetful functor from the algebras of an endofunctor `T` creates colimits of every shape
that `T` preserves. -/
noncomputable instance Algebra.forgetCreatesColimitsOfShape (T : C ⥤ C)
    [PreservesColimitsOfShape J T] : CreatesColimitsOfShape J (forget T) where

/-- The forgetful functor from the coalgebras of an endofunctor `T` creates limits of every shape
that `T` preserves. -/
noncomputable instance Coalgebra.forgetCreatesLimitsOfShape (T : C ⥤ C)
    [PreservesLimitsOfShape J T] : CreatesLimitsOfShape J (forget T) where

section ZeroObject

open ZeroObject

variable [HasZeroMorphisms C] [HasZeroObject C] (T : C ⥤ C) [T.PreservesZeroMorphisms]

/-- The algebras of an endofunctor that preserves zero morphisms have a zero object. -/
instance Algebra.hasZeroObject : HasZeroObject (Algebra T) where
  zero := ⟨{ a := 0, str := 0 },
    fun _ ↦ ⟨⟨⟨{ f := 0 }⟩, fun _ ↦ Hom.ext ((isZero_zero C).eq_of_src _ _)⟩⟩,
    fun _ ↦ ⟨⟨⟨{ f := 0 }⟩, fun _ ↦ Hom.ext ((isZero_zero C).eq_of_tgt _ _)⟩⟩⟩

/-- The coalgebras of an endofunctor that preserves zero morphisms have a zero object. -/
instance Coalgebra.hasZeroObject : HasZeroObject (Coalgebra T) where
  zero := ⟨{ V := 0, str := 0 },
    fun _ ↦ ⟨⟨⟨{ f := 0 }⟩, fun _ ↦ Hom.ext ((isZero_zero C).eq_of_src _ _)⟩⟩,
    fun _ ↦ ⟨⟨⟨{ f := 0 }⟩, fun _ ↦ Hom.ext ((isZero_zero C).eq_of_tgt _ _)⟩⟩⟩

end ZeroObject

section Preadditive

variable [Preadditive C] (T : C ⥤ C) [T.Additive]

/-- The algebras of an additive endofunctor have the binary biproducts of the base category. -/
instance Algebra.hasBinaryBiproducts [HasBinaryBiproducts C] : HasBinaryBiproducts (Algebra T) :=
  have : HasBinaryProducts (Algebra T) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget T)
  .of_hasBinaryProducts

/-- The coalgebras of an additive endofunctor have the binary biproducts of the base category. -/
instance Coalgebra.hasBinaryBiproducts [HasBinaryBiproducts C] :
    HasBinaryBiproducts (Coalgebra T) :=
  have : HasBinaryCoproducts (Coalgebra T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget T)
  .of_hasBinaryCoproducts

end Preadditive

end Endofunctor

namespace PointedEndofunctor.Algebra

/-- The forgetful functor from the algebras of a pointed endofunctor creates the limit of every
diagram. -/
noncomputable instance forgetCreatesLimit (R : C ⥤ C) (η : 𝟭 C ⟶ R)
    (K : J ⥤ PointedEndofunctor.Algebra R η) : CreatesLimit K (forget R η) :=
  have : (toUnitEquifier R η).IsEquivalence := (unitEquifierEquivalence R η).isEquivalence_functor
  let _ : CreatesLimit (K ⋙ toUnitEquifier R η) ((unitEquifier R η).ι ⋙ Inserter.proj R (𝟭 C)) :=
    createsLimitFullSubcategoryInclusionComp _ _ fun _ hc hc' ↦
      have := preservesLimit_of_preserves_limit_cone hc hc'
      (unitEquifier_def R η).ge _ (NatTrans.prop_equifier_of_isLimit _ _ hc fun j ↦
        (unitEquifier_def R η).le _ ((K ⋙ toUnitEquifier R η).obj j).property)
  createsLimitOfNatIso (eqToIso (toUnitEquifier_comp_ι_comp_proj R η))

/-- The forgetful functor from the algebras of a pointed endofunctor creates all limits. -/
noncomputable instance forgetCreatesLimits (R : C ⥤ C) (η : 𝟭 C ⟶ R) :
    CreatesLimitsOfSize.{w', w} (forget R η) where
  CreatesLimitsOfShape := {}

end PointedEndofunctor.Algebra

namespace CopointedEndofunctor.Coalgebra

/-- The forgetful functor from the coalgebras of a copointed endofunctor creates the colimit of
every diagram. -/
noncomputable instance forgetCreatesColimit (L : C ⥤ C) (ε : L ⟶ 𝟭 C)
    (K : J ⥤ CopointedEndofunctor.Coalgebra L ε) : CreatesColimit K (forget L ε) :=
  have : (toCounitEquifier L ε).IsEquivalence :=
    (counitEquifierEquivalence L ε).isEquivalence_functor
  let _ : CreatesColimit (K ⋙ toCounitEquifier L ε)
      ((counitEquifier L ε).ι ⋙ Inserter.proj (𝟭 C) L) :=
    createsColimitFullSubcategoryInclusionComp _ _ fun _ hc hc' ↦
      have := preservesColimit_of_preserves_colimit_cocone hc hc'
      (counitEquifier_def L ε).ge _ (NatTrans.prop_equifier_of_isColimit _ _ hc fun j ↦
        (counitEquifier_def L ε).le _ ((K ⋙ toCounitEquifier L ε).obj j).property)
  createsColimitOfNatIso (eqToIso (toCounitEquifier_comp_ι_comp_proj L ε))

/-- The forgetful functor from the coalgebras of a copointed endofunctor creates all colimits. -/
noncomputable instance forgetCreatesColimits (L : C ⥤ C) (ε : L ⟶ 𝟭 C) :
    CreatesColimitsOfSize.{w', w} (forget L ε) where
  CreatesColimitsOfShape := {}

end CopointedEndofunctor.Coalgebra

end CategoryTheory
