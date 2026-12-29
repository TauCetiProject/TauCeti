/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Biproducts
public import TauCeti.Algebra.Category.FiniteHopfModuleCat.RightRigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Subcategory
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Dual
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The category of finite-dimensional type-1 weight modules

Let `U = QuantizedEnvelopingAlgebra D q` over a field `K`, at any parameter `q`. Being a type-1
weight module (`IsTypeOneWeightModule`) is a property of the objects of the category
`FiniteHopfModuleCat K U` of finite-dimensional `U`-modules,
`TauCeti.FiniteHopfModuleCat.isTypeOneWeightModule D q`. It is invariant under isomorphisms, holds
for the trivial module, and is preserved by the coproduct tensor product and by contragredients.
So the full subcategory of finite-dimensional type-1 weight modules is a monoidal category, by
`CategoryTheory.ObjectProperty.fullMonoidalSubcategory`, and a right rigid one, by
`CategoryTheory.ObjectProperty.fullRightRigidSubcategory`, with the tensor products, unit and duals
of finite-dimensional `U`-modules. The zero module and finite products of type-1 weight modules
are type-1 weight modules, so the full subcategory also has a zero object and finite products.

## Main definitions

* `TauCeti.FiniteHopfModuleCat.isTypeOneWeightModule`: the property `IsTypeOneWeightModule` of
  finite-dimensional `U`-modules.

## Main results

* The instances of `CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms`,
  `CategoryTheory.ObjectProperty.ContainsZero`,
  `CategoryTheory.ObjectProperty.IsClosedUnderBinaryProducts`,
  `CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts`,
  `CategoryTheory.ObjectProperty.IsMonoidal` and
  `CategoryTheory.ObjectProperty.IsClosedUnderRightDuals` for this property.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 5.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  {K : Type*} [Field K] (q : K)

/-- The property of a finite-dimensional module over `QuantizedEnvelopingAlgebra D q` of being a
type-1 weight module. -/
abbrev _root_.TauCeti.FiniteHopfModuleCat.isTypeOneWeightModule :
    ObjectProperty (FiniteHopfModuleCat K (QuantizedEnvelopingAlgebra D q)) :=
  fun M => IsTypeOneWeightModule D q M

/-- Being a type-1 weight module is invariant under isomorphisms. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).IsClosedUnderIsomorphisms where
  of_iso e h := (isTypeOneWeightModule_congr (FiniteHopfModuleCat.isoToLinearEquiv e)).mp h

/-- The zero module is a type-1 weight module. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).ContainsZero where
  exists_zero := ⟨FiniteHopfModuleCat.of PUnit, FiniteHopfModuleCat.isZero_of_subsingleton _,
    isTypeOneWeightModule_iff.mpr (Subsingleton.elim _ _)⟩

/-- The product of two type-1 weight modules is a type-1 weight module. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN =>
    (isTypeOneWeightModule_congr
      (FiniteHopfModuleCat.isoToLinearEquiv (FiniteHopfModuleCat.biprodIsoProd M N))).mpr
      (IsTypeOneWeightModule.prod hM hN)

/-- Finite products of type-1 weight modules are type-1 weight modules. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).IsClosedUnderFiniteProducts :=
  have : HasFiniteProducts (FiniteHopfModuleCat K (QuantizedEnvelopingAlgebra D q)) :=
    hasFiniteProducts_of_has_binary_and_terminal
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The trivial module is a type-1 weight module, and so is the tensor product of two of them. So
the finite-dimensional type-1 weight modules form a monoidal category, with the tensor product of
finite-dimensional modules. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).IsMonoidal where
  prop_unit := isTypeOneWeightModule_trivial D q
  prop_tensor _ _ hM hN := hM.tensor hN

/-- The contragredient of a finite-dimensional type-1 weight module is a type-1 weight module. So
the finite-dimensional type-1 weight modules form a right rigid category, with the duals of
finite-dimensional modules. -/
instance : (FiniteHopfModuleCat.isTypeOneWeightModule D q).IsClosedUnderRightDuals where
  -- The right dual of `M` in `FiniteHopfModuleCat` is by definition the module `Dual K U M`.
  prop_rightDual hM := hM.dual_of_finite

end TauCeti.QuantizedEnvelopingAlgebra
