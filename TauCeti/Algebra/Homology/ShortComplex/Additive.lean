/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import TauCeti.Algebra.Homology.ShortComplex.Biproduct

/-!
# Zero objects and binary biproducts of short complexes

Short complexes inherit a zero object and binary biproducts from the underlying category, both
computed componentwise. Together with the preadditive structure of
`Mathlib/Algebra/Homology/ShortComplex/Preadditive`, this makes `ShortComplex C` an additive
category when `C` is one, so that it can carry an exact structure.

## Main results

* `CategoryTheory.ShortComplex.hasZeroObject`: short complexes in a category with a zero object
  have a zero object.
* `CategoryTheory.ShortComplex.hasBinaryBiproducts`: short complexes in a category with binary
  biproducts have binary biproducts.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- Short complexes in a category with a zero object have a zero object: the short complex of
zero objects is terminal, and a terminal object in a category with zero morphisms is a zero
object. -/
instance hasZeroObject [HasZeroObject C] : HasZeroObject (ShortComplex C) :=
  hasZeroObject_of_hasTerminal_object

/-- Short complexes in a category with binary biproducts have binary biproducts, computed
componentwise as the biproduct `TauCeti.shortComplexBiproduct` of the pair. -/
instance hasBinaryBiproducts [HasBinaryBiproducts C] : HasBinaryBiproducts (ShortComplex C) where
  has_binary_biproduct S T := by
    -- Each component family of the pair is the pair of components, which has a biproduct.
    have h (p : ShortComplex C → C) : HasBiproduct fun j ↦ p (pairFunction S T j) := by
      have e : (fun j ↦ p (pairFunction S T j)) = pairFunction (p S) (p T) :=
        funext fun j ↦ by cases j <;> rfl
      rw [e]
      exact HasBiproduct.mk
        ⟨_, (BinaryBicone.toBiconeIsBilimit _).symm (BinaryBiproduct.isBilimit _ _)⟩
    have := h ShortComplex.X₁
    have := h ShortComplex.X₂
    have := h ShortComplex.X₃
    exact HasBinaryBiproduct.mk
      ⟨_, (Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit (pairFunction S T))⟩

end CategoryTheory.ShortComplex
