/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.DerivedColimit
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Derived principal décalage preserves small coproducts

K-injective resolutions provide coproducts in the unbounded derived category.
Since homology preserves these and module coproducts are exact, the cohomological
criterion for preservation applies directly.
-/

public section

open CategoryTheory Limits

universe w u z

namespace DerivedCategory

variable {R : Type u} [CommRing R] {f : R} [HasDerivedCategory.{w} (ModuleCat.{u} R)]

instance (hf : IsRegular f) (ι : Type z) [Small.{u} ι] :
    PreservesColimitsOfShape (Discrete ι) (principalDecalage hf) := by
  have : PreservesColimitsOfShape (Discrete (Shrink.{u} ι)) (principalDecalage hf) :=
    preservesColimitsOfShape_principalDecalage hf
  exact preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink ι).symm) _

instance (hf : IsRegular f) : (principalDecalage hf).Additive := by
  have : (principalDecalage hf).PreservesZeroMorphisms := by infer_instance
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (principalDecalage hf)
  exact Functor.additive_of_preservesBinaryBiproducts _

end DerivedCategory
