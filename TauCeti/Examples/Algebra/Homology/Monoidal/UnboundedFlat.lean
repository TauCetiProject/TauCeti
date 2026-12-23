/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Algebra.Homology.UnboundedFlat
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
import TauCeti.Algebra.Homology.Monoidal.KFlat.Triangulated
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Derived reduction of the unbounded acyclic complex over ℤ/4

Ordinary tensor gives the residue module in every degree by
`TauCeti.UnboundedFlat.residueTensorHomologyIso`. Derived tensor gives zero.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace TauCeti.UnboundedFlat

/-- The derived tensor of the acyclic free complex with the residue module vanishes. -/
theorem isZero_derivedTensor_residue [HasDerivedCategory (ModuleCat.{0} (ZMod 4))] :
    IsZero (((derivedTensor _).obj (Q.obj complex)).obj ((singleFunctor _ 0).obj residue)) := by
  apply ((derivedTensor _).flip.obj ((singleFunctor _ 0).obj residue)).map_isZero
  rw [isZero_iff_forall_isZero_homologyFunctor_obj]
  exact fun n ↦ (acyclic_complex n).isZero_homology.of_iso
    ((homologyFunctorFactors _ n).app complex)

end TauCeti.UnboundedFlat
