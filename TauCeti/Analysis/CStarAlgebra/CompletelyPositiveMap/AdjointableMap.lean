/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Basic

/-!
# Completely positive maps into `B(H)` as maps into adjointable operators

`CompletelyPositiveMap.compToAdjointableMap` reads the values of a completely positive map into the
bounded operators on a complex Hilbert space `H` as adjointable operators on the Hilbert C⋆-module
`H` over `ℂ`, through `TauCeti.AdjointableMap.starAlgEquivContinuousLinearMapComplex`. It has the
same norm. Results on completely positive maps into adjointable operators, such as the
Kasparov–Stinespring dilation, apply to maps into `B(H)` through it.
-/

public section

noncomputable section

open TauCeti
open scoped CStarAlgebra ComplexOrder WithCStarModule

namespace CompletelyPositiveMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : A →CP (H →L[ℂ] H))

/-- A completely positive map into the bounded operators on a complex Hilbert space `H`, with its
values read as adjointable operators on the Hilbert C⋆-module `H` over `ℂ`. -/
def compToAdjointableMap : A →CP AdjointableMap ℂ H H :=
  (CompletelyPositiveMap.ofClass
    (AdjointableMap.starAlgEquivContinuousLinearMapComplex (H := H)).symm).comp φ

@[simp]
theorem compToAdjointableMap_apply (a : A) (x : H) : φ.compToAdjointableMap a x = φ a x := by
  simp [compToAdjointableMap]

@[simp]
theorem norm_toContinuousLinearMap_compToAdjointableMap :
    ‖φ.compToAdjointableMap.toContinuousLinearMap‖ = ‖φ.toContinuousLinearMap‖ := by
  have h : φ.compToAdjointableMap.toContinuousLinearMap =
      AdjointableMap.equivContinuousLinearMapComplex.symm.toLinearIsometry.toContinuousLinearMap ∘L
        φ.toContinuousLinearMap := by ext a x; simp
  rw [h, LinearIsometry.norm_toContinuousLinearMap_comp]

end CompletelyPositiveMap
