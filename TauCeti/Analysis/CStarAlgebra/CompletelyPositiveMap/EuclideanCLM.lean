/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Completely positive maps into matrices as maps into operators

`CompletelyPositiveMap.compToEuclideanCLM` reads the values of a completely positive map into
`CStarMatrix m m ℂ` as operators on `EuclideanSpace ℂ m`, the form of a completely positive map
into `B(H)` to which Stinespring's theorem applies.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {m : Type*} [Fintype m] [DecidableEq m]

/-- A completely positive map into `M_m(ℂ)`, with its values read as operators on `ℂ^m` through
`CStarMatrix.toEuclideanCLM`. -/
def compToEuclideanCLM (φ : A →CP CStarMatrix m m ℂ) :
    A →CP (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
  (CompletelyPositiveMap.ofClass CStarMatrix.toEuclideanCLM).comp φ

/-- `φ.compToEuclideanCLM a` is the operator of the matrix `φ a`. -/
@[simp]
theorem compToEuclideanCLM_apply (φ : A →CP CStarMatrix m m ℂ) (a : A) :
    φ.compToEuclideanCLM a = CStarMatrix.toEuclideanCLM (φ a) := by
  rw [compToEuclideanCLM, comp_apply, CompletelyPositiveMap.coe_ofClass]

end CompletelyPositiveMap
