/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gram matrices of positive functionals

The Gram matrix `[f (aᵢ⋆ aⱼ)]` of a positive linear functional `f` on a star-ordered ring is
positive semidefinite (`TauCeti.posSemidef_map_star_mul`): it is the Gram matrix of the vectors
`aᵢ` in the GNS pre-inner-product space `PositiveLinearMap.PreGNS` of `f`.
-/

public section

open scoped ComplexOrder Matrix

namespace TauCeti

variable {A F : Type*} [NonUnitalRing A] [PartialOrder A] [Module ℂ A] [StarRing A]
  [StarOrderedRing A] [SelfAdjointDecompose A] [StarModule ℂ A] [IsScalarTower ℂ A A]
  [FunLike F A ℂ] [LinearMapClass F ℂ A ℂ] [OrderHomClass F A ℂ]

/-- **The Gram matrix of a positive functional is positive semidefinite**:
`[f (aᵢ⋆ aⱼ)]ᵢⱼ ≥ 0`. -/
theorem posSemidef_map_star_mul {ι : Type*} (f : F) (a : ι → A) :
    (Matrix.of fun i j ↦ f (star (a i) * a j)).PosSemidef :=
  Matrix.posSemidef_gram ℂ fun i ↦ (PositiveLinearMap.ofClass f).toPreGNS (a i)

end TauCeti
