/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.GeneralLinear
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.IwahoriCoset.Polynomial

/-!
# Polynomial representatives of general linear affine flags

The Grassmannian comparison over a coefficient field and the pullback square
`existsUnique_polynomialIwahoriCoset` for forgetting Iwahori level give bijectivity on
actual Iwahori cosets of `GLₙ` for any closed subgroup used as the level at zero,
in particular the upper triangular Borel.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AffineGrassmannian

open TauCeti.HopfAlgebra TauCeti.GeneralLinear

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] (n : ℕ)

/-- The polynomial-to-formal comparison is bijective on actual Iwahori cosets of
`GLₙ` over a coefficient field. The level may be any closed subgroup of `GLₙ`. -/
theorem polynomialIwahoriCosetToIwahoriCoset_app_bijective_generalLinear
    (J : HopfIdeal k (coordinateHopfAlgebra k n)) :
    Function.Bijective ((polynomialIwahoriCosetToIwahoriCoset _ J).app (CommAlgCat.of k K)) := by
  refine ⟨polynomialIwahoriCosetToIwahoriCoset_app_injective _ _ _, fun q ↦ ?_⟩
  exact (mem_range_polynomialIwahoriCosetToIwahoriCoset_app_iff _ _ _ q).mpr
    ((polynomialLoopCosetToLoopCoset_app_bijective_generalLinear (K := K) n).2 _)

end TauCeti.AffineGrassmannian
