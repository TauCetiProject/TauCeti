/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Universal homeomorphism of the dual-number projection

The dual-number projection over any scheme is a universal homeomorphism.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TrivSqZeroExt DualNumber

namespace TauCeti.AlgebraicGeometry

universe u

/-- The base change `g : Y ⟶ X` of `Spec R[ε] ⟶ Spec R` is a universal homeomorphism. -/
theorem isUniversalHomeomorphism_of_isPullback_dualNumber
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R[ε]))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R[ε])) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R[ε])))) : IsUniversalHomeomorphism g :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsUniversalHomeomorphism.{u})
    H.flip inferInstance

end TauCeti.AlgebraicGeometry
