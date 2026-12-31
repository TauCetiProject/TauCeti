/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Unramified
import TauCeti.Examples.AlgebraicGeometry.Morphisms.InfinitesimalLifting

/-!
# Check: the differential of the affine line is not linear

Let `k` be a nonzero commutative ring. The affine line `Spec k[x] ⟶ Spec k` is not formally
unramified (`TauCeti.InfinitesimalLiftingExamples.not_formallyUnramified_affineLine`). So the
universal derivation `d : 𝒪 → Ω` of the affine line is not `𝒪`-linear: `d (x · 1) = dx`, while
`x · d 1 = 0`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

universe u

namespace TauCeti.Examples.AffineLineDifferential

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- The universal derivation of the affine line over a nonzero ring is not linear over the
structure sheaf. -/
theorem not_forall_d_mul_eq_smul :
    ¬ ∀ (U : (Spec (.of k[X])).Opens) (a b : Γ(Spec (.of k[X]), U)),
      (Spec.algebraMap k k[X]).universalDerivation.d (X := op U) (a * b) =
        a • (Spec.algebraMap k k[X]).universalDerivation.d (X := op U) b :=
  (Scheme.Hom.universalDerivation_d_mul_eq_smul_iff _).not.mpr
    (InfinitesimalLiftingExamples.not_formallyUnramified_affineLine k)

end TauCeti.Examples.AffineLineDifferential
