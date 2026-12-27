/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Unramified
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Check: the differential of the affine line is not linear

Let `k` be a nonzero commutative ring. The affine line `Spec k[x] ⟶ Spec k` is not formally
unramified, since `Ω[k[x]⁄k]` is free of rank one. So the universal derivation `d : 𝒪 → Ω` of the
affine line is not `𝒪`-linear: `d (x · 1) = dx`, while `x · d 1 = 0`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

universe u

namespace TauCeti.Examples.AffineLineDifferential

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- The affine line over a nonzero ring is not formally unramified. -/
theorem not_formallyUnramified :
    ¬ FormallyUnramified (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap]
  intro h
  exact not_subsingleton k[X] (KaehlerDifferential.polynomialEquiv k).symm.injective.subsingleton

/-- The universal derivation of the affine line over a nonzero ring is not linear over the
structure sheaf. -/
theorem not_forall_d_mul_eq_smul :
    ¬ ∀ (U : (Spec (.of k[X])).Opens) (a b : Γ(Spec (.of k[X]), U)),
      (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).universalDerivation.d (X := op U) (a * b) =
        a • (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))).universalDerivation.d
          (X := op U) b :=
  (Scheme.Hom.universalDerivation_d_mul_eq_smul_iff _).not.mpr (not_formallyUnramified k)

end TauCeti.Examples.AffineLineDifferential
