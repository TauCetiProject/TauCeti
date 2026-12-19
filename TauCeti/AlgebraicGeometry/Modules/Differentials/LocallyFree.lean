/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine

/-!
# Finite local freeness of smooth relative differentials

For a smooth scheme over an affine base, its sheaf of relative differentials is finite locally
free. On an affine chart the differential sheaf is the sheaf associated with the Kähler
module, which is finite projective for a smooth algebra. The open-cover criterion for finite
local freeness then gives the result on the whole scheme.

This produces the cotangent bundle of a smooth scheme without any Noetherian or field
hypothesis, packaged as the finite locally free sheaf
`FiniteLocallyFreeSheaf.relativeDifferentials`. For a smooth curve, identifying its rank as one
is the further step needed to regard the differential sheaf as the canonical line bundle.

## References

* The Stacks Project, *Morphisms of Schemes*, Lemma 29.34.12 (Tag 02G1).
* R. Hartshorne, *Algebraic Geometry*, Section II.8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

/-- The differential sheaf of the spectrum of a smooth algebra is finite locally free. -/
theorem isFiniteLocallyFree_relativeDifferentials_spec (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of A)) ((Spec (.of A)).relativeDifferentials R) := by
  have h := isFiniteLocallyFree_tilde (R := .of A) (ModuleCat.of A Ω[A⁄R])
  exact (Scheme.Modules.isFiniteLocallyFree (Spec (.of A))).prop_of_iso
    (relativeDifferentialsSpecIso R (.of A)).symm h

variable (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Relative differentials of a scheme smooth over `Spec R` are finite locally free. -/
theorem isFiniteLocallyFree_relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    Scheme.Modules.isFiniteLocallyFree X (X.relativeDifferentials R) :=
  (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (Scheme.relativeDifferentialsOverSpecIso R)
    ((X ↘ Spec (.of R)).isFiniteLocallyFree_relativeDifferentials)

/-- The sheaf of relative differentials of a smooth scheme is locally free. -/
instance isLocallyFree_relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    (X.relativeDifferentials R).IsLocallyFree :=
  (isFiniteLocallyFree_relativeDifferentials R X).1

/-- The sheaf of relative differentials of a scheme smooth over `Spec R`, as a finite locally
free sheaf. -/
def FiniteLocallyFreeSheaf.relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    FiniteLocallyFreeSheaf X :=
  ⟨X.relativeDifferentials R, isFiniteLocallyFree_relativeDifferentials R X⟩

/-- The underlying sheaf of `FiniteLocallyFreeSheaf.relativeDifferentials R X` is `Ω_{X/R}`. -/
@[simp]
lemma FiniteLocallyFreeSheaf.relativeDifferentials_obj [Smooth (X ↘ Spec (.of R))] :
    (FiniteLocallyFreeSheaf.relativeDifferentials R X).obj = X.relativeDifferentials R :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
