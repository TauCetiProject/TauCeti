/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# A split torus is reductive over a ring

The split torus `𝔾_m^n` is a reductive affine group scheme over every commutative base ring
(`TauCeti.SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing`): it is smooth over the
base (`TauCeti.GroupScheme.algebraSmooth_monoidAlgebra`), and its geometric fibers are split tori
over fields (`TauCeti.DiagonalizableGroup.baseChangeCoordinateRingIso`), which are reductive
(`TauCeti.splitTorusCommHopfAlgProperty.reductive`).

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u

/-- **The split torus `𝔾_m^n` is reductive over every commutative ring.** -/
theorem reductiveCommHopfAlgPropertyOver_coordinateRing (R : Type u) [CommRing R] (n : ℕ) :
    reductiveCommHopfAlgPropertyOver R
      (DiagonalizableGroup.coordinateRing R (characterGroup (ULift.{u} (Fin n)))) := by
  rw [reductiveCommHopfAlgPropertyOver_iff]
  have : AddGroup.FG (ULift.{u} (Fin n) →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  refine ⟨GroupScheme.algebraSmooth_monoidAlgebra (ULift.{u} (Fin n) →₀ ℤ) R,
    fun k _ _ _ => ?_⟩
  have hsplit : splitTorusCommHopfAlgProperty k
      (DiagonalizableGroup.coordinateRing k (characterGroup (ULift.{u} (Fin n)))) :=
    (splitTorusCommHopfAlgProperty_iff k _).2 ⟨n, ⟨Iso.refl _⟩⟩
  exact (reductiveCommHopfAlgProperty k).prop_of_iso
    (DiagonalizableGroup.baseChangeCoordinateRingIso R k _).symm hsplit.reductive

end TauCeti.SplitTorus
