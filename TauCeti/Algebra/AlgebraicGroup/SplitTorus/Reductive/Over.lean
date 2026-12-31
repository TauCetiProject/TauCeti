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
import TauCeti.Algebra.Bialgebra.Equiv

/-!
# A split torus is reductive over a ring

The split torus `𝔾_m^n` is a reductive affine group scheme over every commutative base ring
(`TauCeti.SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing`): it is smooth over the
base (`TauCeti.SplitTorus.algebraSmooth_coordinateRing`, from
`TauCeti.GroupScheme.algebraSmooth_monoidAlgebra`), and its geometric fibers are split tori
over fields (`TauCeti.DiagonalizableGroup.baseChangeCoordinateRingIso`), which are reductive
(`TauCeti.splitTorusCommHopfAlgProperty.reductive`).

The trivial group is the split torus of rank zero, so it is reductive
(`TauCeti.reductiveCommHopfAlgPropertyOver_of_surjective_algebraMap`).

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u

/-- The coordinate algebra of the split torus is smooth over every commutative ring. -/
theorem algebraSmooth_coordinateRing (R : Type u) [CommRing R] (σ : Type u) [Finite σ] :
    Algebra.Smooth R (DiagonalizableGroup.coordinateRing R (characterGroup σ)) := by
  have : AddGroup.FG (σ →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  -- By definition, the coordinate algebra of the split torus is the group algebra
  -- `R[Multiplicative (σ →₀ ℤ)]`.
  change Algebra.Smooth R (MonoidAlgebra R (Multiplicative (σ →₀ ℤ)))
  exact GroupScheme.algebraSmooth_monoidAlgebra (σ →₀ ℤ) R

/-- **The split torus `𝔾_m^n` is reductive over every commutative ring.** -/
theorem reductiveCommHopfAlgPropertyOver_coordinateRing (R : Type u) [CommRing R] (n : ℕ) :
    reductiveCommHopfAlgPropertyOver R
      (DiagonalizableGroup.coordinateRing R (characterGroup (ULift.{u} (Fin n)))) := by
  rw [reductiveCommHopfAlgPropertyOver_iff]
  refine ⟨algebraSmooth_coordinateRing R _, fun k _ _ _ => ?_⟩
  have hsplit : splitTorusCommHopfAlgProperty k
      (DiagonalizableGroup.coordinateRing k (characterGroup (ULift.{u} (Fin n)))) :=
    (splitTorusCommHopfAlgProperty_iff k _).2 ⟨n, ⟨Iso.refl _⟩⟩
  exact (reductiveCommHopfAlgProperty k).prop_of_iso
    (DiagonalizableGroup.baseChangeCoordinateRingIso R k _).symm hsplit.reductive

end TauCeti.SplitTorus

namespace TauCeti

universe u

/-- A finite-type affine group scheme whose coordinate ring is the base ring, that is, the trivial
group, is reductive. -/
theorem reductiveCommHopfAlgPropertyOver_of_surjective_algebraMap {R : Type u} [CommRing R]
    {H : FiniteTypeCommHopfAlgCat.{u, u} R} (hH : Function.Surjective (algebraMap R H)) :
    reductiveCommHopfAlgPropertyOver R H :=
  -- The trivial group is the split torus of rank zero.
  (reductiveCommHopfAlgPropertyOver R).prop_of_iso
    (rankZeroSplitTorusIso R ≪≫ ObjectProperty.isoMk _
      (_root_.CommHopfAlgCat.isoMk (Bialgebra.counitBialgEquivOfSurjective hH).symm))
    (SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R 0)

end TauCeti
