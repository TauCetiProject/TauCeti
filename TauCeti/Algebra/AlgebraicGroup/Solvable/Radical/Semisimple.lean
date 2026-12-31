/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Connected.Finite
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The solvable radical and semisimplicity

This file connects the solvable-radical construction to the definition of a semisimple
finite-type affine group. Semisimplicity is equivalent to smoothness, geometric connectedness,
and triviality of the solvable radical after base change to an algebraic closure.

## Main declarations

* `semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation`:
  semisimplicity is equivalent to smoothness, geometric connectedness, and triviality of the
  geometric solvable radical.
* `TauCeti.semisimpleCommHopfAlgProperty_of_moduleFinite_solvableRadical_baseChange`: a smooth
  connected group whose geometric solvable radical is finite is semisimple.
* `TauCeti.semisimpleCommHopfAlgProperty.solvableRadicalDefiningIdeal_eq_augmentation`: the
  solvable radical over the ground field of a semisimple group is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), Sections 6.45--6.46 and 21.10.
* A. Borel, *Linear Algebraic Groups*, Section 11.21.

The equivalence follows the formal pattern of
`TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic`, applied to the existing
universal definition of semisimplicity.
-/

public section

namespace TauCeti

universe u

noncomputable section

/-- A finite-type affine group is semisimple exactly when it is smooth and geometrically
connected and its geometric solvable radical is trivial. -/
theorem semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation
    (k : Type u) [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    semisimpleCommHopfAlgProperty k H ↔
      Algebra.Smooth k H ∧
        geometricallyConnectedCommHopfAlgProperty k H.obj ∧
          FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
              (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) =
            HopfIdeal.augmentation (AlgebraicClosure k)
              (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H) := by
  rw [semisimpleCommHopfAlgProperty_iff]
  constructor
  · rintro ⟨hsmooth, hconnected, htrivial⟩
    refine ⟨hsmooth, hconnected, ?_⟩
    rw [FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_augmentation_iff]
    intro I hI
    exact htrivial I hI.isNormal hI.geometricallyConnected hI.smooth hI.geometricallySolvable
  · rintro ⟨hsmooth, hconnected, hradical⟩
    refine ⟨hsmooth, hconnected, ?_⟩
    intro I hnormal hIconnected hIsmooth hIsolvable
    exact (FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_eq_augmentation_iff
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)).mp hradical I
        (HopfIdeal.IsSolvableRadicalCandidate.mk hnormal hIconnected hIsmooth hIsolvable)

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A smooth connected group whose geometric solvable radical is finite is semisimple.** Being
smooth and connected, a finite radical is trivial. -/
theorem semisimpleCommHopfAlgProperty_of_moduleFinite_solvableRadical_baseChange
    (hsmooth : Algebra.Smooth k H) (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (hfinite : Module.Finite (AlgebraicClosure k) (FiniteTypeCommHopfAlgCat.solvableRadical
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H))) :
    semisimpleCommHopfAlgProperty k H := by
  rw [semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation]
  refine ⟨hsmooth, hconn, ?_⟩
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let R := FiniteTypeCommHopfAlgCat.solvableRadical G
  let I := FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal G
  have hR := FiniteTypeCommHopfAlgCat.isSolvableRadicalCandidate_solvableRadicalDefiningIdeal G
  let _ : Algebra.Smooth K R := hR.smooth
  let _ : IsReduced R := isReduced_of_smooth K R
  let _ : ConnectedSpace (PrimeSpectrum R) :=
    hR.geometricallyConnected.connectedSpace
  exact (HopfIdeal.augmentation_quotient_eq_bot_iff I).mp
    HopfIdeal.augmentation_eq_bot_of_moduleFinite

namespace semisimpleCommHopfAlgProperty

open FiniteTypeCommHopfAlgCat

/-- The solvable radical of a semisimple finite-type affine group over its ground field is the
identity subgroup. -/
theorem solvableRadicalDefiningIdeal_eq_augmentation
    (hH : semisimpleCommHopfAlgProperty k H) :
    FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H =
      HopfIdeal.augmentation k H :=
  solvableRadicalDefiningIdeal_eq_augmentation_of_baseChange_eq_augmentation
    ((semisimpleCommHopfAlgProperty_iff_solvableRadicalDefiningIdeal_baseChange_eq_augmentation
      k H).mp hH |>.2.2)

end semisimpleCommHopfAlgProperty

end

end TauCeti
