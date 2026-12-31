/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.Spectrum.Prime.Polynomial

/-!
# Geometry of the unit group

Inverting the generic norm in the polynomial algebra preserves standard smoothness and
the relative dimension. Over an irreducible base the open is also irreducible, even
when the base is nonreduced. Over a field its Krull dimension equals the dimension of
the algebra. The principal-open presentation commutes with arbitrary scalar extension.
Irreducibility depends on the new base, and the absolute dimension formula applies
over fields. The last section states the consequences for the representing Hopf algebra
`TauCeti.UnitGroup.coordinateHopfAlgebra`, which does not involve a basis: it is smooth, it is
irreducible over an irreducible base, and over a field it is geometrically connected and its
dimension is that of the algebra.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.UnitGroup

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Finite ι]
    (b : Module.Basis ι R A)

/-- The principal open is standard smooth of relative dimension the size of the basis. -/
theorem isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (CoordinateRing b) := by
  let := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R ι
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial ι R) (CoordinateRing b) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away b.normForm
  simpa only [zero_add] using Algebra.IsStandardSmoothOfRelativeDimension.trans
    (Nat.card ι) 0 R (MvPolynomial ι R) (CoordinateRing b)

/-- The unit group is smooth over its base. -/
theorem smooth : Algebra.Smooth R (CoordinateRing b) := by
  have := isStandardSmoothOfRelativeDimension b
  have : Algebra.IsStandardSmooth R (CoordinateRing b) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (Nat.card ι)
  infer_instance

/-- The coordinate ring is a domain exactly when the base is a domain. -/
theorem isDomain_iff : IsDomain (CoordinateRing b) ↔ IsDomain R :=
  b.normForm.isDomain_localizationAway_iff ((b.affinePointsEquiv R).symm 1) (by simp)

/-- Irreducibility of the unit group is equivalent to irreducibility of the base.
This also covers nonreduced bases. -/
theorem irreducibleSpace_iff :
    IrreducibleSpace (PrimeSpectrum (CoordinateRing b)) ↔ IrreducibleSpace (PrimeSpectrum R) :=
  b.normForm.irreducibleSpace_localizationAway_iff ((b.affinePointsEquiv R).symm 1) (by simp)

/-- Over a field the Krull dimension of the unit group is the dimension of the algebra. -/
theorem ringKrullDim_eq {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (e : Module.Basis ι K B) : ringKrullDim (CoordinateRing e) = Module.finrank K B := by
  rw [ringKrullDim_localization_away K e.normForm_ne_zero,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Module.finrank_eq_nat_card_basis e]

variable (S : Type*) [CommRing S] [Algebra R S]

/-- After arbitrary base change the unit group remains irreducible exactly when the new
base is irreducible. In particular it is geometrically connected over any field. -/
theorem irreducibleSpace_baseChange_iff :
    IrreducibleSpace (PrimeSpectrum (S ⊗[R] CoordinateRing b)) ↔
      IrreducibleSpace (PrimeSpectrum S) :=
  (PrimeSpectrum.homeomorphOfRingEquiv (baseChangeEquiv b S).toRingEquiv).irreducibleSpace_iff.trans
    (irreducibleSpace_iff (Algebra.TensorProduct.basis S b))

section Hopf

universe u

variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] [Module.Free R A]

/-- The affine group scheme of units of a finite free algebra is smooth. -/
instance smooth_coordinateHopfAlgebra : Algebra.Smooth R (coordinateHopfAlgebra R A) :=
  let b := Module.Free.chooseBasis R A
  have := smooth b
  .of_equiv (coordinateHopfAlgebraAlgEquiv b).symm

/-- After arbitrary base change the affine group scheme of units of a finite free algebra is
irreducible exactly when the new base is irreducible. In particular its geometric fibres are
irreducible. -/
theorem irreducibleSpace_coordinateHopfAlgebra_baseChange_iff (S : Type*) [CommRing S]
    [Algebra R S] : IrreducibleSpace (PrimeSpectrum (S ⊗[R] coordinateHopfAlgebra R A)) ↔
      IrreducibleSpace (PrimeSpectrum S) :=
  let b := Module.Free.chooseBasis R A
  (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.congr (.refl (R := S) (A₁ := S))
    (coordinateHopfAlgebraAlgEquiv b)).toRingEquiv).irreducibleSpace_iff.trans
      (irreducibleSpace_baseChange_iff b S)

variable (K B : Type u) [Field K] [Ring B] [Algebra K B] [Module.Finite K B]

/-- The affine group of units of a finite-dimensional algebra over a field is geometrically
connected. -/
theorem geometricallyConnected_coordinateHopfAlgebra :
    geometricallyConnectedCommHopfAlgProperty K (coordinateHopfAlgebra K B) := by
  rw [geometricallyConnectedCommHopfAlgProperty_iff]
  intro F _ _
  have := (irreducibleSpace_coordinateHopfAlgebra_baseChange_iff K B F).2 inferInstance
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm K _ F).toRingEquiv).connectedSpace_iff.2 inferInstance

/-- The affine group of units of a finite-dimensional algebra over a field has the dimension of the
algebra. -/
theorem ringKrullDim_coordinateHopfAlgebra :
    ringKrullDim (coordinateHopfAlgebra K B) = Module.finrank K B :=
  (ringKrullDim_eq_of_ringEquiv
    (coordinateHopfAlgebraAlgEquiv (Module.Free.chooseBasis K B)).toRingEquiv).trans
      (ringKrullDim_eq _)

end Hopf

end TauCeti.UnitGroup
