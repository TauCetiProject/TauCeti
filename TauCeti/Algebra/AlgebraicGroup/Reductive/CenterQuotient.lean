/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage

/-!
# The represented center quotient of a reductive group

The quotient of a reductive affine group by its full scheme-theoretic center is represented
by the finite-type Hopf algebra of center-coinvariant functions. The coordinate inclusion is
faithfully flat and has the center as its scheme-theoretic kernel, including any nonreduced
structure. A faithfully flat map with kernel exactly the center identifies its target with the
represented quotient.

The quotient object, its projection, faithful flatness of the projection, the universal
factorization and the fppf comparison exist for every finite-type affine group over a field, so
they are stated for `TauCeti.FiniteTypeCommHopfAlgCat` in
`TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient`. This file adds the statements that
use smoothness of the reductive group: identifying the kernel with the center, the
central-isogeny criterion and recognition of the quotient. No semisimplicity or characteristic
assumption is needed.

## Main declarations

* `TauCeti.reductiveCommHopfAlgProperty.kernelHopfIdeal_centerQuotientι_eq`: the kernel of the
  represented center-quotient projection is the scheme-theoretic center.
* `TauCeti.reductiveCommHopfAlgProperty.isCentralIsogeny_centerQuotientι_of_moduleFinite`: the
  projection is a central isogeny when the center is finite.
* `TauCeti.reductiveCommHopfAlgProperty.isIso_liftCenterQuotient_of_faithfullyFlat`: recognition
  of the quotient by its kernel and faithful flatness.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§5.c and 21.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15–16.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The represented center-quotient projection of a reductive group has the full
scheme-theoretic center as its kernel, including any nonreduced structure. -/
theorem kernelHopfIdeal_centerQuotientι_eq (hH : reductiveCommHopfAlgProperty k H) :
    CommHopfAlgCat.kernelHopfIdeal H.centerQuotientι =
      CommHopfAlgCat.centerDefiningIdeal H.obj := by
  let _ : Algebra.Smooth k H := hH.smooth
  exact CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- The center quotient of a commutative reductive group is trivial. -/
theorem augmentation_centerQuotient_eq_bot_of_isCocomm (hH : reductiveCommHopfAlgProperty k H)
    [Coalgebra.IsCocomm k H.obj] : HopfIdeal.augmentation k H.centerQuotient.obj = ⊥ := by
  have hker : CommHopfAlgCat.kernelHopfIdeal H.centerQuotientι = ⊥ :=
    hH.kernelHopfIdeal_centerQuotientι_eq.trans
      ((CommHopfAlgCat.centerDefiningIdeal_eq_bot_iff_isCocomm H.obj).mpr inferInstance)
  exact CommHopfAlgCat.augmentation_eq_bot_of_kernelHopfIdeal_eq_bot H.centerQuotientι
    H.faithfullyFlat_centerQuotientι hker

/-- The represented center-quotient projection is a central isogeny when the scheme-theoretic
center is finite. -/
theorem isCentralIsogeny_centerQuotientι_of_moduleFinite
    (hH : reductiveCommHopfAlgProperty k H)
    (hfin : Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj)) :
    CommHopfAlgCat.IsCentralIsogeny H.centerQuotientι := by
  let _ : Algebra.Smooth k H := hH.smooth
  exact CommHopfAlgCat.isCentralIsogeny_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj) hfin

/-- A faithfully flat map with kernel the source center identifies its target with the
represented center quotient on coordinate algebras. -/
theorem isIso_liftCenterQuotient_of_faithfullyFlat
    (hH : reductiveCommHopfAlgProperty k H)
    {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : (f.hom.toAlgHom : K →+* H).FaithfullyFlat)
    (hker : CommHopfAlgCat.kernelHopfIdeal f = CommHopfAlgCat.centerDefiningIdeal H.obj) :
    IsIso (FiniteTypeCommHopfAlgCat.liftCenterQuotient f hker.le) := by
  let _ : Algebra.Smooth k H := hH.smooth
  have hbij := CommHopfAlgCat.bijective_liftCoinvariants_of_faithfullyFlat
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf hker
  exact (CommHopfAlgCat.isIsogeny_of_bijective _ hbij).isIso_iff_surjective.mpr hbij.2

end reductiveCommHopfAlgProperty

end

end TauCeti
