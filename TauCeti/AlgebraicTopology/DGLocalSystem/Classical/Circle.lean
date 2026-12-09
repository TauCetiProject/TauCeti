/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.GroupRing
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

/-!
# DG local systems on the circle with homology in degree zero

Let `S¹ = AddCircle p` with a basepoint `a`, and let `R` be a commutative ring. The fundamental
group `π₁(S¹, a)` is infinite cyclic, through the winding number (`AddCircle.windingNumberIso`),
so its group ring is the ring of Laurent polynomials `R[T;T⁻¹]`, the class of winding number `n`
going to `T ^ n` (`TauCeti.monoidAlgebraRingEquivLaurentPolynomial`). Hence:

* the DG local systems on the circle over `C_*(Ω_a S¹; R)` whose homology is concentrated in
  degree zero, in the derived category, are the modules over `R[T;T⁻¹]`
  (`TauCeti.AddCircle.dgLocalSystemDerivedEquivalenceModuleCat`); the module of a DG local system
  is its homology in degree zero, on which `T` acts as the class of winding number one;
* the DG local system of the path fibration `P_a S¹ → S¹`, the chains on the Moore loops at `a`
  acted on by concatenation, gives the regular module `R[T;T⁻¹]`
  (`TauCeti.AddCircle.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`).

This is the general statement for path-connected spaces
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCat`) and for aspherical ones
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`), read through the winding
number. The circle is aspherical, so the loop chains have no homology outside degree zero.

## Main definitions

* `TauCeti.AddCircle.dgLocalSystemDerivedEquivalenceModuleCat`: DG local systems on the circle with
  homology in degree zero are modules over `R[T;T⁻¹]`.
* `TauCeti.AddCircle.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`: the path fibration
  gives the regular module.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial
open scoped Topology

namespace TauCeti.AddCircle

variable {p : ℝ} [Fact (0 < p)] (R : Type) [CommRing R] (a : AddCircle p)

/-- **DG local systems on the circle with homology in degree zero are modules over the Laurent
polynomials**: the full subcategory of the derived category of DG local systems over
`C_*(Ω_a S¹; R)` whose homology is concentrated in degree zero is equivalent to the category of
modules over `R[T;T⁻¹]`, where `T` acts as the class of winding number one. -/
def dgLocalSystemDerivedEquivalenceModuleCat :
    (HasCohomologyConcentratedInDegreeZero.{0, 0} R (X := TopCat.of (AddCircle p)) a
      ).FullSubcategory ≌
      ModuleCat.{0} R[T;T⁻¹] :=
  (TauCeti.dgLocalSystemDerivedEquivalenceModuleCat R _).trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (monoidAlgebraRingEquivLaurentPolynomial R (AddCircle.windingNumberIso a)).symm)

/-- The functor of the equivalence on the circle is the one for path-connected spaces followed by
restriction of scalars along the identification of `R[T;T⁻¹]` with the group ring of `π₁(S¹, a)`. -/
theorem dgLocalSystemDerivedEquivalenceModuleCat_functor :
    (dgLocalSystemDerivedEquivalenceModuleCat R a).functor =
      (TauCeti.dgLocalSystemDerivedEquivalenceModuleCat R _).functor ⋙
        ModuleCat.restrictScalars (monoidAlgebraRingEquivLaurentPolynomial R
          (AddCircle.windingNumberIso a)).symm.toRingHom :=
  Equivalence.trans_functor _ _

/-- **The path fibration of the circle gives the regular module**: the DG local system at `a` of
the inclusion of `a`, the chains on the fibre of the path fibration `P_a S¹ → S¹`, corresponds to
the module `R[T;T⁻¹]` over itself. -/
def dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso :
    (dgLocalSystemDerivedEquivalenceModuleCat R a).functor.obj
        ⟨_, hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration
          (X := TopCat.of (AddCircle p)) fun _ ↦
            _root_.AddCircle.subsingleton_homotopyGroup p a⟩ ≅
      ModuleCat.of R[T;T⁻¹] R[T;T⁻¹] :=
  (ModuleCat.restrictScalars
      (monoidAlgebraRingEquivLaurentPolynomial R
        (AddCircle.windingNumberIso a)).symm.toRingHom).mapIso
      (TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso fun _ ↦
        _root_.AddCircle.subsingleton_homotopyGroup p a) ≪≫
    ModuleCat.restrictScalarsIsoOfEquiv
      (monoidAlgebraRingEquivLaurentPolynomial R (AddCircle.windingNumberIso a)).symm

end TauCeti.AddCircle
