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
  (`AddCircle.dgLocalSystemDerivedEquivalenceModuleCat`); the module of a DG local system
  is its homology `H^0` in degree zero
  (`AddCircle.dgLocalSystemDerivedEquivalenceModuleCatObjIso`), on which `T ^ n` acts
  through the monodromy representation `cohomologyGradingRepresentation 0` as the class of winding
  number `n` (`TauCeti.T_smul_eq_asModuleEquiv_symm_rho` with `e = AddCircle.windingNumberIso a`),
  that is, as right multiplication by the class in `H₀(Ω_a S¹; R)` of a loop of winding number
  `-n`;
* the DG local system of the path fibration `P_a S¹ → S¹`, the chains on the Moore loops at `a`
  acted on by concatenation, gives the regular module `R[T;T⁻¹]`
  (`AddCircle.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`), `T ^ n` corresponding to
  the homology class of a loop of winding number `-n`
  (`AddCircle.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_T`).

This is the general statement for path-connected spaces
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCat`) and for aspherical ones
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`), read through the winding
number. The circle is aspherical, so the loop chains have no homology outside degree zero.

## Main definitions

* `AddCircle.dgLocalSystemDerivedEquivalenceModuleCat`: DG local systems on the circle with
  homology in degree zero are modules over `R[T;T⁻¹]`.
* `AddCircle.dgLocalSystemDerivedEquivalenceModuleCatObjIso`: the module of a DG local
  system is its homology in degree zero.
* `AddCircle.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`: the path fibration
  gives the regular module.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial TauCeti
open scoped Topology

namespace AddCircle

universe w

variable {p : ℝ} [Fact (0 < p)] (R : Type) [CommRing R] (a : AddCircle p)

/-- **DG local systems on the circle with homology in degree zero are modules over the Laurent
polynomials**: the full subcategory of the derived category of DG local systems over
`C_*(Ω_a S¹; R)` whose homology is concentrated in degree zero is equivalent to the category of
modules over `R[T;T⁻¹]`. On the module `H^0(𝓕)` of a DG local system `𝓕`, `T ^ n` acts through
the monodromy representation as the class of winding number `n`, that is, as right multiplication
by the class of a loop of winding number `-n`
(`AddCircle.dgLocalSystemDerivedEquivalenceModuleCatObjIso`,
`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`). -/
def dgLocalSystemDerivedEquivalenceModuleCat :
    (HasCohomologyConcentratedInDegreeZero.{0, w} R (X := TopCat.of (AddCircle p)) a
      ).FullSubcategory ≌
      ModuleCat.{w} R[T;T⁻¹] :=
  (TauCeti.dgLocalSystemDerivedEquivalenceModuleCat.{0, w} R _).trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (monoidAlgebraRingEquivLaurentPolynomial R (AddCircle.windingNumberIso a)).symm)

/-- The functor of the equivalence on the circle is the one for path-connected spaces followed by
restriction of scalars along the identification of `R[T;T⁻¹]` with the group ring of `π₁(S¹, a)`. -/
theorem dgLocalSystemDerivedEquivalenceModuleCat_functor :
    (dgLocalSystemDerivedEquivalenceModuleCat.{w} R a).functor =
      (TauCeti.dgLocalSystemDerivedEquivalenceModuleCat.{0, w} R _).functor ⋙
        ModuleCat.restrictScalars (monoidAlgebraRingEquivLaurentPolynomial R
          (AddCircle.windingNumberIso a)).symm.toRingHom :=
  Equivalence.trans_functor _ _

variable {R a} in
/-- **The module of a DG local system on the circle is its homology in degree zero**: for a DG
local system `𝓕` with homology concentrated in degree zero, the module over `R[T;T⁻¹]` it
corresponds to is the homology `H^0(𝓕)`, a module over the group ring of `π₁(S¹, a)` through the
monodromy representation (`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatObjIso`), on which
`T ^ n` acts as the class of winding number `n`
(`TauCeti.T_smul_eq_asModuleEquiv_symm_rho`). -/
def dgLocalSystemDerivedEquivalenceModuleCatObjIso
    (M : DGLocalSystem.{w} (TopCat.of (AddCircle p)) a R)
    (hM : HasCohomologyConcentratedInDegreeZero R (X := TopCat.of (AddCircle p)) a
      ((DGRightModuleCat.DerivedCategory.Q _).obj M)) :
    (dgLocalSystemDerivedEquivalenceModuleCat R a).functor.obj ⟨_, hM⟩ ≅
      (ModuleCat.restrictScalars (monoidAlgebraRingEquivLaurentPolynomial R
          (AddCircle.windingNumberIso a)).symm.toRingHom).obj
        (Rep.equivalenceModuleMonoidAlgebra.functor.obj
          (Rep.of (M.isDGRightModule.cohomologyGradingRepresentation 0))) :=
  (ModuleCat.restrictScalars _).mapIso (TauCeti.dgLocalSystemDerivedEquivalenceModuleCatObjIso M hM)

/-- **The path fibration of the circle gives the regular module**: the DG local system at `a` of
the inclusion of `a`, the chains on the fibre of the path fibration `P_a S¹ → S¹`, corresponds to
the module `R[T;T⁻¹]` over itself. `T ^ n` corresponds to the homology class of a loop of winding
number `-n`
(`AddCircle.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_T`). -/
def dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso :
    (dgLocalSystemDerivedEquivalenceModuleCat R a).functor.obj
        ⟨_, hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration
          (X := TopCat.of (AddCircle p)) fun _ ↦
            AddCircle.subsingleton_homotopyGroup p a⟩ ≅
      ModuleCat.of R[T;T⁻¹] R[T;T⁻¹] :=
  (ModuleCat.restrictScalars
      (monoidAlgebraRingEquivLaurentPolynomial R
        (AddCircle.windingNumberIso a)).symm.toRingHom).mapIso
      (TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso fun _ ↦
        AddCircle.subsingleton_homotopyGroup p a) ≪≫
    ModuleCat.restrictScalarsIsoOfEquiv
      (monoidAlgebraRingEquivLaurentPolynomial R (AddCircle.windingNumberIso a)).symm

/-- `T ^ n` corresponds to the image under `TauCeti.fibrationLocalSystemSubtypeValSelfIso` of the
homology class of a loop of winding number `-n`. -/
theorem coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_T (n : ℤ) :
    (((fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
          a).isDGRightModule.cohomologyGradingRepresentation 0).asModuleEquiv
        ((dgLocalSystemDerivedEquivalenceModuleCatObjIso
            (fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
              a)
            (hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration
              (X := TopCat.of (AddCircle p)) fun _ ↦ AddCircle.subsingleton_homotopyGroup p a)).hom
          ((dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso R a).inv (T n))) :
        (fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
          a).isDGRightModule.Cohomology) =
      DGRightModuleHom.cohomologyMap (fibrationLocalSystemSubtypeValSelfIso R a).inv
        ((loopChain_isDGAlgebra (TopCat.of (AddCircle p)) a R).cohomologyEquivRegular
          (groupAlgebraToLoopChainCohomology (TopCat.of (AddCircle p)) a R
            (MonoidAlgebra.single ((AddCircle.windingNumberIso a).symm (.ofAdd (-n))) 1))) := by
  -- Restriction of scalars does not change elements, and the inverse of
  -- `ModuleCat.restrictScalarsIsoOfEquiv` applies the ring isomorphism.
  change (((fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
          a).isDGRightModule.cohomologyGradingRepresentation 0).asModuleEquiv
        ((TauCeti.dgLocalSystemDerivedEquivalenceModuleCatObjIso
            (fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
              a)
            (hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration
              (X := TopCat.of (AddCircle p)) fun _ ↦ AddCircle.subsingleton_homotopyGroup p a)).hom
          ((TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso
              fun _ ↦ AddCircle.subsingleton_homotopyGroup p a).inv
            ((monoidAlgebraRingEquivLaurentPolynomial R (AddCircle.windingNumberIso a)).symm
              (T n)))) :
        (fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set (TopCat.of (AddCircle p))))
          a).isDGRightModule.Cohomology) = _
  rw [monoidAlgebraRingEquivLaurentPolynomial_symm_T]
  exact (TauCeti.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_single
    _ _ _).trans (by rw [ofAdd_neg, map_inv])

end AddCircle
