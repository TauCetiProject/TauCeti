/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Derived
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.PointInclusion
public import TauCeti.AlgebraicTopology.DGLocalSystem.Regular

/-!
# DG local systems with homology in degree zero are modules over the group ring

Let `(X, x)` be a path-connected pointed space and `R` a commutative ring. In the derived category
of DG local systems over the chains `C_*(Ω_x X; R)` on the Moore loops, the objects with homology
concentrated in degree zero are the classical local systems
(`TauCeti.classicalDGLocalSystemDerivedEquivalence`), and classical local systems are the
representations of `π₁(X, x)` (`TauCeti.LocalCoefficientSystem.ofRepresentationFunctor`), that
is, the modules over the group ring `R[π₁(X, x)]` (`Rep.equivalenceModuleMonoidAlgebra`). This
file composes the three equivalences
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCat`), and computes the module of a DG local system:
its homology `H^0(𝓕)` in degree zero, on which `g ∈ π₁(X, x)` acts as the class of `g⁻¹` in
`H₀(Ω_x X; R) = R[π₁(X, x)]` does from the right
(`TauCeti.IsDGRightModule.cohomologyRepresentation`,
`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatObjIso`). A DG local system whose homology is
identified with the left regular representation gives the regular module
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv`), an element going to the homology
class the identification gives it.

When `X` is aspherical at `x`, the regular DG local system `C_*(Ω_x X; R)`, a right DG module over
itself, has homology concentrated in degree zero
(`TauCeti.hasCohomologyConcentratedInDegreeZero_Q_obj_regular`), and its module is the group ring
`R[π₁(X, x)]` as a module over itself
(`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatRegularIso`). The regular DG local system is
the DG local system of the path fibration `P_x X → X`, the Moore-path replacement of the inclusion
of `x` (`TauCeti.fibrationLocalSystemSubtypeValSelfIso`), so **the path fibration gives the
regular module** (`TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`). In both, the
monomial at `g` corresponds to the homology class of a loop of class `g⁻¹`, read for the path
fibration through `TauCeti.fibrationLocalSystemSubtypeValSelfIso`. Through the
grading bridge `C^{-q} = C_q`, cohomological degree `0` is homological degree `0`.

## Main definitions

* `TauCeti.dgLocalSystemDerivedEquivalenceModuleCat`: the DG local systems with homology
  concentrated in degree zero, in the derived category, are equivalent to the modules over
  `R[π₁(X, x)]`.
* `TauCeti.dgLocalSystemDerivedEquivalenceModuleCatObjIso`: the module of a DG local system is its
  homology in degree zero.
* `TauCeti.dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv`: a DG local system with the left
  regular representation as homology gives the regular module.
* `TauCeti.dgLocalSystemDerivedEquivalenceModuleCatRegularIso`,
  `TauCeti.dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso`: for aspherical `X`, the
  regular DG local system and the DG local system of the path fibration give the regular module.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
* G. W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer,
  1978, Chapter VI, §1 (local systems on a path-connected space and `π₁`-modules).
-/

public section

noncomputable section

open CategoryTheory
open scoped Topology

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X} [PathConnectedSpace X]

variable (R x) in
/-- **DG local systems with homology in degree zero are modules over the group ring**: on a
path-connected space, the full subcategory of the derived category of DG local systems over
`C_*(Ω_x X; R)` whose homology is concentrated in degree zero is equivalent to the category of
modules over `R[π₁(X, x)]`. It composes `TauCeti.classicalDGLocalSystemDerivedEquivalence`,
`TauCeti.LocalCoefficientSystem.ofRepresentationFunctor` and
`Rep.equivalenceModuleMonoidAlgebra`. -/
def dgLocalSystemDerivedEquivalenceModuleCat :
    (HasCohomologyConcentratedInDegreeZero.{u, w} R x).FullSubcategory ≌
      ModuleCat.{w} (MonoidAlgebra R (FundamentalGroup X x)) :=
  (classicalDGLocalSystemDerivedEquivalence R x).symm.trans <|
    (LocalCoefficientSystem.ofRepresentationFunctor x R).asEquivalence.symm.trans
      Rep.equivalenceModuleMonoidAlgebra

/-- The functor of the equivalence: the classical local system of a DG local system with homology
in degree zero, then its monodromy representation, then the corresponding module over the group
ring. -/
theorem dgLocalSystemDerivedEquivalenceModuleCat_functor :
    (dgLocalSystemDerivedEquivalenceModuleCat.{u, w} R x).functor =
      (classicalDGLocalSystemDerivedEquivalence R x).inverse ⋙
        (LocalCoefficientSystem.ofRepresentationFunctor x R).asEquivalence.inverse ⋙
          Rep.equivalenceModuleMonoidAlgebra.functor :=
  (Equivalence.trans_functor _ _).trans <|
    congrArg ((classicalDGLocalSystemDerivedEquivalence R x).inverse ⋙ ·)
      (Equivalence.trans_functor _ _)

/-- **The module of a DG local system is its homology in degree zero**: for a DG local system `𝓕`
with homology concentrated in degree zero, the module over `R[π₁(X, x)]` it corresponds to is the
homology `H^0(𝓕)`, on which `g ∈ π₁(X, x)` acts as the class of `g⁻¹` in `H₀(Ω_x X; R)` does from
the right (`TauCeti.IsDGRightModule.cohomologyGradingRepresentation`). -/
def dgLocalSystemDerivedEquivalenceModuleCatObjIso (M : DGLocalSystem.{w} X x R)
    (hM : HasCohomologyConcentratedInDegreeZero R x
      ((DGRightModuleCat.DerivedCategory.Q _).obj M)) :
    (dgLocalSystemDerivedEquivalenceModuleCat R x).functor.obj ⟨_, hM⟩ ≅
      Rep.equivalenceModuleMonoidAlgebra.functor.obj
        (Rep.of (M.isDGRightModule.cohomologyGradingRepresentation 0)) :=
  -- `cohomologyLocalSystem M 0` is by definition the local system of the representation on
  -- `H^0(𝓕)`, the image of `Rep.of` of that representation under `ofRepresentationFunctor`, so the
  -- unit of the second equivalence applies to it.
  Rep.equivalenceModuleMonoidAlgebra.functor.mapIso <|
    (LocalCoefficientSystem.ofRepresentationFunctor x R).asEquivalence.inverse.mapIso
        (classicalDGLocalSystemDerivedEquivalenceInverseIso.app ⟨_, hM⟩ ≪≫
          (DGRightModuleCat.derivedCohomologyLocalSystemFunctorFactors R x 0).app M) ≪≫
      ((LocalCoefficientSystem.ofRepresentationFunctor x R).asEquivalence.unitIso.app
        (Rep.of (M.isDGRightModule.cohomologyGradingRepresentation 0))).symm

/-- **A DG local system with the regular representation as homology gives the regular module**:
if the homology of a DG local system `𝓕` is concentrated in degree zero and identified by `E` with
the left regular representation of `π₁(X, x)`, the module over `R[π₁(X, x)]` it corresponds to is
`R[π₁(X, x)]` itself, an element going to the homology class `E` gives it
(`TauCeti.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_isoOfEquiv_inv`). -/
def dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv (M : DGLocalSystem.{u} X x R)
    (hM : HasCohomologyConcentratedInDegreeZero R x
      ((DGRightModuleCat.DerivedCategory.Q _).obj M))
    (E : (Representation.leftRegular R (FundamentalGroup X x)).Equiv
      M.isDGRightModule.cohomologyRepresentation) :
    (dgLocalSystemDerivedEquivalenceModuleCat.{u, u} R x).functor.obj ⟨_, hM⟩ ≅
      ModuleCat.of (MonoidAlgebra R (FundamentalGroup X x))
        (MonoidAlgebra R (FundamentalGroup X x)) :=
  dgLocalSystemDerivedEquivalenceModuleCatObjIso M hM ≪≫
    Rep.equivalenceModuleMonoidAlgebra.functor.mapIso
      (Rep.mkIso (E.trans (M.isDGRightModule.cohomologyGradingRepresentationEquivOfForallNe
        ((hasCohomologyConcentratedInDegreeZero_Q_obj_iff M).1 hM)).symm)).symm ≪≫
    (Representation.ofMulActionSelfAsModuleEquiv (k := R)
      (G := FundamentalGroup X x)).toModuleIso

/-- An element of `R[π₁(X, x)]` corresponds to the homology class that `E` gives it. -/
@[simp]
theorem coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_isoOfEquiv_inv
    (M : DGLocalSystem.{u} X x R)
    (hM : HasCohomologyConcentratedInDegreeZero R x
      ((DGRightModuleCat.DerivedCategory.Q _).obj M))
    (E : (Representation.leftRegular R (FundamentalGroup X x)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (y : MonoidAlgebra R (FundamentalGroup X x)) :
    ((M.isDGRightModule.cohomologyGradingRepresentation 0).asModuleEquiv
        ((dgLocalSystemDerivedEquivalenceModuleCatObjIso M hM).hom
          ((dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv M hM E).inv y)) :
        M.isDGRightModule.Cohomology) = E y := by
  rw [dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv, Iso.trans_inv,
    ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  -- The module of a representation `ρ` is `ρ.asModule`, `Rep.equivalenceModuleMonoidAlgebra` sends
  -- a morphism to its underlying linear map, and `Representation.ofMulActionSelfAsModuleEquiv` and
  -- `Representation.asModuleEquiv` are the identity on elements, so this is `E` followed by the
  -- inverse of the inclusion of `H^0` into the homology.
  have hp := (hasCohomologyConcentratedInDegreeZero_Q_obj_iff M).1 hM
  change ((M.isDGRightModule.cohomologyGradingRepresentationEquivOfForallNe hp).symm (E y) :
    M.isDGRightModule.Cohomology) = E y
  rw [← M.isDGRightModule.cohomologyGradingRepresentationEquivOfForallNe_apply hp,
    Representation.Equiv.apply_symm_apply]

section Aspherical

variable (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x))
include hX

/-- **The regular DG local system of an aspherical space has homology in degree zero**: if
`π_(n + 2)(X, x)` vanishes for every `n`, the chains `C_*(Ω_x X; R)`, a right DG module over
themselves, have homology concentrated in degree zero. -/
theorem hasCohomologyConcentratedInDegreeZero_Q_obj_regular :
    HasCohomologyConcentratedInDegreeZero R x
      ((DGRightModuleCat.DerivedCategory.Q _).obj
        (DGRightModuleCat.of (loopChain_isDGAlgebra X x R).isDGRightModule)) :=
  (hasCohomologyConcentratedInDegreeZero_Q_obj_iff _).2 fun _ hp ↦
    cohomologyGrading_loopChainRight_eq_bot R hX hp

/-- **The regular DG local system of an aspherical space gives the regular module**: if
`π_(n + 2)(X, x)` vanishes for every `n`, the module over `R[π₁(X, x)]` corresponding to the
regular DG local system `C_*(Ω_x X; R)` is `R[π₁(X, x)]` itself. The monomial at `g` corresponds
to the homology class of a loop of class `g⁻¹`
(`TauCeti.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_regularIso_inv_single`). -/
def dgLocalSystemDerivedEquivalenceModuleCatRegularIso :
    (dgLocalSystemDerivedEquivalenceModuleCat.{u, u} R x).functor.obj
        ⟨_, hasCohomologyConcentratedInDegreeZero_Q_obj_regular hX⟩ ≅
      ModuleCat.of (MonoidAlgebra R (FundamentalGroup X x))
        (MonoidAlgebra R (FundamentalGroup X x)) :=
  dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv _ _ (regularCohomologyRepresentationEquiv R hX)

/-- The monomial at `g` corresponds to the homology class of a loop of class `g⁻¹`, the class of
`g⁻¹` in `H₀(Ω_x X; R)`. -/
@[simp]
theorem coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_regularIso_inv_single
    (g : FundamentalGroup X x) (r : R) :
    (((DGRightModuleCat.of (loopChain_isDGAlgebra X x R).isDGRightModule).isDGRightModule
        |>.cohomologyGradingRepresentation 0).asModuleEquiv
        ((dgLocalSystemDerivedEquivalenceModuleCatObjIso
            (DGRightModuleCat.of (loopChain_isDGAlgebra X x R).isDGRightModule)
            (hasCohomologyConcentratedInDegreeZero_Q_obj_regular hX)).hom
          ((dgLocalSystemDerivedEquivalenceModuleCatRegularIso hX).inv
            (MonoidAlgebra.single g r))) :
        (loopChain_isDGAlgebra X x R).isDGRightModule.Cohomology) =
      (loopChain_isDGAlgebra X x R).cohomologyEquivRegular
        (groupAlgebraToLoopChainCohomology X x R (MonoidAlgebra.single g⁻¹ r)) :=
  (coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_isoOfEquiv_inv _ _ _ _).trans
    (regularCohomologyRepresentationEquiv_single R hX g r)

/-- **The DG local system of the path fibration of an aspherical space has homology in degree
zero**: if `π_(n + 2)(X, x)` vanishes for every `n`, the DG local system at `x` of the inclusion of
`x`, the chains on the fibre of the path fibration `P_x X → X`, has homology concentrated in degree
zero. -/
theorem hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration :
    HasCohomologyConcentratedInDegreeZero R x
      ((DGRightModuleCat.DerivedCategory.Q _).obj
        (fibrationLocalSystem R (ContinuousMap.subtypeVal ({x} : Set X)) x)) :=
  (HasCohomologyConcentratedInDegreeZero R x).prop_of_iso
    ((DGRightModuleCat.DerivedCategory.Q _).mapIso
      (fibrationLocalSystemSubtypeValSelfIso R x)).symm
    (hasCohomologyConcentratedInDegreeZero_Q_obj_regular hX)

/-- **The path fibration gives the regular module**: if `π_(n + 2)(X, x)` vanishes for every `n`,
the module over `R[π₁(X, x)]` corresponding to the DG local system at `x` of the inclusion of `x`,
the chains on the fibre of the path fibration `P_x X → X`, is `R[π₁(X, x)]` itself. The monomial
at `g` corresponds to the image under `TauCeti.fibrationLocalSystemSubtypeValSelfIso` of the
homology class of a loop of class `g⁻¹`
(`TauCeti.coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_single`). -/
def dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso :
    (dgLocalSystemDerivedEquivalenceModuleCat.{u, u} R x).functor.obj
        ⟨_, hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration hX⟩ ≅
      ModuleCat.of (MonoidAlgebra R (FundamentalGroup X x))
        (MonoidAlgebra R (FundamentalGroup X x)) :=
  dgLocalSystemDerivedEquivalenceModuleCatIsoOfEquiv _ _
    ((regularCohomologyRepresentationEquiv R hX).trans
      (DGRightModuleCat.isQuasiIso_of_isIso
        (fibrationLocalSystemSubtypeValSelfIso R x).inv).cohomologyRepresentationEquiv)

/-- The monomial at `g` corresponds to the image under
`TauCeti.fibrationLocalSystemSubtypeValSelfIso` of the homology class of a loop of class `g⁻¹`. -/
@[simp]
theorem coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_pathFibrationIso_inv_single
    (g : FundamentalGroup X x) (r : R) :
    (((fibrationLocalSystem R (ContinuousMap.subtypeVal ({x} : Set X)) x).isDGRightModule
        |>.cohomologyGradingRepresentation 0).asModuleEquiv
        ((dgLocalSystemDerivedEquivalenceModuleCatObjIso
            (fibrationLocalSystem R (ContinuousMap.subtypeVal ({x} : Set X)) x)
            (hasCohomologyConcentratedInDegreeZero_Q_obj_pathFibration hX)).hom
          ((dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso hX).inv
            (MonoidAlgebra.single g r))) :
        (fibrationLocalSystem R (ContinuousMap.subtypeVal ({x} : Set X)) x).isDGRightModule
          |>.Cohomology) =
      DGRightModuleHom.cohomologyMap (fibrationLocalSystemSubtypeValSelfIso R x).inv
        ((loopChain_isDGAlgebra X x R).cohomologyEquivRegular
          (groupAlgebraToLoopChainCohomology X x R (MonoidAlgebra.single g⁻¹ r))) :=
  -- The equivalence of `dgLocalSystemDerivedEquivalenceModuleCatPathFibrationIso` is that of the
  -- regular DG local system followed by the map on homology of the inverse of
  -- `fibrationLocalSystemSubtypeValSelfIso`.
  (coe_dgLocalSystemDerivedEquivalenceModuleCatObjIso_hom_isoOfEquiv_inv _ _ _ _).trans <|
    (DGRightModuleCat.IsQuasiIso.cohomologyRepresentationEquiv_apply
      (DGRightModuleCat.isQuasiIso_of_isIso (fibrationLocalSystemSubtypeValSelfIso R x).inv)
      _).trans <|
      congrArg (DGRightModuleHom.cohomologyMap (fibrationLocalSystemSubtypeValSelfIso R x).inv)
        (regularCohomologyRepresentationEquiv_single R hX g r)

end Aspherical

end TauCeti
