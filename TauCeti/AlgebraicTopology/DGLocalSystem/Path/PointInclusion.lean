/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Regular
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing
public import TauCeti.Topology.PathSpace.Moore.Replacement.Point

/-!
# The DG local system of the inclusion of a point

Let `a` and `b` be points of a space `B`. The DG local system at `b` of the inclusion of `a`
(`TauCeti.fibrationLocalSystem` of `ContinuousMap.subtypeVal {a}`) is the chain module of the fibre
over `b` of the Moore-path replacement of the inclusion, the total space of the path fibration
`P_a B → B`. That fibre is the space of Moore paths from `a` to `b`
(`TauCeti.MooreReplacement.Fiber.homeomorphPathsBetween`), compatibly with the loops at `b` acting
from behind. So the DG local system of the inclusion of `a` is the right DG module of chains on
the Moore paths from `a` to `b` (`TauCeti.fibrationLocalSystemSubtypeValIso`).

For `a = b` the Moore paths from `b` to itself are the Moore loops at `b`, acted on by right
multiplication, so **the path fibration gives the regular DG local system**: the DG local system
at `b` of the inclusion of `b` is the chain algebra `C_*(Ω_b B; R)` as a right DG module over
itself (`TauCeti.fibrationLocalSystemSubtypeValSelfIso`). This is the DG local system
`C_*(Ω_b B)` of Barraud, Damian, Humilière and Oancea, read as the DG local system of a map, the
form in which the fibration theorem of DG Morse homology applies to it.

For a point `a` joined to `b` by a Moore path `γ`, appending loops at `b` to `γ` is a homotopy
equivalence, so the regular DG local system at `b` is quasi-isomorphic to the DG local system at
`b` of the inclusion of `a` (`TauCeti.loopChainToFibrationLocalSystemSubtypeVal`,
`TauCeti.isQuasiIso_loopChainToFibrationLocalSystemSubtypeVal`). When `B` is moreover aspherical
at `b`, the homology of this DG local system is the group ring `R[π₁(B, b)]` with the left regular
representation of the fundamental group
(`TauCeti.fibrationLocalSystemSubtypeValCohomologyRepresentationEquiv`).

## Main definitions

* `TauCeti.fibrationLocalSystemSubtypeValIso`: the DG local system at `b` of the inclusion of `a`
  is the chain module of the Moore paths from `a` to `b`.
* `TauCeti.fibrationLocalSystemSubtypeValSelfIso`: the DG local system at `b` of the inclusion of
  `b` is the regular DG local system.
* `TauCeti.loopChainToFibrationLocalSystemSubtypeVal`: for a Moore path `γ` from `a` to `b`, the
  morphism from the regular DG local system at `b` appending loops to `γ`.
* `TauCeti.fibrationLocalSystemSubtypeValCohomologyRepresentationEquiv`: for aspherical `B`, the
  homology of the DG local system of the inclusion of a point is the left regular representation.

## Main results

* `TauCeti.isQuasiIso_loopChainToFibrationLocalSystemSubtypeVal`: appending loops to a path is a
  quasi-isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and the proof of Proposition 5.11.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped Topology

namespace TauCeti

open MooreReplacement

universe u

variable {B : Type u} [TopologicalSpace B] (R : Type*) [CommRing R]

/-- **The DG local system of the inclusion of a point is the chains on the paths from it**: the DG
local system at `b` of the inclusion of `a` is the chain module of the Moore paths from `a` to
`b`, through the identification of the fibre over `b` of the Moore-path replacement of the
inclusion with these paths. -/
def fibrationLocalSystemSubtypeValIso (a b : B) :
    fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set B)) b ≅
      pathChainLocalSystem R a b :=
  cubicalChainModuleIso R (Fiber.homeomorphPathsBetween a b) Fiber.homeomorphPathsBetween_op_smul

/-- The identification of the DG local system of the inclusion of a point with the chains on the
paths from it pushes chains forward along the identification of the fibre with these paths. -/
theorem fibrationLocalSystemSubtypeValIso_hom_apply (a b : B)
    (x : fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set B)) b) :
    (fibrationLocalSystemSubtypeValIso R a b).hom x =
      cubicalChainModuleLinearMap R (Fiber.homeomorphPathsBetween a b).toContinuousMap x :=
  cubicalChainModuleIso_hom_apply _ _ x

/-- The inverse identification pushes chains on the paths from `a` to `b` forward to the fibre of
the Moore-path replacement of the inclusion of `a`. -/
theorem fibrationLocalSystemSubtypeValIso_inv_apply (a b : B) (x : pathChainLocalSystem R a b) :
    (fibrationLocalSystemSubtypeValIso R a b).inv x =
      cubicalChainModuleLinearMap R (Fiber.homeomorphPathsBetween a b).symm.toContinuousMap x :=
  cubicalChainModuleIso_inv_apply _ _ x

/-- **The path fibration gives the regular DG local system**: the DG local system at `b` of the
inclusion of `b`, the chains on the Moore paths from `b` to `b`, is the chain algebra
`C_*(Ω_b B; R)` of the Moore loops as a right DG module over itself. -/
def fibrationLocalSystemSubtypeValSelfIso (b : B) :
    fibrationLocalSystem R (ContinuousMap.subtypeVal ({b} : Set B)) b ≅
      DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule :=
  fibrationLocalSystemSubtypeValIso R b b ≪≫
    cubicalChainModuleIso R (MoorePathBetween.loopHomeomorph b).symm (fun ω γ ↦ by
      rw [MoorePathBetween.loopHomeomorph_symm_op_smul, op_smul_eq_mul]) ≪≫
    cubicalChainModuleRegularIso R (MooreLoopSpace B b)

/-- The identification of the DG local system of the inclusion of the base point with the regular
DG local system reads a chain of the fibre as a chain of Moore loops. -/
theorem fibrationLocalSystemSubtypeValSelfIso_hom_apply (b : B)
    (x : fibrationLocalSystem R (ContinuousMap.subtypeVal ({b} : Set B)) b) :
    (fibrationLocalSystemSubtypeValSelfIso R b).hom x =
      cubicalChainModuleEquiv (MooreLoopSpace B b) (MooreLoopSpace B b) R
        (cubicalChainModuleLinearMap R
          ((MoorePathBetween.loopHomeomorph b).symm.toContinuousMap.comp
            (Fiber.homeomorphPathsBetween b b).toContinuousMap) x) := by
  rw [fibrationLocalSystemSubtypeValSelfIso, Iso.trans_hom, Iso.trans_hom,
    DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    cubicalChainModuleRegularIso_hom_apply, cubicalChainModuleIso_hom_apply,
    fibrationLocalSystemSubtypeValIso_hom_apply, cubicalChainModuleLinearMap_linearMap]

/-- The inverse identification of the regular DG local system with the DG local system of the
inclusion of the base point reads a chain of Moore loops as a chain of the fibre. -/
theorem fibrationLocalSystemSubtypeValSelfIso_inv_apply (b : B) (x : loopChainAlgebra B b R) :
    (fibrationLocalSystemSubtypeValSelfIso R b).inv x =
      cubicalChainModuleLinearMap R
        ((Fiber.homeomorphPathsBetween b b).symm.toContinuousMap.comp
          (MoorePathBetween.loopHomeomorph b).toContinuousMap)
        ((cubicalChainModuleEquiv (MooreLoopSpace B b) (MooreLoopSpace B b) R).symm x) := by
  rw [fibrationLocalSystemSubtypeValSelfIso, Iso.trans_inv, Iso.trans_inv,
    DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    cubicalChainModuleRegularIso_inv_apply, cubicalChainModuleIso_inv_apply, Homeomorph.symm_symm,
    fibrationLocalSystemSubtypeValIso_inv_apply, cubicalChainModuleLinearMap_linearMap]

variable {R} in
/-- For a Moore path `γ` from `a` to `b`, the morphism from the regular DG local system at `b` to
the DG local system at `b` of the inclusion of `a` that appends loops at `b` to `γ`. -/
def loopChainToFibrationLocalSystemSubtypeVal {a b : B} (γ : MoorePathBetween B a b) :
    DGRightModuleCat.of (loopChain_isDGAlgebra B b R).isDGRightModule ⟶
      fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set B)) b :=
  (cubicalChainModuleRegularIso R (MooreLoopSpace B b)).inv ≫ loopChainPrepend R γ ≫
    (fibrationLocalSystemSubtypeValIso R a b).inv

/-- The morphism of `loopChainToFibrationLocalSystemSubtypeVal` pushes a chain of Moore loops
forward along appending the loops to `γ`, followed by the identification of the paths from `a` to
`b` with the fibre of the Moore-path replacement of the inclusion of `a`. -/
theorem loopChainToFibrationLocalSystemSubtypeVal_apply {a b : B} (γ : MoorePathBetween B a b)
    (x : loopChainAlgebra B b R) :
    loopChainToFibrationLocalSystemSubtypeVal γ x =
      cubicalChainModuleLinearMap R ((Fiber.homeomorphPathsBetween a b).symm.toContinuousMap.comp
          γ.loopPrependHomotopyEquiv.toFun)
        ((cubicalChainModuleEquiv (MooreLoopSpace B b) (MooreLoopSpace B b) R).symm x) := by
  rw [loopChainToFibrationLocalSystemSubtypeVal, DGRightModuleCat.comp_apply,
    DGRightModuleCat.comp_apply, cubicalChainModuleRegularIso_inv_apply, loopChainPrepend_apply,
    fibrationLocalSystemSubtypeValIso_inv_apply, cubicalChainModuleLinearMap_linearMap]

/-- **The regular DG local system is quasi-isomorphic to the DG local system of the inclusion of
any point of its path component**: for a Moore path `γ` from `a` to `b`, appending loops at `b` to
`γ` is a quasi-isomorphism from the regular DG local system at `b` to the DG local system at `b` of
the inclusion of `a`. -/
theorem isQuasiIso_loopChainToFibrationLocalSystemSubtypeVal (R : Type u) [CommRing R] {a b : B}
    (γ : MoorePathBetween B a b) :
    DGRightModuleCat.IsQuasiIso (loopChainToFibrationLocalSystemSubtypeVal (R := R) γ) :=
  (DGRightModuleCat.isQuasiIso_of_isIso _).comp
    ((isQuasiIso_loopChainPrepend R γ).comp (DGRightModuleCat.isQuasiIso_of_isIso _))

/-- **The homology of the DG local system of the inclusion of a point of an aspherical space** is
the left regular representation of the fundamental group: if `π_(n + 2)(B, b)` vanishes for every
`n` and `γ` is a Moore path from `a` to `b`, the homology of the DG local system at `b` of the
inclusion of `a` is the group ring `R[π₁(B, b)]`, on which the fundamental group acts by left
multiplication. -/
def fibrationLocalSystemSubtypeValCohomologyRepresentationEquiv (R : Type u) [CommRing R]
    {a b : B} (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b)) (γ : MoorePathBetween B a b) :
    (Representation.leftRegular R (FundamentalGroup B b)).Equiv
      (fibrationLocalSystem R (ContinuousMap.subtypeVal ({a} : Set B))
        b).isDGRightModule.cohomologyRepresentation :=
  (regularCohomologyRepresentationEquiv R hB).trans
    (isQuasiIso_loopChainToFibrationLocalSystemSubtypeVal R γ).cohomologyRepresentationEquiv

/-- The identification of the left regular representation with the homology of the DG local system
of the inclusion of a point is the identification with the homology of the regular DG local
system, followed by the map induced on homology by appending loops to `γ`. -/
theorem fibrationLocalSystemSubtypeValCohomologyRepresentationEquiv_apply (R : Type u)
    [CommRing R] {a b : B} (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B b))
    (γ : MoorePathBetween B a b) (x : MonoidAlgebra R (FundamentalGroup B b)) :
    fibrationLocalSystemSubtypeValCohomologyRepresentationEquiv R hB γ x =
      DGRightModuleHom.cohomologyMap (loopChainToFibrationLocalSystemSubtypeVal (R := R) γ)
        (regularCohomologyRepresentationEquiv R hB x) :=
  (isQuasiIso_loopChainToFibrationLocalSystemSubtypeVal R γ).cohomologyRepresentationEquiv_apply _

end TauCeti
