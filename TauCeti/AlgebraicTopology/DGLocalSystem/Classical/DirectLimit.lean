/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Twisted
public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic

/-!
# Direct limits of continuation systems with classical coefficients

Let `S` be a continuation system (`TauCeti.ContinuationSystem`) of twisting cocycles with values in
the loop chains `C_*(Ω_x X; R)`, and let `L` be a classical local system on `X`. Read as the DG
local system `classicalDGLocalSystem x L`, concentrated in degree zero, its fiber `L_x` is acted on
by a chain only through the truncation `C_*(Ω_x X; R) → R[π₁(X, x)]`
(`TauCeti.loopChainToGroupAlgebraDGAlgHom`). The image `S.map ε` of the system under this
truncation is the classical system over the group ring, with the truncated cocycles and
continuation cocycles.

This file shows that the direct limit of `S` with coefficients in `L` is the direct limit of the
classical system with coefficients in the fiber `L_x` over the group ring: the identifications
`TauCeti.classicalTwistedHomologyIso` of the cohomology at each stage commute with the
continuation maps, so they form an isomorphism of cohomology functors
(`TauCeti.ContinuationSystem.homologyFunctorClassicalIso`), and hence of their colimits
(`TauCeti.ContinuationSystem.colimHomologyFunctorClassicalIso`). When `S` is a system of Floer
complexes of Hamiltonians of increasing slopes, this says that symplectic homology with DG
coefficients concentrated in degree zero is symplectic homology with classical local coefficients.
An analogous comparison for coefficients restricted along a morphism of DG algebras is
`TauCeti.ContinuationSystem.directLimitFunctorRestrictScalarsIso`; the classical case is not derived
from it, since the fiber is not identified as a DG module with a restriction of scalars.

## Main definitions

* `TauCeti.ContinuationSystem.homologyFunctorClassicalIso`: the cohomology functor of `S` with
  coefficients in a classical local system is that of the truncated system with coefficients in
  its fiber over the group ring.
* `TauCeti.ContinuationSystem.colimHomologyFunctorClassicalIso`: the same for the direct limits.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3, symplectic homology with DG
  coefficients as a direct limit over slopes.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u w w' uP

namespace ContinuationSystem

variable {R : Type u} [CommRing R] {X : TopCat.{u}} {x : X}
  (L : LocalCoefficientSystem.{u, u, w} R X) {ι : Type w'} [Preorder ι]
  (S : ContinuationSystem.{w', u, u, uP} (R := R) (A := loopChainAlgebra X x R)
    (cubicalChainGrading (MooreLoopSpace X x) R)
    (cubicalChainDifferential (MooreLoopSpace X x) R) (loopChain_isDGAlgebra X x R) ι)

/-- **The cohomology of a continuation system with classical coefficients**: the cohomology
functor of a continuation system with values in `C_*(Ω_x X; R)`, with coefficients in the fiber
of a classical local system `L`, is the cohomology functor of its truncation to the group ring
`R[π₁(X, x)]`, with coefficients in the same fiber, through the identifications
`classicalTwistedHomologyIso` at each stage. -/
def homologyFunctorClassicalIso (n : ℤ) :
    S.homologyFunctor (isDGRightModule_fiber L) n ≅
      (S.map (loopChainToGroupAlgebraDGAlgHom X x R)).homologyFunctor
        (isDGRightModule_fiber_groupAlgebra L) n :=
  NatIso.ofComponents (fun i ↦ classicalTwistedHomologyIso L (S.m i) n) fun g ↦
    ContinuationCocycle.homologyMap_continuationHom_comp_classicalTwistedHomologyIso_hom L
      (S.ν (leOfHom g)) n

@[simp]
theorem homologyFunctorClassicalIso_hom_app (n : ℤ) (i : ι) :
    (S.homologyFunctorClassicalIso L n).hom.app i = (classicalTwistedHomologyIso L (S.m i) n).hom :=
  (rfl)

@[simp]
theorem homologyFunctorClassicalIso_inv_app (n : ℤ) (i : ι) :
    (S.homologyFunctorClassicalIso L n).inv.app i = (classicalTwistedHomologyIso L (S.m i) n).inv :=
  (rfl)

variable [HasColimitsOfShape ι (ModuleCat.{max uP w} R)]

/-- **The direct limit of a continuation system with classical coefficients** is the direct limit
of its truncation to the group ring `R[π₁(X, x)]`, with coefficients in the fiber of the local
system. -/
def colimHomologyFunctorClassicalIso (n : ℤ) :
    colim.obj (S.homologyFunctor (isDGRightModule_fiber L) n) ≅
      colim.obj ((S.map (loopChainToGroupAlgebraDGAlgHom X x R)).homologyFunctor
        (isDGRightModule_fiber_groupAlgebra L) n) :=
  colim.mapIso (S.homologyFunctorClassicalIso L n)

/-- The isomorphism of direct limits is induced by the identifications at each stage. The colimit
instances are hypotheses: instance search for the colimits of `ModuleCat.{max uP w} R` gets stuck
on universe constraints, so callers supply them by hand. -/
@[reassoc]
theorem ι_colimHomologyFunctorClassicalIso_hom (n : ℤ) (i : ι)
    [HasColimit (S.homologyFunctor (isDGRightModule_fiber L) n)]
    [HasColimit ((S.map (loopChainToGroupAlgebraDGAlgHom X x R)).homologyFunctor
      (isDGRightModule_fiber_groupAlgebra L) n)] :
    colimit.ι (S.homologyFunctor (isDGRightModule_fiber L) n) i ≫
        (S.colimHomologyFunctorClassicalIso L n).hom =
      (classicalTwistedHomologyIso L (S.m i) n).hom ≫
        colimit.ι ((S.map (loopChainToGroupAlgebraDGAlgHom X x R)).homologyFunctor
          (isDGRightModule_fiber_groupAlgebra L) n) i :=
  colimit.ι_map (S.homologyFunctorClassicalIso L n).hom i

end ContinuationSystem

end TauCeti
