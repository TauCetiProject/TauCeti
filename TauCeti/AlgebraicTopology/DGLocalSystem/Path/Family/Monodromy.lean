/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Monodromy
public import TauCeti.AlgebraicTopology.DGLocalSystem.PullbackHomology

/-!
# The monodromy of the pullback of a DG local system along a map moving the basepoint

The fundamental group acts on the homology of a DG local system
(`TauCeti.IsDGRightModule.cohomologyRepresentation`). Along a based map, the action on the homology
of a pullback is the action through `f_*`
(`TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`). This file computes the action on
the pullback along a map that does not preserve the chosen basepoints,
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange`.

Let `M` be a DG local system at `a`, `f : B' → B` a map, `y` a point of `B'` and `δ` a Moore path
from `a` to `f y`. Changing the basepoint of `M` to `f y` and pulling back along `f` gives a DG
local system at `y`. Its homology is `H(M)`, on which a class `g` of `π₁(B', y)` acts as the class
of `δ ⋆ f(g) ⋆ δ⁻¹` in `π₁(B, a)`: the image of `g` under `f_*`, moved back to `a` along `δ`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`). The
identification is the composite of the one for based maps,
`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`, with the inverse of the change of
basepoint on homology, `TauCeti.tensorPathChainPointCohomologyEquiv`, which sends the class of a
cycle `m` to the class of `m ⊗ [δ]`.

When `y` is the chosen basepoint of its path component and `a` the chosen basepoint of the path
component of `f y`, the pulled-back system is the component at the path component of `y` of
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange`
(`TauCeti.DGLocalSystemFamily.pullbackBasepointChange_obj`). So the pullback of DG local systems
along an arbitrary map is, on homology, the pullback of representations of the fundamental group
along `f_*`, read through a choice of path between the basepoints.

## Main definitions

* `TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`: the homology of
  the pullback along a map moving the basepoint, as a representation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §6.4.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory DGRightModuleCat

universe u v

namespace DGLocalSystem

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type u} [CommRing R]

/-- **The monodromy of the pullback along a map moving the basepoint.** Let `M` be a DG local
system at `a`, `f : B' → B` a map, `y` a point of `B'` and `δ` a Moore path from `a` to `f y`.
Changing the basepoint of `M` to `f y` and pulling back along `f` gives a DG local system at `y`
whose homology is that of `M`, on which a class `g` of `π₁(B', y)` acts as the class
`δ ⋆ f(g) ⋆ δ⁻¹` of `π₁(B, a)`: its image under `f_*`, moved back to `a` along `δ`. The inverse
isomorphism sends the class of a cycle `m` of `M` to the class of `m ⊗ [δ]`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv_apply`). -/
def pullbackBasepointChangeCohomologyRepresentationEquiv (f : C(B', B)) (y : B') {a : B}
    (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B a R))
    (δ : MoorePathBetween B a (f y)) :
    ((pullback R f rfl).obj ((basepointChange R a (f y)).obj M)).isDGRightModule
        |>.cohomologyRepresentation.Equiv
      (M.isDGRightModule.cohomologyRepresentation.comp
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y))) :=
  .mk (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f rfl)
        (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) ≪≫ₗ
      (tensorPathChainPointCohomologyEquiv M δ).symm) fun g ↦ LinearMap.ext fun x ↦ by
    have h1 := restrictScalarsCohomologyEquiv_cohomologyRepresentation f rfl
      (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) g x
    have h2 := tensorPathChainPointCohomologyEquiv_symm_cohomologyRepresentation M δ
      (FundamentalGroup.mapOfEq f rfl g)
      (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f rfl)
        (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) x)
    rw [FundamentalGroup.mapOfEq_rfl] at h1 h2
    exact (congrArg (tensorPathChainPointCohomologyEquiv M δ).symm h1).trans h2

/-- The equivalence is the identification of the homology of the pullback with that of the
basepoint change, followed by the inverse of `TauCeti.tensorPathChainPointCohomologyEquiv`. -/
@[simp]
theorem pullbackBasepointChangeCohomologyRepresentationEquiv_apply (f : C(B', B)) (y : B')
    {a : B} (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B a R))
    (δ : MoorePathBetween B a (f y))
    (x : ((pullback R f rfl).obj ((basepointChange R a (f y)).obj M)).isDGRightModule.Cohomology) :
    pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ x =
      (tensorPathChainPointCohomologyEquiv M δ).symm
        (DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f rfl)
          (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) x) :=
  (rfl)

end DGLocalSystem

end TauCeti
