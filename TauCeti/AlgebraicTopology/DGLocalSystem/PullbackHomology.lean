/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology

/-!
# The homology of the pullback of a DG local system along a based map

Pulling a DG local system `M` at `b` back along a based map `f : (B', b') → (B, b)` restricts
scalars along `C_*(Ωf)` (`TauCeti.DGLocalSystem.pullback`). The underlying complex does not change,
so the homology is that of `M` (`TauCeti.DGLocalSystem.pullbackCohomologyEquiv`, an instance of
`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`), and a class `g` of `π₁(B', b')` acts as
`f_* g` does on `H(M)` (`TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`).

## Main definitions

* `TauCeti.DGLocalSystem.pullbackCohomologyEquiv`: the homology of a pullback is the homology of
  the system.
* `TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`: as representations, through
  `f_*`.

## Main results

* `TauCeti.DGLocalSystem.pullbackCohomologyEquiv_cohomologyAction`: on the homology of a pullback,
  `H(Ω_{b'} B')` acts through the cohomology map of `C_*(Ωf)`.
* `TauCeti.DGLocalSystem.pullbackCohomologyEquiv_cohomologyRepresentation`: on the homology of a
  pullback, `π₁(B', b')` acts through `f_*`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §6.4.
-/

public section

noncomputable section

namespace TauCeti

universe u v

namespace DGLocalSystem

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type u} [CommRing R]
  (f : C(B', B)) {b' : B'} {b : B} (hf : f b' = b)
  (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B b R))

/-- **The homology of a pullback**: pulling a DG local system back along a based map
`f : (B', b') → (B, b)` restricts scalars along `C_*(Ωf)` and does not change the underlying
complex, so its homology is that of the original system
(`TauCeti.DGRightModuleCat.restrictScalarsCohomologyEquiv`). A class is sent to the class of the
same cycle (`TauCeti.DGLocalSystem.pullbackCohomologyEquiv_mk`), and a class `c` of
`H(Ω_{b'} B')` acts through its image under `C_*(Ωf)`
(`TauCeti.DGLocalSystem.pullbackCohomologyEquiv_cohomologyAction`). -/
def pullbackCohomologyEquiv :
    ((pullback R f hf).obj M).isDGRightModule.Cohomology ≃ₗ[R] M.isDGRightModule.Cohomology :=
  DGRightModuleCat.restrictScalarsCohomologyEquiv (loopChainMap R f hf) M

/-- The class of a cycle of the pullback is the class of the same underlying cycle. -/
@[simp]
theorem pullbackCohomologyEquiv_mk (z : ((pullback R f hf).obj M).isDGRightModule.cycles) :
    pullbackCohomologyEquiv f hf M (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) M z, by
        rw [IsDGRightModule.mem_cycles, ← DGRightModuleCat.restrictScalarsEquiv_differential,
          ((pullback R f hf).obj M).isDGRightModule.mem_cycles.mp z.property, map_zero]⟩ :=
  DGRightModuleCat.restrictScalarsCohomologyEquiv_mk (loopChainMap R f hf) M z

/-- A class `c` of `H(Ω_{b'} B')` acts on the homology of the pullback as its image under the
cohomology map of `C_*(Ωf)` acts on the homology of the system. -/
theorem pullbackCohomologyEquiv_cohomologyAction (c : (loopChain_isDGAlgebra B' b' R).Cohomology)
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    pullbackCohomologyEquiv f hf M
        ((((pullback R f hf).obj M).isDGRightModule.cohomologyAction c).unop x) =
      (M.isDGRightModule.cohomologyAction ((loopChainMap R f hf).cohomologyMap c)).unop
        (pullbackCohomologyEquiv f hf M x) :=
  DGRightModuleCat.restrictScalarsCohomologyEquiv_cohomologyAction (loopChainMap R f hf) M c x

/-- **The monodromy of a pullback**: on the homology of the pullback of a DG local system along a
based map `f : (B', b') → (B, b)`, a class `g` of `π₁(B', b')` acts as its image `f_* g` in
`π₁(B, b)` acts on the homology of the original system. -/
theorem pullbackCohomologyEquiv_cohomologyRepresentation (g : FundamentalGroup B' b')
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    pullbackCohomologyEquiv f hf M
        (((pullback R f hf).obj M).isDGRightModule.cohomologyRepresentation g x) =
      M.isDGRightModule.cohomologyRepresentation (FundamentalGroup.mapOfEq f hf g)
        (pullbackCohomologyEquiv f hf M x) := by
  rw [IsDGRightModule.cohomologyRepresentation_apply,
    IsDGRightModule.cohomologyRepresentation_apply, pullbackCohomologyEquiv_cohomologyAction,
    cohomologyMap_loopChainMap_groupAlgebraToLoopChainCohomology]
  simp

/-- **The homology of a pullback as a representation**: the homology of the pullback of a DG local
system along a based map `f : (B', b') → (B, b)` is the homology of the system, on which
`π₁(B', b')` acts through `f_* : π₁(B', b') → π₁(B, b)`. -/
def pullbackCohomologyRepresentationEquiv :
    ((pullback R f hf).obj M).isDGRightModule.cohomologyRepresentation.Equiv
      (M.isDGRightModule.cohomologyRepresentation.comp (FundamentalGroup.mapOfEq f hf)) :=
  .mk (pullbackCohomologyEquiv f hf M) fun g ↦ LinearMap.ext fun x ↦
    pullbackCohomologyEquiv_cohomologyRepresentation f hf M g x

/-- The equivalence of representations is the identification of homologies. -/
@[simp]
theorem pullbackCohomologyRepresentationEquiv_apply
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    pullbackCohomologyRepresentationEquiv f hf M x = pullbackCohomologyEquiv f hf M x :=
  (rfl)

end DGLocalSystem

end TauCeti
