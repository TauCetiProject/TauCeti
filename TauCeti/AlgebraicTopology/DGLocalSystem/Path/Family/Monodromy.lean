/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Cohomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Monodromy

/-!
# The monodromy of the pullback of a DG local system

The fundamental group acts on the homology of a DG local system
(`TauCeti.IsDGRightModule.cohomologyRepresentation`). This file computes that action on pullbacks,
including the pullback along a map that does not preserve the chosen basepoints,
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange`.

* **Based maps.** Pulling a DG local system `M` at `b` back along a based map
  `f : (B', b') → (B, b)` restricts scalars along `C_*(Ωf)`. The underlying complex does not
  change, so the homology is that of `M` (`TauCeti.DGLocalSystem.pullbackCohomologyEquiv`), and
  a class `g` of `π₁(B', b')` acts as `f_* g` does on `H(M)`
  (`TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`).
* **Maps moving the basepoint.** Let `M` be a DG local system at `a`, `f : B' → B` a map, `y` a
  point of `B'` and `δ` a Moore path from `a` to `f y`. Changing the basepoint of `M` to `f y`
  and pulling back along `f` gives a DG local system at `y`. Its homology is `H(M)`, on which a
  class `g` of `π₁(B', y)` acts as the class of `δ ⋆ f(g) ⋆ δ⁻¹` in `π₁(B, a)`: the image of `g`
  under `f_*`, moved back to `a` along `δ`
  (`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`). The
  identification is the composite of the one for based maps with the inverse of the change of
  basepoint on homology, `TauCeti.tensorPathChainPointCohomologyEquiv`, which sends the class of
  a cycle `m` to the class of `m ⊗ [δ]`.

When `y` is the chosen basepoint of its path component and `a` the chosen basepoint of the path
component of `f y`, the pulled-back system is the component at the path component of `y` of
`TauCeti.DGLocalSystemFamily.pullbackBasepointChange`
(`TauCeti.DGLocalSystemFamily.pullbackBasepointChange_obj`). So the pullback of DG local systems
along an arbitrary map is, on homology, the pullback of representations of the fundamental group
along `f_*`, read through a choice of path between the basepoints.

## Main definitions

* `TauCeti.DGLocalSystem.pullbackCohomologyEquiv`: the homology of a pullback is the homology of
  the system.
* `TauCeti.DGLocalSystem.pullbackCohomologyRepresentationEquiv`: as representations, through
  `f_*`.
* `TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`: the homology of
  the pullback along a map moving the basepoint, as a representation.

## Main results

* `TauCeti.DGLocalSystem.pullbackCohomologyEquiv_cohomologyAction`: on the homology of a pullback,
  `H(Ω_{b'} B')` acts through the map induced by `C_*(Ωf)`.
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

open CategoryTheory _root_.MulOpposite DGRightModuleCat

universe u v

namespace DGLocalSystem

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {R : Type u} [CommRing R]

section Pullback

variable (f : C(B', B)) {b' : B'} {b : B} (hf : f b' = b)
  (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B b R))

/-- **The homology of a pullback**: pulling a DG local system back along a based map
`f : (B', b') → (B, b)` restricts scalars along `C_*(Ωf)` and does not change the underlying
complex, so its homology is that of the original system. A class is sent to the class of the same
cycle (`TauCeti.DGLocalSystem.pullbackCohomologyEquiv_mk`). -/
def pullbackCohomologyEquiv :
    ((pullback R f hf).obj M).isDGRightModule.Cohomology ≃ₗ[R] M.isDGRightModule.Cohomology :=
  ((pullback R f hf).obj M).isDGRightModule.cohomologyEquivHomology ≪≫ₗ
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) M).homologyEquiv _ _
      (LinearMap.ext (DGRightModuleCat.restrictScalarsEquiv_differential _ M)) ≪≫ₗ
    M.isDGRightModule.cohomologyEquivHomology.symm

/-- The homology of a pullback sends the class of a cycle to the class of the same cycle. -/
@[simp]
theorem pullbackCohomologyEquiv_mk (z : ((pullback R f hf).obj M).isDGRightModule.cycles) :
    pullbackCohomologyEquiv f hf M (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) M z, by
        rw [IsDGRightModule.mem_cycles, ← DGRightModuleCat.restrictScalarsEquiv_differential,
          ((pullback R f hf).obj M).isDGRightModule.mem_cycles.mp z.property, map_zero]⟩ := by
  rw [pullbackCohomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    IsDGRightModule.cohomologyEquivHomology_mk, LinearEquiv.homologyEquiv_mk,
    IsDGRightModule.cohomologyEquivHomology_symm_mk]

/-- **The homology of a pullback is restricted along `H(Ωf)`**: a class `c` of `H(Ω_{b'} B')` acts
on the homology of the pullback as its image under the map induced by `C_*(Ωf)` acts on the
homology of the original system. -/
theorem pullbackCohomologyEquiv_cohomologyAction (c : (loopChain_isDGAlgebra B' b' R).Cohomology)
    (x : ((pullback R f hf).obj M).isDGRightModule.Cohomology) :
    pullbackCohomologyEquiv f hf M
        ((((pullback R f hf).obj M).isDGRightModule.cohomologyAction c).unop x) =
      (M.isDGRightModule.cohomologyAction ((loopChainMap R f hf).cohomologyMap c)).unop
        (pullbackCohomologyEquiv f hf M x) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [IsDGRightModule.cohomologyAction_mk, DGAlgHom.cohomologyMap_mk,
      IsDGRightModule.cohomologyAction_mk, ← Submodule.Quotient.mk_smul,
      pullbackCohomologyEquiv_mk, pullbackCohomologyEquiv_mk, ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    -- Cycles of the algebras act through their underlying chains (`Module.compHom`).
    exact (DGRightModuleCat.restrictScalarsEquiv_smul (loopChainMap R f hf) M
      (op (w : loopChainAlgebra B' b' R)) (z : (pullback R f hf).obj M)).trans
        (congrArg (fun a ↦ op a • restrictScalarsEquiv (loopChainMap R f hf) M z)
          (DGAlgHom.cyclesMap_apply_coe _ w).symm)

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

end Pullback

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
  .mk (pullbackCohomologyEquiv f rfl (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) ≪≫ₗ
      (tensorPathChainPointCohomologyEquiv M δ).symm) fun g ↦ LinearMap.ext fun x ↦ by
    have h1 := pullbackCohomologyEquiv_cohomologyRepresentation f rfl
      (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) g x
    have h2 := tensorPathChainPointCohomologyEquiv_symm_cohomologyRepresentation M δ
      (FundamentalGroup.mapOfEq f rfl g)
      (pullbackCohomologyEquiv f rfl (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) x)
    rw [FundamentalGroup.mapOfEq_rfl] at h1 h2
    exact (congrArg (tensorPathChainPointCohomologyEquiv M δ).symm h1).trans h2

/-- The equivalence is the identification of the homology of the pullback with that of the
basepoint change, followed by the inverse of `TauCeti.tensorPathChainPointCohomologyEquiv`. -/
theorem pullbackBasepointChangeCohomologyRepresentationEquiv_apply (f : C(B', B)) (y : B')
    {a : B} (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B a R))
    (δ : MoorePathBetween B a (f y))
    (x : ((pullback R f rfl).obj ((basepointChange R a (f y)).obj M)).isDGRightModule.Cohomology) :
    pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ x =
      (tensorPathChainPointCohomologyEquiv M δ).symm
        (pullbackCohomologyEquiv f rfl (tensorBimoduleObj M (pathChainBimodule B a (f y) R)) x) :=
  (rfl)

end DGLocalSystem

end TauCeti
