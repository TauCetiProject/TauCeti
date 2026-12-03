/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Module.Right.Regular
public import TauCeti.AlgebraicTopology.DGLocalSystem.Aspherical
public import TauCeti.AlgebraicTopology.DGLocalSystem.Homology
public import Mathlib.RepresentationTheory.Intertwining

/-!
# The regular DG local system of an aspherical space

The chains `C_*(Ω_a B; R)` on the Moore loops at `a` are a right DG module over themselves, the
regular DG local system at `a`. When `B` is aspherical at `a`, its homology is the group ring
`R[π₁(B, a)]` (`TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv`), and the action of the
fundamental group on it is the left regular representation
(`TauCeti.regularCohomologyRepresentationEquiv`): the right action of a loop of class `g⁻¹`
becomes left multiplication by `g` after inverting the group elements.

## Main definitions

* `TauCeti.regularCohomologyRepresentationEquiv`: the homology of the regular DG local system of
  an aspherical space is the left regular representation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra
open scoped Topology

namespace TauCeti

universe u

variable {B : Type u} [TopologicalSpace B] (R : Type u) [CommRing R]

/-- **The regular DG local system of an aspherical space.** If `π_(n + 2)(B, a)` vanishes for
every `n`, the homology of the chains `C_*(Ω_a B; R)` on the Moore loops, a right DG module over
themselves, is the group ring `R[π₁(B, a)]` with the left regular representation of the
fundamental group. The monomial at `g` corresponds to the class of a loop of class `g⁻¹`
(`TauCeti.regularCohomologyRepresentationEquiv_single`). -/
def regularCohomologyRepresentationEquiv {a : B}
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a)) :
    (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      (DGRightModuleCat.of
        (loopChain_isDGAlgebra B a R).isDGRightModule).isDGRightModule.cohomologyRepresentation :=
  .mk (mapDomainLinearEquiv R R (Equiv.inv _) ≪≫ₗ
      (groupAlgebraLoopChainCohomologyAlgEquiv R hB).toLinearEquiv ≪≫ₗ
      (loopChain_isDGAlgebra B a R).cohomologyEquivRegular) fun g ↦ LinearMap.ext fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single h r =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        Representation.ofMulAction_single, mapDomainLinearEquiv_single,
        AlgEquiv.toLinearEquiv_apply]
      rw [IsDGRightModule.cohomologyRepresentation_apply,
        IsDGAlgebra.cohomologyAction_cohomologyEquivRegular,
        groupAlgebraLoopChainCohomologyAlgEquiv_apply,
        groupAlgebraLoopChainCohomologyAlgEquiv_apply, ← map_mul]
      simp [single_mul_single, mul_inv_rev]

/-- The monomial at `g` corresponds to the class of `g⁻¹` in `H(Ω_a B; R)`. -/
@[simp]
theorem regularCohomologyRepresentationEquiv_single {a : B}
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a)) (g : FundamentalGroup B a) (r : R) :
    regularCohomologyRepresentationEquiv R hB (single g r) =
      (loopChain_isDGAlgebra B a R).cohomologyEquivRegular
        (groupAlgebraToLoopChainCohomology B a R (single g⁻¹ r)) := by
  simp [regularCohomologyRepresentationEquiv]

end TauCeti
