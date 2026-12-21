/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Basic

/-!
# The homology of a DG local system as a representation of the fundamental group

Let `𝓕` be a DG local system on a pointed space `(B, b)`, a right DG module over the chain algebra
`C_*(Ω_b B; R)` of the Moore loops. Its homology `H(𝓕)` is a right module over the homology
`H(C_*(Ω_b B; R))`, whose degree-zero part `H₀(Ω_b B; R)` is the group ring `R[π₁(B, b)]`. So the
fundamental group acts on `H(𝓕)`: this is the homology of `𝓕` as a classical local system, the
kind of coefficients `H_q(𝓕)` that appear on the second page of the index spectral sequence of a
twisted complex. The action is on the total homology `H(𝓕)`, the internal direct sum of the
`H_q(𝓕)` (`TauCeti.IsDGRightModule.isInternal_cohomologyGrading`). The group ring sits in degree
zero of `H(C_*(Ω_b B; R))`, so the action preserves degrees and restricts to each `H_q(𝓕)`
(`TauCeti.IsDGRightModule.cohomologyGradingRepresentation`). Through the grading
bridge `C^{-q} = C_q`, the homological degree `q` is the cohomological degree `-q`.

The degree-zero part enters through the algebra map
`TauCeti.groupAlgebraToLoopChainCohomology : R[π₁(B, b)] → H(C_*(Ω_b B; R))`, the inverse of
`TauCeti.loopZeroChainToGroupAlgebra` on classes of zero chains: the class of the point chain of a
Moore loop `γ` is the basis element `MooreLoopSpace.fundamentalGroupHom b γ`. A class `g` of the
fundamental group acts on `H(𝓕)` as the group ring element `g⁻¹` does from the right
(`TauCeti.IsDGRightModule.cohomologyRepresentation`), the convention of
`TauCeti.DGRightModuleCat.IsConcentratedInDegreeZero.representation`, so that the inverse of the
class of `γ` acts as the point chain of `γ`
(`TauCeti.IsDGRightModule.cohomologyRepresentation_fundamentalGroupHom_inv_apply`). So a group ring
element `∑ u_g g` acts as `∑ u_g ρ(g⁻¹)`, with `ρ` the representation
(`TauCeti.IsDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology`), and when `ρ` is
trivial, as multiplication by its augmentation `∑ u_g`
(`TauCeti.IsDGRightModule.cohomologyAction_groupAlgebraToLoopChainCohomology_of_isTrivial`).

The DG local system is given here unbundled, as a DG right module structure `hM` on a graded
module `ℳ` with differential `dM`, as in `TauCeti.RankOneLocalSystem.twistedCochainComplexIso`.

A morphism of DG local systems induces an equivariant map on homology
(`TauCeti.DGRightModuleHom.cohomologyMap_cohomologyRepresentation`), so a quasi-isomorphism is an
equivalence of the representations
(`TauCeti.DGRightModuleCat.IsQuasiIso.cohomologyRepresentationEquiv`). In each degree it is an
intertwining map of the representations on `H^p`
(`TauCeti.DGRightModuleCat.cohomologyGradingIntertwiningMap`), functorially.

## Main definitions

* `TauCeti.IsDGRightModule.cohomologyRepresentation`: the representation of `π₁(B, b)` on the
  homology of a DG local system.
* `TauCeti.IsDGRightModule.cohomologyGradingRepresentation`: its restriction to the homology in a
  single degree.
* `TauCeti.IsDGRightModule.cohomologyGradingRepresentationEquivOfForallNe`: when the homology
  vanishes outside one degree, the homology in that degree is all of it, as a representation.
* `TauCeti.DGRightModuleCat.IsQuasiIso.cohomologyRepresentationEquiv`: the equivalence of
  representations given by a quasi-isomorphism of DG local systems.
* `TauCeti.DGRightModuleCat.cohomologyGradingIntertwiningMap`: the intertwining map of the
  representations on `H^p` induced by a morphism of DG local systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.4 and 2.3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 2 and 4.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

universe u uM

section Representation

variable {B : Type u} [TopologicalSpace B] {b : B} {R : Type u} [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M] [Module (loopChainAlgebra B b R)ᵐᵒᵖ M]
  [IsScalarTower R (loopChainAlgebra B b R)ᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul
    (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece ℳ]
  {dM : M →ₗ[R] M}

namespace IsDGRightModule

/-- **The representation of the fundamental group on the homology of a DG local system**: a class
`g` acts on `H(𝓕)` as the group ring element `g⁻¹` does from the right, through
`groupAlgebraToLoopChainCohomology`. So the inverse of the class of a Moore loop `γ` acts as the
point chain of `γ` (`cohomologyRepresentation_fundamentalGroupHom_inv_apply`). -/
def cohomologyRepresentation (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM) :
    Representation R (FundamentalGroup B b) hM.Cohomology :=
  (MulEquiv.opOp (Module.End R hM.Cohomology)).symm.toMonoidHom.comp <|
    (((hM.cohomologyAction.comp (groupAlgebraToLoopChainCohomology B b R)).toMonoidHom.comp
      (MonoidAlgebra.of R _)).op.comp (MulEquiv.inv' (FundamentalGroup B b)).toMonoidHom)

variable (hM : IsDGRightModule (loopChain_isDGAlgebra B b R) ℳ dM)

/-- A class `g` acts as the group ring element `g⁻¹` does from the right. -/
theorem cohomologyRepresentation_apply (g : FundamentalGroup B b) :
    hM.cohomologyRepresentation g = (hM.cohomologyAction
      (groupAlgebraToLoopChainCohomology B b R (MonoidAlgebra.of R _ g⁻¹))).unop :=
  (rfl)

/-- The inverse of the class of a Moore loop `γ` acts as the class of `γ` in the group ring does
from the right. -/
theorem cohomologyRepresentation_fundamentalGroupHom_inv (γ : MooreLoopSpace B b) :
    hM.cohomologyRepresentation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ =
      (hM.cohomologyAction (groupAlgebraToLoopChainCohomology B b R
        (MonoidAlgebra.of R _ (MooreLoopSpace.fundamentalGroupHom b γ)))).unop := by
  rw [cohomologyRepresentation_apply, inv_inv]

/-- The inverse of the class of a Moore loop `γ` acts on homology as the point chain of `γ`. -/
theorem cohomologyRepresentation_fundamentalGroupHom_inv_apply (γ : MooreLoopSpace B b)
    (x : hM.Cohomology) :
    hM.cohomologyRepresentation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ x =
      op (⟨cubicalChainPoint (MooreLoopSpace B b) R γ,
        (loopChain_isDGAlgebra B b R).mem_cycles.mpr
          (cubicalChainDifferential_cubicalChainPoint γ)⟩ :
          (loopChain_isDGAlgebra B b R).cycles) • x := by
  rw [cohomologyRepresentation_fundamentalGroupHom_inv,
    groupAlgebraToLoopChainCohomology_of_fundamentalGroupHom, cohomologyAction_mk]

/-- **A group ring element acts through the representation of the fundamental group**: an element
`u = ∑ u_g g` of `R[π₁(B, b)]` acts on `H(𝓕)` from the right as `∑ u_g ρ(g⁻¹)`, with `ρ` the
representation `cohomologyRepresentation`. -/
-- The right-hand side is a `Finsupp.linearCombination` rather than an explicit sum of scalar
-- multiples: synthesizing the scalar action of `R` on `H(𝓕)` directly exceeds the instance budget.
theorem cohomologyAction_groupAlgebraToLoopChainCohomology
    (u : MonoidAlgebra R (FundamentalGroup B b)) (x : hM.Cohomology) :
    (hM.cohomologyAction (groupAlgebraToLoopChainCohomology B b R u)).unop x =
      Finsupp.linearCombination R (fun g ↦ hM.cohomologyRepresentation g⁻¹ x) u.coeff := by
  simp_rw [cohomologyRepresentation_apply, inv_inv]
  rw [← AlgHom.comp_apply, MonoidAlgebra.lift_unique]
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

/-- **Under trivial monodromy the group ring acts through the augmentation**: when the fundamental
group acts trivially on `H(𝓕)`, an element `u = ∑ u_g g` of `R[π₁(B, b)]` acts on `H(𝓕)` as
multiplication by its augmentation `∑ u_g`. -/
theorem cohomologyAction_groupAlgebraToLoopChainCohomology_of_isTrivial
    [hM.cohomologyRepresentation.IsTrivial] (u : MonoidAlgebra R (FundamentalGroup B b))
    (x : hM.Cohomology) :
    (hM.cohomologyAction (groupAlgebraToLoopChainCohomology B b R u)).unop x =
      MonoidAlgebra.augmentation R (FundamentalGroup B b) u • x := by
  rw [cohomologyAction_groupAlgebraToLoopChainCohomology,
    MonoidAlgebra.augmentation_eq_sum_coeff, Finset.sum_smul, Finsupp.linearCombination_apply,
    Finsupp.sum]
  simp only [Representation.isTrivial_apply]

/-- The fundamental group preserves the degrees of the homology of a DG local system. -/
theorem cohomologyRepresentation_apply_mem_cohomologyGrading (g : FundamentalGroup B b) {p : ℤ}
    {x : hM.Cohomology} (hx : x ∈ hM.cohomologyGrading p) :
    hM.cohomologyRepresentation g x ∈ hM.cohomologyGrading p := by
  rw [cohomologyRepresentation_apply]
  simpa only [add_zero] using hM.cohomologyAction_apply_mem_cohomologyGrading
    (groupAlgebraToLoopChainCohomology_mem_cohomologyGrading_zero B b R _) hx

/-- **The homology of a DG local system in a single degree** as a representation of the
fundamental group: the restriction of the representation on `H(𝓕)` to the classes of
cohomological degree `p`. In the homological grading of the source this is `H_q(𝓕)` for
`q = -p`. -/
def cohomologyGradingRepresentation (p : ℤ) :
    Representation R (FundamentalGroup B b) (hM.cohomologyGrading p) :=
  hM.cohomologyRepresentation.subrepresentation _ fun g _ ↦
    hM.cohomologyRepresentation_apply_mem_cohomologyGrading g

/-- A fundamental-group element acts on a class of degree `p` as it does on `H(𝓕)`. -/
@[simp]
theorem coe_cohomologyGradingRepresentation_apply (p : ℤ) (g : FundamentalGroup B b)
    (x : hM.cohomologyGrading p) :
    (hM.cohomologyGradingRepresentation p g x : hM.Cohomology) = hM.cohomologyRepresentation g x :=
  (rfl)

/-- **Homology concentrated in one degree, as a representation**: if the homology of a DG local
system vanishes in every degree but `p`, the inclusion of its homology in degree `p` is an
equivalence onto all of its homology, as representations of the fundamental group. -/
def cohomologyGradingRepresentationEquivOfForallNe {p : ℤ}
    (hp : ∀ q ≠ p, hM.cohomologyGrading q = ⊥) :
    (hM.cohomologyGradingRepresentation p).Equiv hM.cohomologyRepresentation :=
  .mk ((LinearEquiv.ofEq _ _ (hM.cohomologyGrading_eq_top_of_forall_ne hp)).trans
      Submodule.topEquiv) fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [coe_cohomologyGradingRepresentation_apply]

/-- The equivalence `cohomologyGradingRepresentationEquivOfForallNe` is the inclusion. -/
@[simp]
theorem cohomologyGradingRepresentationEquivOfForallNe_apply {p : ℤ}
    (hp : ∀ q ≠ p, hM.cohomologyGrading q = ⊥) (x : hM.cohomologyGrading p) :
    hM.cohomologyGradingRepresentationEquivOfForallNe hp x = x :=
  (rfl)

end IsDGRightModule

end Representation

section Morphism

variable {B : Type u} [TopologicalSpace B] {b : B} {R : Type u} [CommRing R]
  {M N P : DGLocalSystem.{uM} B b R}

namespace DGRightModuleHom

/-- **The map induced on homology by a morphism of DG local systems is equivariant** for the
representations of the fundamental group. -/
theorem cohomologyMap_cohomologyRepresentation (f : M ⟶ N) (g : FundamentalGroup B b)
    (x : M.isDGRightModule.Cohomology) :
    DGRightModuleHom.cohomologyMap f (M.isDGRightModule.cohomologyRepresentation g x) =
      N.isDGRightModule.cohomologyRepresentation g (DGRightModuleHom.cohomologyMap f x) := by
  rw [IsDGRightModule.cohomologyRepresentation_apply,
    IsDGRightModule.cohomologyRepresentation_apply]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    (groupAlgebraToLoopChainCohomology B b R (MonoidAlgebra.of R _ g⁻¹))
  rw [← hz, IsDGRightModule.cohomologyAction_mk, IsDGRightModule.cohomologyAction_mk,
    ← unop_op z, ← M.isDGRightModule.op_quotientMk_smul, ← N.isDGRightModule.op_quotientMk_smul,
    LinearMap.map_smul]

end DGRightModuleHom

namespace DGRightModuleCat

open CategoryTheory

/-- The map induced on `H^p` by a morphism of DG local systems, as an intertwining map of the
representations of the fundamental group. -/
noncomputable def cohomologyGradingIntertwiningMap (f : M ⟶ N) (p : ℤ) :
    (M.isDGRightModule.cohomologyGradingRepresentation p).IntertwiningMap
      (N.isDGRightModule.cohomologyGradingRepresentation p) where
  toLinearMap := DGRightModuleHom.cohomologyGradingMap f p
  isIntertwining' g := LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DGRightModuleHom.coe_cohomologyGradingMap_apply,
      IsDGRightModule.coe_cohomologyGradingRepresentation_apply,
      IsDGRightModule.coe_cohomologyGradingRepresentation_apply,
      DGRightModuleHom.coe_cohomologyGradingMap_apply]
    exact DGRightModuleHom.cohomologyMap_cohomologyRepresentation f g v

@[simp]
theorem cohomologyGradingIntertwiningMap_apply (f : M ⟶ N) (p : ℤ)
    (v : M.isDGRightModule.cohomologyGrading p) :
    cohomologyGradingIntertwiningMap f p v = DGRightModuleHom.cohomologyGradingMap f p v :=
  (rfl)

@[simp]
theorem cohomologyGradingIntertwiningMap_id (p : ℤ) :
    cohomologyGradingIntertwiningMap (𝟙 M) p = .id _ :=
  -- The underlying linear maps are those of `DGRightModuleHom.cohomologyGradingMap`.
  Representation.IntertwiningMap.ext
    (DGRightModuleHom.cohomologyGradingMap_id (hM := M.isDGRightModule) p)

@[simp]
theorem cohomologyGradingIntertwiningMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℤ) :
    cohomologyGradingIntertwiningMap (f ≫ g) p =
      (cohomologyGradingIntertwiningMap g p).comp (cohomologyGradingIntertwiningMap f p) :=
  Representation.IntertwiningMap.ext (DGRightModuleHom.cohomologyGradingMap_comp g f p)

end DGRightModuleCat

/-- **A quasi-isomorphism of DG local systems is an equivalence of the representations** of the
fundamental group on their homologies. -/
def DGRightModuleCat.IsQuasiIso.cohomologyRepresentationEquiv {f : M ⟶ N}
    (hf : DGRightModuleCat.IsQuasiIso f) :
    Representation.Equiv M.isDGRightModule.cohomologyRepresentation
      N.isDGRightModule.cohomologyRepresentation :=
  .mk (LinearEquiv.ofBijective
      { toFun := DGRightModuleHom.cohomologyMap f
        map_add' := map_add _
        map_smul' := DGRightModuleHom.cohomologyMap_smul f }
      ((DGRightModuleHom.isQuasiIso_iff f).1 hf))
    fun g ↦ LinearMap.ext fun x ↦ DGRightModuleHom.cohomologyMap_cohomologyRepresentation f g x

/-- The equivalence of representations given by a quasi-isomorphism is its map on homology. -/
@[simp]
theorem DGRightModuleCat.IsQuasiIso.cohomologyRepresentationEquiv_apply {f : M ⟶ N}
    (hf : DGRightModuleCat.IsQuasiIso f) (x : M.isDGRightModule.Cohomology) :
    hf.cohomologyRepresentationEquiv x = DGRightModuleHom.cohomologyMap f x :=
  (rfl)

end Morphism

end TauCeti
