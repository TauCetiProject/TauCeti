/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.OrbitSubmersion
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.MomentMap

/-!
# Moment maps along orbit submersions

Let `F : M → P` be an orbit submersion along a homomorphism `χ : G' → G` of Lie groups
(`TauCeti.IsOrbitSubmersion`), so that `G'` acts on `M`, the group `G` acts on `P`, and `F` is
equivariant along `χ`. A map `μ : P → 𝔤*` induces `q ↦ μ (F q) ∘ dχ` from `M` to the dual of the
Lie algebra of `G'`. If `μ` is a coadjoint-equivariant moment map for a two-form `σ` on `P`, this
is one for the pullback `F^* σ`, and the converse holds if `F` is surjective. The form `F^* σ` is
degenerate along the fibres of `F`, on which the kernel of `χ` acts with moment map zero.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_of_isOrbitSubmersion`: the pullback of a
  moment map along an orbit submersion.
* `TauCeti.SmoothTwoForm.isEquivariantMomentMap_mpullback_iff_of_isOrbitSubmersion`: along a
  surjective orbit submersion, `μ` is a moment map exactly when its pullback is.

## References

* Jerrold Marsden and Tudor Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  Chapters 11 and 12 (momentum maps and their equivariance).
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G' M] [ContMDiffSMul I' IM ∞ G' M]
  {σ : SmoothTwoForm IP P} {μ : P → Dual ℝ (GroupLieAlgebra I G)} {χ : G' →* G} {F : M → P}

/-- **Pullback of a moment map along an orbit submersion.** If `μ` is a coadjoint-equivariant moment
map for `σ` and `F` is an orbit submersion along `χ`, then `q ↦ μ (F q) ∘ dχ` is one for `F^* σ`. -/
theorem IsEquivariantMomentMap.mpullback_of_isOrbitSubmersion (h : σ.IsEquivariantMomentMap μ)
    (hF : IsOrbitSubmersion I' I IM IP χ F) :
    IsEquivariantMomentMap (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ)
      fun q ↦ (μ (F q)).comp (χ.groupLieAlgebraMap I' I).toLinearMap := by
  -- `G'` acts on `P` through `χ`, and `F` is equivariant for this action.
  let : MulAction G' P := .compHom P χ
  have : ContMDiffSMul I' IP ∞ G' P := MulAction.contMDiffSMul_compHom hF.contMDiff_hom
  exact (h.comp_monoidHom χ (hF.contMDiff_hom.mdifferentiableAt (by simp)) fun _ _ ↦ rfl).mpullback
    hF.isSubmersion.contMDiff hF.map_smul

/-- **Descent of a moment map along a surjective orbit submersion.** If `F` is a surjective orbit
submersion along `χ`, then `μ` is a coadjoint-equivariant moment map for `σ` exactly when
`q ↦ μ (F q) ∘ dχ` is one for `F^* σ`. -/
theorem isEquivariantMomentMap_mpullback_iff_of_isOrbitSubmersion [IM.Boundaryless]
    (hF : IsOrbitSubmersion I' I IM IP χ F) (hsurj : Surjective F) :
    IsEquivariantMomentMap (SmoothForm.mpullback F hF.isSubmersion.contMDiff σ)
        (fun q ↦ (μ (F q)).comp (χ.groupLieAlgebraMap I' I).toLinearMap) ↔
      σ.IsEquivariantMomentMap μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mpullback_of_isOrbitSubmersion hF⟩
  let : MulAction G' P := .compHom P χ
  have : ContMDiffSMul I' IP ∞ G' P := MulAction.contMDiffSMul_compHom hF.contMDiff_hom
  refine .of_comp_monoidHom χ (hF.contMDiff_hom.mdifferentiableAt (by simp)) (fun _ _ ↦ rfl)
    hF.surjective_hom hF.surjective_groupLieAlgebraMap ?_
  exact h.of_mpullback_eq contMDiff_id hF.isSubmersion.contMDiff
    (LinearMap.congr_fun SmoothForm.mpullback_id _).symm hsurj
    (hF.isSubmersion.surjective_mfderiv (by simp))
    (fun _ _ ↦ rfl) hF.map_smul
    (fun ξ ↦ (hF.isSubmersion.contMDiff_comp_iff hsurj le_rfl).1 (h.contMDiff ξ)) rfl

end TauCeti.SmoothTwoForm
