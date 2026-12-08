/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.InvariantForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace

/-!
# The level form as an invariant form of the action groupoid of a level

Let a Lie group `G` act smoothly by symplectomorphisms on a manifold `M` with a two-form `σ`, with
coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c` be a regular value of `μ`, and let the
coadjoint stabilizer `G_c` act on the level `Z = μ⁻¹(c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`), a smooth manifold with
inclusion `i : Z → M`. When `G_c` acts on `Z` only locally freely, with finite but possibly
nontrivial and possibly ineffective stabilizers, the reduced space `Z / G_c` is presented by the
action groupoid `G_c ⋉ Z` rather than by a manifold, and the reduced symplectic form is to be an
invariant form of a presentation: a form `φ` on the objects with `s^* φ = t^* φ` on the arrows
(`TauCeti.Quiver.invariantForms`).

This file shows that the level form `i^* σ`, read on the objects of the Lie action groupoid
`G_c ⋉ Z` (with the product atlas of labels and sources on its arrows), is such an invariant form
(`mpullback_objectDiffeomorph_mpullback_coe_levelSubMulAction_mem_invariantForms`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). By the characterization of the invariant forms
of a Lie action groupoid
(`mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`, in the
namespace `TauCeti.ActionGroupoid`) this needs two facts about the level form: it is invariant
under `G_c`, because `G` preserves `σ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_mpullback_coe_levelSubMulAction`),
and it vanishes on the orbit directions of `G_c`, because `σ(ξ_M, u) = ⟨dμ u, ξ⟩` vanishes for `u`
tangent to the level
(`mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent`, in the same namespace).
Neither freeness nor local freeness of the action, nor nondegeneracy of `σ`, is used; every element
of `G_c` is an arrow, including those acting trivially on `Z`.

The level form is closed when `σ` is (`TauCeti.SmoothForm.IsClosed.mpullback`), and where `σ` is
nondegenerate its null directions at each point are exactly the orbit directions of `G_c`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.ker_bilinFormAt_mpullback_coe_levelSubMulAction`):
transversally to the orbits of `G_c ⋉ Z` it is nondegenerate. Any smooth functor from another
presentation into `G_c ⋉ Z`, such as the inclusion of a family of slices, pulls it back to an
invariant form of that presentation (`Prefunctor.mpullback_mem_invariantForms`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (differential forms on a presenting
  groupoid).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff TauCeti.ActionGroupoid
open TauCeti.ActionGroupoid
  (mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero)

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-- **The level form is an invariant form of the action groupoid of the level.** Let `G` preserve
`σ`, let `c` be a regular value of the equivariant moment map `μ`, and give the coadjoint
stabilizer `G_c` the Lie group structure `d`. Then the level form `i^* σ` on `Z = μ⁻¹(c)`, read on
the objects of the Lie action groupoid `G_c ⋉ Z`, is invariant: its pullbacks along the source and
the target of the arrows agree. -/
theorem mpullback_objectDiffeomorph_mpullback_coe_levelSubMulAction_mem_invariantForms
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    SmoothForm.mpullback
        (ActionGroupoid.objectDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c))
        (ActionGroupoid.objectDiffeomorph 𝓘(ℝ, Fin n → ℝ) ∞ _ _).contMDiff
        (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ) ∈
      Quiver.invariantForms 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, F).prod 𝓘(ℝ, Fin n → ℝ))
        (ActionGroupoid.contMDiff_productSource 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) ∞ _ _)
        (ActionGroupoid.contMDiff_productTarget 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) ∞ _ _) ℝ 2 := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  rw [mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero
    (J := 𝓘(ℝ, F))]
  refine ⟨h.mpullback_smul_mpullback_coe_levelSubMulAction hreg hn d hG, fun ξ z v j hj ↦ ?_⟩
  refine h.mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent hreg hn d z v j ?_
  rw [hj, ← InfinitesimalAction.fundamental_apply]
  exact InfinitesimalAction.mem_orbitTangent _ z ξ

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
