/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice

/-!
# The coarse space of the slice presentation of a locally free level

Let a Lie group `G` act smoothly on a manifold `M` with a coadjoint-equivariant momentum map
`μ : M → 𝔤*`, fix `c ∈ 𝔤*` with coadjoint stabilizer `G_c` and coadjoint orbit `O`, and let `G_c`
act on the level `Z = μ⁻¹(c)` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`).
When `G_c` acts properly and locally freely on `Z`, the reduced space `Z / G_c` is an orbifold,
which need not be a manifold. It is presented by slices: for a map `s : X → Z` whose slice map
`(g, x) ↦ g • s x` is a local homeomorphism `G_c × X → Z`, the pullback of the action groupoid
`G_c ⋉ Z` along `s` has the points of `X` as objects and all the elements `g ∈ G_c` with
`g • s x = s y` as arrows from `x` to `y`, including those acting trivially on the slices.

For slices meeting every orbit, the coarse space of this pullback groupoid, its space of
isomorphism classes, is the orbit space `Z / G_c`
(`CategoryTheory.InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel`). This file
identifies it with the orbit space `μ⁻¹(O) / G` of the preimage of the whole coadjoint orbit, when
`O` is locally closed and `G` is σ-compact: the class of `x` corresponds to the `G`-orbit of `s x`
(`exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For a compact group both conditions hold, since
every coadjoint orbit is closed. So the space presented by the slices of the level is the reduced
space at `c` in either of its two descriptions. The value `c` need not be regular, and no freeness
of the action is assumed.

When every point of a regular level has a discrete stabilizer, countably many such slices exist
(`exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer`); for a proper action their
pullback groupoid is a proper étale Lie groupoid
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`) and the level
form pulled back to them is an invariant symplectic form
(`mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`,
`isSymplectic_mpullback_of_isLocalDiffeomorph_smul`).

## Main results

* `exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction`: for a locally closed
  coadjoint orbit `O`, the coarse space of the slice presentation of the level is `μ⁻¹(O) / G`.
* `exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction_of_compactSpace`: the
  case of a compact group, in which every coadjoint orbit is closed.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific Journal
  of Mathematics 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit).
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The coarse space as the orbit space of the preimage of a coadjoint orbit -/

/-- **The coarse space of the slice presentation is `μ⁻¹(O) / G`.** Let `G` be σ-compact, let the
coadjoint orbit `O` of `c` be locally closed in `𝔤*`, and let `s : X → μ⁻¹(c)` be a map into the
level whose slice map `(g, x) ↦ g • s x` is a local homeomorphism `G_c × X → μ⁻¹(c)` and whose
image meets every orbit of the coadjoint stabilizer `G_c`. Then the coarse space of the pullback of
the action groupoid `G_c ⋉ μ⁻¹(c)` along `s`, its space of isomorphism classes, is homeomorphic to
the orbit space `μ⁻¹(O) / G`, by the homeomorphism sending the class of `x` to the `G`-orbit of
`s x`. The value `c` need not be regular. -/
theorem exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))] [SigmaCompactSpace G]
    (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    {X : Type u} [TopologicalSpace X] {s : X → h.levelSubMulAction c}
    (hs : IsLocalHomeomorph
      fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2)
    (hsurj : ∀ y, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = y) :
    ∃ e : Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c))
        fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
        MulAction.orbitRel.Quotient G (h.orbitPreimageSubMulAction c),
      ∀ x, e (Quotient.mk _ x) = Quotient.mk _
        ⟨(s x : M), h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction (s x).property⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- Compose the identification of the coarse space with `μ⁻¹(c) / G_c` with that of
  -- `μ⁻¹(c) / G_c` with `μ⁻¹(O) / G`.
  obtain ⟨e, he⟩ := InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel hs hsurj
  exact ⟨e.trans (h.levelOrbitRelQuotientHomeomorph c hO), fun x ↦ by
    rw [Homeomorph.trans_apply, he, levelOrbitRelQuotientHomeomorph_mk]⟩

/-- **The coarse space of the slice presentation for a compact group.** Let `G` be compact and let
`s : X → μ⁻¹(c)` be a map into the level whose slice map `(g, x) ↦ g • s x` is a local homeomorphism
`G_c × X → μ⁻¹(c)` and whose image meets every orbit of the coadjoint stabilizer `G_c`. Then the
coarse space of the pullback of the action groupoid `G_c ⋉ μ⁻¹(c)` along `s` is homeomorphic to the
orbit space `μ⁻¹(O) / G` for the coadjoint orbit `O` of `c`, by the homeomorphism sending the class
of `x` to the `G`-orbit of `s x`. The coadjoint orbit `O` is compact, hence closed. -/
theorem exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction_of_compactSpace
    [CompactSpace G] (h : σ.IsEquivariantMomentMap μ)
    {X : Type u} [TopologicalSpace X] {s : X → h.levelSubMulAction c}
    (hs : IsLocalHomeomorph
      fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2)
    (hsurj : ∀ y, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = y) :
    ∃ e : Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c))
        fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
        MulAction.orbitRel.Quotient G (h.orbitPreimageSubMulAction c),
      ∀ x, e (Quotient.mk _ x) = Quotient.mk _
        ⟨(s x : M), h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction (s x).property⟩ := by
  -- The statement does not involve a topology on `𝔤*`; use its module topology.
  let := moduleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))
  have : IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  exact h.exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction
    (Module.Dual.isClosed_range_orbitMap_coadjointRepresentation_of_compactSpace c).isLocallyClosed
    hs hsurj

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
