/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SlicePresentation
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice

/-!
# The coarse space of the slice presentation of a locally free level

Let a Lie group `G` act smoothly and properly by symplectomorphisms on a symplectic manifold
`(M, σ)`, with coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `c` be a regular value of
`μ`. The coadjoint stabilizer `G_c` acts on the level `Z = μ⁻¹(c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`) with discrete, hence finite,
stabilizers, so the reduced space `Z / G_c` is an orbifold rather than a manifold. For a map
`s : X → Z` whose slice map `(g, x) ↦ g • s x` is a local diffeomorphism `G_c × X → Z`, the
pullback of the action groupoid `G_c ⋉ Z` along `s` has the points of `X` as objects and all the
elements `g ∈ G_c` with `g • s x = s y` as arrows from `x` to `y`, including those acting trivially
on the slices. Countably many such slices exist, and the level form pulled back to them is an
invariant symplectic form of the pullback groupoid
(`TauCeti/Geometry/Symplectic/Hamiltonian/Reduction/SlicePresentation.lean`). This file identifies
the space that the pullback groupoid presents.

* **The coarse space is the reduced space.** For slices meeting every orbit, the coarse space of the
  pullback groupoid, its space of isomorphism classes, is homeomorphic to `Z / G_c`, by the map
  sending the class of `x` to the orbit of `s x`. When the coadjoint orbit `O` of `c` is locally
  closed and `G` is σ-compact, it is also homeomorphic to `μ⁻¹(O) / G`, by the map sending the class
  of `x` to the `G`-orbit of `s x`
  (`exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction`).
* **The orbifold presentation.** For suitable countably many slices, the pullback groupoid is a
  proper étale Lie groupoid whose coarse space is `Z / G_c`, and it carries the level form pulled
  back to the slices as an invariant symplectic form (`exists_isProperEtaleGroupoid_slice`). This is
  the counterpart, for a general Hamiltonian action, of the slice presentation of a Delzant
  quotient (`TauCeti.Toric.exists_isProperEtaleGroupoid_slice`).

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. No freeness
of `G_c` on the level and no quotient manifold is used.

## Main results

* `exists_homeomorph_isomorphismClasses_orbitRel_orbitPreimageSubMulAction`: for a locally closed
  coadjoint orbit `O`, the coarse space of the slice presentation is `μ⁻¹(O) / G`.
* `exists_isProperEtaleGroupoid_slice`: a regular level of a proper Hamiltonian action is
  presented by a proper étale Lie groupoid with coarse space `μ⁻¹(c) / G_c` and an invariant
  symplectic form.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific Journal
  of Mathematics 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit).
-/

public section

noncomputable section

open CategoryTheory Module Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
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
    [CompleteSpace E'] [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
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

/-! ### The orbifold presentation of a locally free level -/

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] {n : ℕ} (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-- **A locally free level is presented by a proper étale Lie groupoid.** Let `G` be second
countable and act properly on a Hausdorff second countable manifold `M`, preserving the symplectic
form `σ`, let `c` be a regular value of the equivariant momentum map `μ`, and give the coadjoint
stabilizer `G_c` the Lie group structure `d`. Every point of the level `μ⁻¹(c)` then has a finite
stabilizer. For any model space `F'` with `dim F' + dim G_c = dim μ⁻¹(c)` there are countably many
slices `s : Σ z : S, U z → μ⁻¹(c)`, with `U z` open in `F'`, whose slice map `(g, x) ↦ g • s x` is a
smooth local diffeomorphism `G_c × (Σ z : S, U z) → μ⁻¹(c)`, such that the pullback of the action
groupoid `G_c ⋉ μ⁻¹(c)` along `s`, with the charts of the objects pulled back to its arrows along
the source,

* is a proper étale Lie groupoid;
* has coarse space homeomorphic to the reduced space `μ⁻¹(c) / G_c`, by the map sending the class
  of `x` to the orbit of `s x`;
* carries the level form pulled back to the slices, `(i ∘ s)^* σ` for the inclusion `i` of the
  level, as an invariant form;
* and `(i ∘ s)^* σ` is a symplectic form on the space of objects.

Its arrows from `x` to `y` are all the elements `g ∈ G_c` with `g • s x = s y`, so its isotropy
groups are the finite stabilizers of the points of the level. -/
theorem exists_isProperEtaleGroupoid_slice [T2Space M] [SecondCountableTopology M]
    [SecondCountableTopology G] [ProperSMul G M] (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {F' : Type u} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hF' : finrank ℝ F' + finrank ℝ F = n) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
      (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∃ (S : Set (h.levelSubMulAction c)) (_ : S.Countable) (U : S → Opens F')
      (s : (Σ z : S, U z) → h.levelSubMulAction c)
      (hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, F')) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × (Σ z : S, U z) ↦
          p.1 • s p.2)),
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := F')
      letI : IsManifold 𝓘(ℝ, F') ∞ (Quiver.Total (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, F') 𝓘(ℝ, F')
        (InducedCategory (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x)) ∧
      (∃ e : Quotient (isIsomorphicSetoid (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c))
          fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
          MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c),
        ∀ x, e (Quotient.mk _ x) = Quotient.mk _ (s x)) ∧
      SmoothForm.mpullback (fun x ↦ (s x : M))
          ((h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff.comp
            (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ ∈
        TauCeti.Quiver.invariantForms 𝓘(ℝ, F') 𝓘(ℝ, F')
          ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
          (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 ∧
      IsSymplectic (SmoothForm.mpullback (fun x ↦ (s x : M))
        ((h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff.comp
          (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
  have : ContinuousSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (h.levelSubMulAction c) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, Fin n → ℝ)) ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SecondCountableTopology ((Lie.coadjointRepresentation ℝ I G).stabilizer c) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (h.levelSubMulAction c) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := h.properSMul_levelSubMulAction (c := c)
  -- At a regular value of the momentum map of a symplectic form, the stabilizers are discrete.
  have hfree (z : h.levelSubMulAction c) : DiscreteTopology (MulAction.stabilizer G (z : M)) :=
    (h.discreteTopology_stabilizer_levelSubMulAction_iff z).1
      ((h.differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction
        (hσ.isNondegenerate.nondegenerate_bilinFormAt (z : M))).1
        (hreg z (h.mem_levelSubMulAction.1 z.property)))
  obtain ⟨S, hS, U, s, hs, hsurj⟩ :=
    h.exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer hreg hn d hfree hF'
  have := hS.to_subtype
  exact ⟨S, hS, U, s, hs, InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hs,
    InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel hs.isLocalHomeomorph hsurj,
    h.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hreg hn d hG hs,
    h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul hreg hn d hσ hs⟩

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
