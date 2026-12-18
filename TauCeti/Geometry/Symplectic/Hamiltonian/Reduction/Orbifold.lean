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
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The orbifold presentation of a locally free reduced space

Let a second countable Lie group `G` act smoothly and properly by symplectomorphisms on a second
countable symplectic manifold `(M, σ)`, with coadjoint-equivariant moment map
`μ : M → 𝔤*`, and let `c` be a regular value of `μ`. The coadjoint stabilizer `G_c` then acts on
the level `Z = μ⁻¹(c)` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`) locally
freely, with finite but possibly nontrivial and possibly ineffective stabilizers, so the reduced
space `Z / G_c` is an orbifold. This file assembles its presentation by a proper étale Lie groupoid.

For a map `s : X → Z` whose slice map `(g, x) ↦ g • s x` is a local homeomorphism `G_c × X → Z`,
the pullback of the action groupoid `G_c ⋉ Z` along `s`,
`CategoryTheory.InducedCategory (ActionCategory G_c Z) s`, has the points of `X` as objects and
all the elements `g ∈ G_c` with `g • s x = s y` as arrows from `x` to `y`.

* **The coarse space is the reduced space.** When every orbit of `G_c` meets the image of `s`,
  the coarse space of this groupoid, its space of isomorphism classes, is homeomorphic to `Z / G_c`
  by the map sending the class of `x` to the orbit of `s x`
  (`CategoryTheory.InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel`). Through
  orbit reduction (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelOrbitRelQuotientHomeomorph`)
  it is therefore also homeomorphic to the orbit reduced space `μ⁻¹(O) / G` at the coadjoint orbit
  `O` of `c` when `O` is locally closed
  (`exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction`), as it is for every compact
  group (`exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction_of_compactSpace`).
* **The presentation.** Countably many slices `s : Σ z : S, U z → Z` sweep out the level, and the
  pullback groupoid along them is a proper étale Lie groupoid with coarse space `Z / G_c`, carrying
  the level form pulled back to the slices as an invariant symplectic form
  (`exists_isProperEtaleGroupoid_slice`). Local freeness is not a separate hypothesis: at a point
  of a regular level of a symplectic form the stabilizer is discrete
  (`TauCeti.SmoothTwoForm.IsMomentMap.differential_surjective_iff_discreteTopology_stabilizer`).

Every element of `G_c` carrying one slice point to another is an arrow, including those acting
trivially on the slices, so the isotropy groups of the presentation are the full stabilizers of
the points of the level. For instance, for the circle acting on `ℂ²` with weights `(2, 2)` they
are all `ℤ / 2`. No freeness of the action and no quotient manifold is used. The Delzant quotient
of a simple polytope is the toric instance (`TauCeti.Toric.exists_isProperEtaleGroupoid_slice`).

The slices are modelled on a space `F'` in the universe of `M`, so that the coarse space of the
pullback groupoid, a quotient of its objects, can be compared with the orbit space of the level.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction`,
  `exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction_of_compactSpace`: the coarse
  space of the slice presentation of a level is the orbit reduced space `μ⁻¹(O) / G` for a
  locally closed coadjoint orbit `O`, in particular for a compact group.
* `exists_isProperEtaleGroupoid_slice`: the reduced space of a regular level of a proper
  Hamiltonian action is presented by a proper étale Lie groupoid with coarse space `μ⁻¹(c) / G_c`
  and an invariant symplectic form.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
-/

public section

noncomputable section

open CategoryTheory Module MulAction Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The coarse space -/

section Coarse

variable {X : Type u} [TopologicalSpace X]

/-- **The coarse space of the slice presentation is the orbit reduced space.** Let `G` be a
σ-compact Lie group, let the coadjoint orbit `O` of `c` be locally closed in `𝔤*`, and let
`s : X → μ⁻¹(c)` be a map into the level whose slice map `(g, x) ↦ g • s x` is a local
homeomorphism `G_c × X → μ⁻¹(c)` and whose image meets every orbit of `G_c`. Then the coarse space
of the pullback of the action groupoid `G_c ⋉ μ⁻¹(c)` along `s` is homeomorphic to the orbit reduced
space `μ⁻¹(O) / G`, by the homeomorphism sending the class of `x` to the `G`-orbit of `s x`. -/
theorem exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))] [SigmaCompactSpace G]
    (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    {s : X → h.levelSubMulAction c}
    (hs : IsLocalHomeomorph fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦
      p.1 • s p.2)
    (hsurj : ∀ y, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = y) :
    ∃ e : Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)) fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
        orbitRel.Quotient G (h.orbitPreimageSubMulAction c),
      ∀ x, e (Quotient.mk _ x) = Quotient.mk _
        ⟨(s x : M), h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction (s x).property⟩ := by
  -- `G_c` acts on the level by restricting the continuous action of `G` on `M`. Compose the
  -- identification of the coarse space with `μ⁻¹(c) / G_c` with orbit reduction.
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  obtain ⟨e, he⟩ := InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel hs hsurj
  exact ⟨e.trans (h.levelOrbitRelQuotientHomeomorph c hO), fun x ↦ by
    rw [Homeomorph.trans_apply, he, levelOrbitRelQuotientHomeomorph_mk]⟩

/-- **The coarse space of the slice presentation for a compact group.** Let `G` be a compact Lie
group and let `s : X → μ⁻¹(c)` be a map into the level whose slice map `(g, x) ↦ g • s x` is a local
homeomorphism `G_c × X → μ⁻¹(c)` and whose image meets every orbit of `G_c`. Then the coarse space
of the pullback of the action groupoid `G_c ⋉ μ⁻¹(c)` along `s` is homeomorphic to the orbit reduced
space `μ⁻¹(O) / G` at the coadjoint orbit `O` of `c`, by the homeomorphism sending the class of `x`
to the `G`-orbit of `s x`. The coadjoint orbit `O` is compact, hence closed. -/
theorem exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction_of_compactSpace
    [CompactSpace G] (h : σ.IsEquivariantMomentMap μ)
    {s : X → h.levelSubMulAction c}
    (hs : IsLocalHomeomorph fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦
      p.1 • s p.2)
    (hsurj : ∀ y, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = y) :
    ∃ e : Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)) fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
        orbitRel.Quotient G (h.orbitPreimageSubMulAction c),
      ∀ x, e (Quotient.mk _ x) = Quotient.mk _
        ⟨(s x : M), h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction (s x).property⟩ := by
  -- The statement does not involve a topology on `𝔤*`; use its module topology.
  let := moduleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))
  have : IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have : T2Space (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ModuleTopology.t2Space (Module.finBasis ℝ _)
  refine h.exists_homeomorph_isomorphismClasses_orbitPreimageSubMulAction
    (IsClosed.isLocallyClosed (IsCompact.isClosed ?_)) hs hsurj
  rw [Representation.range_orbitMap]
  exact isCompact_range (Lie.continuous_coadjointRepresentation_apply.comp
    (continuous_id.prodMk continuous_const))

end Coarse

/-! ### The proper étale presentation -/

variable [I'.Boundaryless] {n : ℕ}
  (h : σ.IsEquivariantMomentMap μ)
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

/-- **The reduced space of a regular level is presented as a symplectic orbifold.** Let a second
countable Lie group `G` act smoothly and properly on a second countable manifold `M` (which is
then Hausdorff), preserving a symplectic form `σ`, with equivariant moment map `μ`, let `c` be a
regular value of `μ`, and give the coadjoint stabilizer `G_c` the Lie group structure `d`. For any
model space `F'` in the universe of `M` with `dim F' + dim G_c = dim μ⁻¹(c)` there are countably
many slices `s : Σ z : S, U z → μ⁻¹(c)`, modelled on open subsets of `F'`, whose slice map
`(g, x) ↦ g • s x` is a smooth local diffeomorphism `G_c × (Σ z : S, U z) → μ⁻¹(c)`, such that the
pullback of the action groupoid `G_c ⋉ μ⁻¹(c)` along `s`, with the charts of the objects pulled
back to its arrows along the source,

* is a proper étale Lie groupoid;
* has coarse space homeomorphic to the reduced space `μ⁻¹(c) / G_c`, by the map sending the class
  of `x` to the orbit of `s x`;
* carries the level form pulled back to the slices, `(i ∘ s)^* σ` for the inclusion `i` of the
  level, as an invariant form;
* and `(i ∘ s)^* σ` is a symplectic form on the space of objects.

Its arrows from `x` to `y` are all the elements `g ∈ G_c` with `g • s x = s y`, so its isotropy
groups are the stabilizers of the points of the level, which are finite since `c` is regular. -/
theorem exists_isProperEtaleGroupoid_slice [SecondCountableTopology G]
    [SecondCountableTopology M] [ProperSMul G M] (hσ : σ.IsSymplectic)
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
            (h.levelSubMulAction c)) fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, F') 𝓘(ℝ, F')
        (InducedCategory (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)) fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x)) ∧
      (∃ e : Quotient (isIsomorphicSetoid (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c)) fun x : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (s x))) ≃ₜ
          orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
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
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
  have := h.properSMul_levelSubMulAction (c := c)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- A proper action of a Hausdorff group has a Hausdorff space.
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : SecondCountableTopology ((Lie.coadjointRepresentation ℝ I G).stabilizer c) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (h.levelSubMulAction c) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  -- At a point of a regular level of a symplectic form the stabilizer is discrete.
  have hfree (z : h.levelSubMulAction c) : DiscreteTopology (MulAction.stabilizer G (z : M)) :=
    (h.toIsMomentMap.differential_surjective_iff_discreteTopology_stabilizer
      (hσ.isNondegenerate.nondegenerate_bilinFormAt (z : M))).1
      (hreg z (h.mem_levelSubMulAction.1 z.property))
  obtain ⟨S, hS, U, s, hs, hsurj⟩ :=
    h.exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer hreg hn d hfree hF'
  have := hS.to_subtype
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact ⟨S, hS, U, s, hs, InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hs,
    InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel hs.isLocalHomeomorph hsurj,
    h.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hreg hn d hG hs,
    h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul hreg hn d hσ hs⟩

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
