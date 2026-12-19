/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Bibundle
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Manifold.SliceChart

/-!
# The reduced symplectic form on the slice presentation of a locally free level

Let a Lie group `G` act smoothly by symplectomorphisms on a symplectic manifold `(M, σ)`, with
coadjoint-equivariant moment map `μ : M → 𝔤*`, let `c` be a regular value of `μ`, and let the
coadjoint stabilizer `G_c` act on the level `Z = μ⁻¹(c)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`), a smooth manifold with
inclusion `i : Z → M`. When `G_c` acts on `Z` only locally freely, with finite but possibly
nontrivial and possibly ineffective stabilizers, the reduced space `Z / G_c` is an orbifold. It is
presented by an étale groupoid built from slices: for a map `s : X → Z` whose slice map
`(g, x) ↦ g • s x` is a local diffeomorphism `G_c × X → Z`, the pullback of the action groupoid
`G_c ⋉ Z` along `s`, `CategoryTheory.InducedCategory (ActionCategory G_c Z) s`, has the points of
`X` as objects and the elements `g ∈ G_c` with `g • s x = s y` as arrows from `x` to `y`. For a
proper action it is a proper étale Lie groupoid
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`), and when the
slices meet every orbit its orbit space is `Z / G_c`. Every element of `G_c` carrying one slice
point to another is an arrow, including those acting trivially on the slices.

This file puts the reduced symplectic form on this presentation: it is the level form pulled back
to the slices, `(i ∘ s)^* σ` on `X`.

* **Slices exist.** If every point of `Z` has a discrete stabilizer in `G`, then `G_c` acts
  locally freely on `Z`, and countably many slices `s : Σ z : S, U z → Z`, modelled on any space
  of dimension `dim Z - dim G_c`, sweep out `Z`: their slice map is a local diffeomorphism and
  every orbit meets their image
  (`exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer`).
* **Arrow invariance.** For every such `s`, the form `(i ∘ s)^* σ` is an invariant form of the
  slice presentation: its pullbacks along the source and the target of the arrows agree
  (`mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`). The level form is invariant under
  `G_c` and vanishes on the orbit directions of `G_c`, so it does not see the varying labels of the
  arrows (`CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`).
* **Closedness and nondegeneracy.** The form `(i ∘ s)^* σ` is a symplectic form on `X`
  (`isSymplectic_mpullback_of_isLocalDiffeomorph_smul`): it is closed because `σ` is, and
  nondegenerate because the null directions of the level form are exactly the orbit directions of
  `G_c` (`ker_bilinFormAt_mpullback_coe_levelSubMulAction`), to which the slices are transverse.
* **The reduced form.** The principal bundle `X × G_c` of the slice presentation stands in for
  the orbit projection `Z → Z / G_c`: it projects to the objects `X` by the first projection and
  maps to the level by `(x, t) ↦ t⁻¹ • s x` (`TauCeti.sliceBundleMap`), a local diffeomorphism
  whose fibres are the orbits of the arrows (`TauCeti.isLocalDiffeomorph_sliceBundleMap`,
  `TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`). The form `(i ∘ s)^* σ` is the unique two-form
  on `X` whose pullback along the first projection is the pullback of the level form `i^* σ` along
  the map to the level, and it is symplectic and invariant under the arrows
  (`existsUnique_isSymplectic_mem_invariantForms_mpullback_fst_eq`). This is the
  locally free counterpart of the Marsden–Weinstein–Meyer theorem
  (`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`), whose identity
  `π^* ω_red = i^* σ` it replaces when `G_c` acts with finite stabilizers.
* **The Morita bibundle.** The principal bundle `X × G_c` carries the actions of the slice
  presentation and of the action groupoid `G_c ⋉ Z`, the latter by `(x, t) ↦ (x, t k⁻¹)` for the
  arrow labelled `k`. When the slices meet every orbit, both are principal Lie groupoid actions
  (`isPrincipalLieGroupoidAction_inducedActionCategoryProd_and_actionCategoryProd`): the arrows of
  the slice presentation act principally over the map `(x, t) ↦ t⁻¹ • s x` to the level, and
  `G_c ⋉ Z` acts principally over the projection to the slices. The two actions commute
  (`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`), `G_c ⋉ Z` acts smoothly
  (`TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap`), and the arrows of the slice
  presentation act smoothly when `G_c` acts properly on `Z`
  (`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). For a proper action these are the
  ingredients of the Morita bibundle between the slice presentation and `G_c ⋉ Z`. The arrow of
  the slice presentation carrying `(x, t)` to `(x', t')` is the element `t' t⁻¹ ∈ G_c`, which
  carries `s x` to `s x'`. The two maps out of `X × G_c` in the identity of the previous item are
  the two anchors of these actions: the reduced form on `X` and the level form on `Z` pull back to
  the same form on `X × G_c`.

* **Equivariant maps into a level.** The same holds without coadjoint equivariance, for the whole
  group `G` and any smooth `G`-equivariant map `f : P → M` into a level of a moment map `μ` for
  the fundamental vector fields, such as the inclusion of a level on which `G` acts: the form
  `f^* σ` vanishes on the orbit directions of `P`
  (`TauCeti.SmoothTwoForm.IsMomentMap.mpullback_apply_eq_zero_of_mem_orbitTangent`), so for every
  family of slices `s` of `P` the form `(f ∘ s)^* σ` is an invariant form of the slice
  presentation along `s` (`IsMomentMap.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`
  in the namespace `TauCeti.SmoothTwoForm`).

The declarations named without a namespace above are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`. No freeness
of `G_c` on the level and no quotient manifold is used. A single slice through a locally free
point, with the linear action of its finite stabilizer, is the orbifold chart
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_slice_isSymplectic_mpullback`; the
presentation here glues all such charts at once, through all the arrows between them.

## Main results

* `exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer`: countably many slices
  sweep out a level with discrete stabilizers.
* `mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`: the level form on the slices is an
  invariant form of the slice presentation.
* `isSymplectic_mpullback_of_isLocalDiffeomorph_smul`: it is symplectic.
* `existsUnique_isSymplectic_mem_invariantForms_mpullback_fst_eq`: it is the unique
  form on the slices whose pullback to the principal bundle of the presentation is the pullback of
  the level form.
* `isPrincipalLieGroupoidAction_inducedActionCategoryProd_and_actionCategoryProd`: the actions of
  the slice presentation and of `G_c ⋉ Z` on the principal bundle are principal Lie groupoid
  actions.
* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_apply_eq_zero_of_mem_orbitTangent`: a form pulled
  back from `σ` along an equivariant map into a level vanishes on the orbit directions.
* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul`:
  it is an invariant form of every slice presentation.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 24.5 (reduction at values with finite stabilizers, and orbifolds).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 2 (symplectic reduction at
  values where the action is locally free).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
-/

public section

noncomputable section

open CategoryTheory Module Set TopologicalSpace
open scoped Manifold ContDiff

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

/-! ### Slices of a locally free level -/

/-- **Countably many slices sweep out a locally free level.** Let `c` be a regular value of the
equivariant moment map `μ` on a Hausdorff second countable manifold, give the coadjoint
stabilizer `G_c` the Lie group structure `d`, and suppose every point of the level `μ⁻¹(c)` has a
discrete stabilizer in `G`. For any model space `F'` with `dim F' + dim G_c = dim μ⁻¹(c)` there
are a countable set `S` of points of the level, open sets `U z ⊆ F'` for `z ∈ S` and a map `s` from
the disjoint union `Σ z : S, U z` to the level such that the slice map `(g, x) ↦ g • s x` is a
smooth local diffeomorphism `G_c × (Σ z : S, U z) → μ⁻¹(c)` and every point of the level is
`g • s x` for some `g ∈ G_c` and `x`. -/
theorem exists_isLocalDiffeomorph_smul_sigma_of_discreteTopology_stabilizer [T2Space M]
    [SecondCountableTopology M]
    (hfree : ∀ z : h.levelSubMulAction c, DiscreteTopology (MulAction.stabilizer G (z : M)))
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hF' : finrank ℝ F' + finrank ℝ F = n) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    ∃ (S : Set (h.levelSubMulAction c)) (_ : S.Countable) (U : S → Opens F')
      (s : (Σ z : S, U z) → h.levelSubMulAction c),
      IsLocalDiffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, F')) 𝓘(ℝ, Fin n → ℝ) ∞
          (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × (Σ z : S, U z) ↦
            p.1 • s p.2) ∧
        ∀ y, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = y := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SecondCountableTopology (h.levelSubMulAction c) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  -- `G_c` has the dimension of its model `F`, and the level that of `Fin n → ℝ`.
  have hdim : finrank ℝ F' + finrank ℝ F = finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_fin_fun, hF']
  -- A discrete stabilizer in `G` is a discrete stabilizer in `G_c`, whose isotropy algebra is
  -- therefore trivial.
  exact exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot (I := 𝓘(ℝ, F))
    (fun z ↦ (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, Fin n → ℝ))).1 ((h.discreteTopology_stabilizer_levelSubMulAction_iff z).2
        (hfree z))) hdim

/-! ### The level form on the slice presentation -/

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X]
  {s : X → h.levelSubMulAction c}

/-- **The level form is an invariant form of the slice presentation.** Let `G` preserve `σ`, let
`c` be a regular value of the equivariant moment map `μ`, give the coadjoint stabilizer `G_c` the
Lie group structure `d`, and let `s : X → μ⁻¹(c)` have slice map `(g, x) ↦ g • s x` a smooth local
diffeomorphism `G_c × X → μ⁻¹(c)`. Give the total arrows of the pullback of `G_c ⋉ μ⁻¹(c)` along
`s` the charts of `X` pulled back along the source. Then the level form pulled back to the
slices, `(i ∘ s)^* σ` for the inclusion `i` of the level, is an invariant form of this
presentation: its pullbacks along the source and the target of the arrows agree. -/
theorem mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
      (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod J) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2),
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := HX)
      letI : IsManifold J ∞ (Quiver.Total (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c)) fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      SmoothForm.mpullback (fun x ↦ (s x : M))
          ((h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff.comp
            (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ ∈
        TauCeti.Quiver.invariantForms J J
          ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
            hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
          (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
  intro hs
  -- `(i ∘ s)^* σ` is `s^* (i^* σ)`, and the level form `i^* σ` is `G_c`-invariant and vanishes on
  -- the orbit directions of `G_c`.
  have key := InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hs
    (h.mpullback_smul_mpullback_coe_levelSubMulAction hreg hn d hG)
    (h.mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent hreg hn d)
  rwa [SmoothForm.mpullback_mpullback] at key

/-- **The level form is symplectic on the slices.** Let `σ` be symplectic, let `c` be a regular
value of the equivariant moment map `μ`, give the coadjoint stabilizer `G_c` the Lie group
structure `d`, and let `s : X → μ⁻¹(c)` be a map from a boundaryless manifold `X` whose slice map
`(g, x) ↦ g • s x` is a smooth local diffeomorphism `G_c × X → μ⁻¹(c)`. Then the level form pulled
back to the slices, `(i ∘ s)^* σ` for the inclusion `i` of the level, is a symplectic form on
`X`. -/
theorem isSymplectic_mpullback_of_isLocalDiffeomorph_smul [CompleteSpace EX]
    [BoundarylessManifold J X] (hσ : σ.IsSymplectic) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod J) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2),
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
  intro hs
  -- The null directions of the level form are the orbit directions of `G_c`.
  exact SmoothTwoForm.isSymplectic_mpullback_of_isLocalDiffeomorph_smul hemb.contMDiff σ
    hσ.isClosed (fun y ↦ h.ker_bilinFormAt_mpullback_coe_levelSubMulAction hreg hn d y
      (hσ.isNondegenerate.nondegenerate_bilinFormAt (y : M))) hs

/-- **The reduced symplectic form of a locally free level.** Let `σ` be symplectic and preserved by
`G`, let `c` be a regular value of the equivariant momentum map `μ`, give the coadjoint stabilizer
`G_c` the Lie group structure `d`, and let `s : X → μ⁻¹(c)` be a map whose slice map
`(g, x) ↦ g • s x` is a smooth local diffeomorphism `G_c × X → μ⁻¹(c)`. The principal bundle
`X × G_c` of the slice presentation projects to the objects `X` and maps to the level by
`(x, t) ↦ t⁻¹ • s x`. Then there is a unique two-form `η` on `X` whose pullback along the first
projection is the pullback of the level form `i^* σ` along the map to the level, for the inclusion
`i` of the level, and it is a symplectic form and an invariant form of the slice presentation. It
is `(i ∘ s)^* σ`. -/
theorem existsUnique_isSymplectic_mem_invariantForms_mpullback_fst_eq
    [CompleteSpace EX] (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
      (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod J) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2),
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := HX)
      letI : IsManifold J ∞ (Quiver.Total (InducedCategory
          (ActionCategory ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.levelSubMulAction c)) fun x : X ↦ ActionCategory.objEquiv _ _ (s x))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).isManifold_chartedSpaceComap
      ∃! η : SmoothTwoForm J X,
        η.IsSymplectic ∧
          η ∈ TauCeti.Quiver.invariantForms J J
            ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
              hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
            (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 ∧
          SmoothForm.mpullback
              (Prod.fst : X × (Lie.coadjointRepresentation ℝ I G).stabilizer c → X)
              contMDiff_fst η =
            SmoothForm.mpullback (sliceBundleMap s) (isLocalDiffeomorph_sliceBundleMap hs).contMDiff
              (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
                (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
    (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
  intro hs
  have hs' := contMDiff_of_contMDiff_smul_slice hs.contMDiff
  -- `X` has no boundary: the slice map is a local diffeomorphism at `(1, x)` onto the boundaryless
  -- level, so `(1, x)` is an interior point of `G_c × X`.
  have : BoundarylessManifold J X := ⟨fun x ↦ by
    have hx : (1, x) ∈ (𝓘(ℝ, F).prod J).interior
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c × X) :=
      ((hs (1, x)).isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
    exact (ModelWithCorners.interior_prod.subset hx).2⟩
  -- The level form `i^* σ` is `G_c`-invariant and vanishes on the orbit directions of `G_c`, so
  -- the forms with the required pullback to the principal bundle are exactly `s^* (i^* σ)`, which
  -- is `(i ∘ s)^* σ`.
  have key (η : SmoothTwoForm J X) :=
    hs'.mpullback_fst_eq_mpullback_sliceBundleMap_iff
      (isLocalDiffeomorph_sliceBundleMap hs).contMDiff
      (h.mpullback_smul_mpullback_coe_levelSubMulAction hreg hn d hG)
      (h.mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent hreg hn d) (β := η)
  have hcomp := SmoothForm.mpullback_mpullback s Subtype.val hs' hemb.contMDiff σ
  exact ⟨_, ⟨h.isSymplectic_mpullback_of_isLocalDiffeomorph_smul hreg hn d hσ hs,
    h.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hreg hn d hG hs,
    (key _).2 hcomp.symm⟩, fun η hη ↦ ((key η).1 hη.2.2).trans hcomp⟩

/-! ### The Morita bibundle to the action groupoid of the level -/

section Morita

open scoped ActionGroupoid

/-- **The principal actions on the Morita bibundle of a locally free level.** Let `c` be a regular
value of the equivariant momentum map `μ`, give the coadjoint stabilizer `G_c` the Lie group
structure `d`, and let `s : X → μ⁻¹(c)` be a map whose slice map `(g, x) ↦ g • s x` is a smooth
local diffeomorphism `G_c × X → μ⁻¹(c)` and whose image meets every `G_c`-orbit. Give the arrows of
the slice presentation the charts of `X` pulled back along the source, and the arrows of the action
groupoid `G_c ⋉ μ⁻¹(c)` the product charts of labels and sources. Then both actions on the
principal bundle `X × G_c` are principal Lie groupoid actions: the arrows of the slice presentation
act principally over the map `(x, t) ↦ t⁻¹ • s x` to the level, and `G_c ⋉ μ⁻¹(c)` acts principally
over the projection `(x, t) ↦ x` to the slices. The arrow carrying `(x, t)` to `(x', t')` over the
level is the element `t' t⁻¹ ∈ G_c` with `t' t⁻¹ • s x = s x'`. The two actions commute
(`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`); their smoothness is
`TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap` and, for a proper action of `G_c` on the
level, `TauCeti.isLieGroupoidAction_inducedActionCategoryProd`. -/
theorem isPrincipalLieGroupoidAction_inducedActionCategoryProd_and_actionCategoryProd
    [FiniteDimensional ℝ EX] [J.Boundaryless] :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    haveI := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
      (G := (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    ∀ hs : IsLocalDiffeomorph (𝓘(ℝ, F).prod J) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun p : (Lie.coadjointRepresentation ℝ I G).stabilizer c × X ↦ p.1 • s p.2),
      (∀ z, ∃ g : (Lie.coadjointRepresentation ℝ I G).stabilizer c, ∃ x, g • s x = z) →
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).chartedSpaceComap (H := HX)
      IsPrincipalLieGroupoidAction J (J.prod 𝓘(ℝ, F)) 𝓘(ℝ, Fin n → ℝ)
          (sliceBundleProj ((Lie.coadjointRepresentation ℝ I G).stabilizer c) s)
          (sliceBundleMap s :
            X × (Lie.coadjointRepresentation ℝ I G).stabilizer c → h.levelSubMulAction c) ∧
        IsPrincipalLieGroupoidAction (𝓘(ℝ, F).prod 𝓘(ℝ, Fin n → ℝ)) (J.prod 𝓘(ℝ, F)) J
          (fun q : X × (Lie.coadjointRepresentation ℝ I G).stabilizer c ↦
            ActionCategory.objEquiv ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.levelSubMulAction c) (sliceBundleMap s q))
          (sliceBundleProj ((Lie.coadjointRepresentation ℝ I G).stabilizer c) s) := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro hs hsurj
  exact ⟨isPrincipalLieGroupoidAction_inducedActionCategoryProd hs hsurj,
    isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap
      (contMDiff_of_contMDiff_smul_slice hs.contMDiff)⟩

end Morita

end IsEquivariantMomentMap

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  [MulAction G P] [ContMDiffSMul I I' ∞ G P]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {f : P → M}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **A form pulled back into a level vanishes on the orbit directions.** Let `μ` be a moment map
for the fundamental vector fields of `G` on `M`, and let `f : P → M` be a smooth `G`-equivariant
map into the level `μ⁻¹(c)`, such as the inclusion of a level. Then `f^* σ` vanishes at `z` as soon
as one of its arguments lies in the orbit tangent space `𝔤 · z` of `P`: `df` carries `ξ_P(z)` to
`ξ_M(f z)`, and `σ(ξ_M, df w) = d μ_ξ (df w)` is the derivative of the constant `μ_ξ ∘ f`. -/
theorem mpullback_apply_eq_zero_of_mem_orbitTangent
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hf : ContMDiff I' J ∞ f)
    (hfG : ∀ (g : G) (z : P), f (g • z) = g • f z) (hμf : ∀ z, μ (f z) = c) (z : P)
    (v : Fin 2 → TangentSpace I' z) (j : Fin 2)
    (hj : v j ∈ (InfinitesimalAction.fundamental I G I' P).orbitTangent z) :
    (SmoothForm.mpullback f hf σ).val z v = 0 := by
  -- `σ(df ξ_P, df w) = σ(ξ_M, df w) = d μ_ξ (df w) = d (μ_ξ ∘ f) w = 0`.
  have key (u w : TangentSpace I' z)
      (hu : u ∈ (InfinitesimalAction.fundamental I G I' P).orbitTangent z) :
      SmoothBundleForm.eval₂ (SmoothForm.mpullback f hf σ) z u w = 0 := by
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ z).1 hu
    have hfz : MDifferentiableAt I' J f z := hf.mdifferentiableAt (by simp)
    -- `df` carries the fundamental vector field of `P` to that of `M`.
    have hdf : mfderiv I' J f z (InfinitesimalAction.fundamental I G I' P ξ z) =
        InfinitesimalAction.fundamental I G J M ξ (f z) := by
      simpa only [InfinitesimalAction.fundamental_apply] using
        mfderiv_fundamentalVectorField_of_map_smul hfz
          ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) z).mdifferentiableAt
            (by simp)) (hfG · z) ξ
    -- `μ_ξ ∘ f` is constant on `P`, so its derivative vanishes.
    have hconst : mvfderiv I' ((fun y ↦ μ y ξ) ∘ f) z = 0 := by
      have : (fun y ↦ μ y ξ) ∘ f = fun _ ↦ c ξ := funext fun y ↦ by
        simp only [Function.comp_apply, hμf]
      rw [this, mvfderiv_const]
    rw [SmoothForm.eval₂_mpullback, hdf, h.eval₂_apply,
      ← mvfderiv_comp_apply z (h.mdifferentiableAt ξ (f z)) hfz, hconst]
    simp
  -- So the orbit tangent space lies in the null space of `f^* σ` at `z`.
  exact SmoothTwoForm.apply_eq_zero_of_le_ker_bilinFormAt
    (fun u hu ↦ SmoothForm.mem_ker_bilinFormAt_iff.2 fun w ↦ by
      rw [← SmoothBundleForm.eval₂_apply, key u w hu]) v hj

/-! ### The level form on the slice presentation of an equivariant map -/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace K' X] [IsManifold J' ∞ X] {s : X → P}

/-- **The reduced form of a level is an invariant form of its slice presentations.** Let `G`
preserve `σ`, let `μ` be a moment map for its fundamental vector fields, and let `f : P → M` be a
smooth `G`-equivariant map into the level `μ⁻¹(c)`. For every map `s : X → P` whose slice map
`(g, x) ↦ g • s x` is a smooth local diffeomorphism `G × X → P`, the form `(f ∘ s)^* σ` is an
invariant form of the pullback of `G ⋉ P` along `s`. -/
theorem mpullback_comp_mem_invariantForms_of_isLocalDiffeomorph_smul
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hσinv : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hf : ContMDiff I' J ∞ f) (hfG : ∀ (g : G) (z : P), f (g • z) = g • f z)
    (hμf : ∀ z, μ (f z) = c)
    (hs : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × X ↦ p.1 • s p.2) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hs.isLocalHomeomorph).chartedSpaceComap (H := K')
    letI : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G P)
        fun x : X ↦ ActionCategory.objEquiv G P (s x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hs.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback (fun x ↦ f (s x))
        (hf.comp (contMDiff_of_contMDiff_smul_slice hs.contMDiff)) σ ∈
      TauCeti.Quiver.invariantForms J' J'
        ((InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hs.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul hs) ℝ 2 := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  -- `(f ∘ s)^* σ` is `s^* (f^* σ)`, and `f^* σ` is invariant and vanishes on orbit directions.
  have key := InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hs
    (fun g ↦ by
      rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hf hf
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) (funext fun z ↦ hfG g z), hσinv])
    (h.mpullback_apply_eq_zero_of_mem_orbitTangent hf hfG hμf)
  rwa [SmoothForm.mpullback_mpullback] at key

end IsMomentMap

end SmoothTwoForm

end TauCeti
