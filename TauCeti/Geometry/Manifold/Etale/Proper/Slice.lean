/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Manifold.InducedCategory
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
public import TauCeti.Topology.CategoryTheory.Groupoid.Constructions

/-!
# The slice presentation of a locally free proper action

Let a group `G` act on a manifold `M`, and let `σ : X → M` be a smooth map from a manifold `X`
such that the *slice map* `Φ (h, y) = h • σ y` is a local diffeomorphism `G × X → M`. For a proper
locally free smooth action of a Lie group, `X` is a disjoint union of slices through the orbits,
each a submanifold transverse to the orbits of complementary dimension. The pullback of the
action groupoid `G ⋉ M` along `σ` is Mathlib's induced category
`CategoryTheory.InducedCategory (ActionCategory G M) σ`: its objects are the points of `X`, and
its arrows from `x` to `y` are the elements `g ∈ G` with `g • σ x = σ y`. Every such `g` is kept,
so the isotropy group of `x` is the whole stabilizer of `σ x`, including elements acting
trivially on the slices (Mathlib's `CategoryTheory.Functor.FullyFaithful.autMulEquivOfFullyFaithful`
applied to `CategoryTheory.fullyFaithfulInducedFunctor`).

The source of this groupoid is a local homeomorphism
(`CategoryTheory.InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul`), so its
total arrows carry the charts of `X` pulled back along the source
(`IsLocalHomeomorph.chartedSpaceComap`). For these charts:

* the target is smooth
  (`CategoryTheory.InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul`): near an arrow
  from `x` to `y` labelled `g`, the arrow out of `x'` is labelled `g'` with
  `(g'⁻¹, y') = Φ⁻¹ (σ x')` for the local inverse of `Φ` at `(g⁻¹, y)`, so its target `y'` is a
  smooth function of its source;
* the target is then a local diffeomorphism
  (`CategoryTheory.InducedCategory.isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul`), as in
  any topological groupoid with these charts whose target is smooth
  (`TauCeti.IsTopologicalGroupoid.isLocalDiffeomorph_target_of_contMDiff_target`);
* if the action is proper and the spaces are Hausdorff and second countable, the pullback is a
  proper étale Lie groupoid
  (`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`): its
  source-target map is the base change of that of `G ⋉ M`, which is proper exactly when the
  action is.

This is the étale presentation of the orbit space `M ⧸ G` of a locally free proper action built
from slices, keeping the group elements that carry one slice to another. Its objects need not
meet every orbit; when they do, it presents `M ⧸ G`: its coarse space is that of `G ⋉ M` (in the
namespace `CategoryTheory.InducedCategory`,
`isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul`), which is `M ⧸ G`
by `TauCeti.ActionGroupoid.orbitQuotientHomeomorphIsomorphismClasses`. Countable
families of slices with this property exist for every locally free smooth action on a second
countable manifold (`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`). No
freeness of the action, no effectiveness on slices and no compactness of `G` is assumed.

## Main results

* `CategoryTheory.InducedCategory.exists_contMDiffAt_and_eventually_eq_inv_hom_right`: near each
  arrow, the inverse label and the target of the arrows are a local inverse of the slice map
  applied to `σ` of the source.
* `CategoryTheory.InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul`: the target of the
  pullback along a slice is smooth for the charts pulled back along the source.
* `CategoryTheory.InducedCategory.isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul`: it is a
  local diffeomorphism.
* `CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`: for a proper
  action, the pullback along a slice is a proper étale Lie groupoid.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
-/

public section

open CategoryTheory TauCeti Topology Filter
open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {n : ℕ∞ω}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace X] [ChartedSpace K X] {σ : X → M}

/-- **Arrows near a given arrow are read off a local inverse of the slice map.** If the slice
map `(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, then near every arrow `a` of
the pullback of `G ⋉ M` along `σ` there is a map `L : M → G × X`, `C^n` at `σ` of the source of
`a`, sending `σ` of the source of each nearby arrow, labelled `g` with target `y`, to `(g⁻¹, y)`.
The map `L` is the local inverse of the slice map at the point `(g⁻¹, y)` recording `a`. -/
theorem exists_contMDiffAt_and_eventually_eq_inv_hom_right [ContinuousInv G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :
    ∃ L : M → G × X, ContMDiffAt I' (I.prod J) n L (σ a.left) ∧
      ∀ᶠ b in 𝓝 a, L (σ b.left) = (b.hom.hom.hom⁻¹, b.right) := by
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  -- An arrow `b` from `x` to `y` labelled `g` is the point `κ b = (g⁻¹, y)` of `G × X`, which the
  -- slice map sends to `g⁻¹ • σ y = σ x`.
  set e := totalHomeomorphPullbackSMul (G := G) σ hσ.continuous
  set κ : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → G × X :=
    fun b ↦ (e b).val.1
  have hκ : Continuous κ := continuous_fst.comp (continuous_subtypeVal.comp e.continuous)
  have hκσ (b) : (κ b).1 • σ (κ b).2 = σ b.left :=
    (e b).property.trans (by rw [coe_totalHomeomorphPullbackSMul_apply])
  have hκe (b) : κ b = (b.hom.hom.hom⁻¹, b.right) :=
    congrArg (fun p ↦ p.1) (coe_totalHomeomorphPullbackSMul_apply _ b)
  set L := (hΦ (κ a)).localInverse
  have hev : ∀ᶠ b in 𝓝 a, κ b ∈ L.target :=
    hκ.continuousAt.preimage_mem_nhds (L.open_target.mem_nhds (hΦ (κ a)).localInverse_mem_target)
  refine ⟨L, by simpa only [hκσ a] using (hΦ (κ a)).contMDiffAt_localInverse,
    hev.mono fun b hb ↦ ?_⟩
  rw [← hκe b, ← (hΦ (κ a)).localInverse_left_inv hb, hκσ b]

/-- **The target of the pullback along a slice is smooth.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, the target of the pullback of
`G ⋉ M` along `σ` is `C^n` for the charts of its total arrows pulled back along the source. -/
theorem contMDiff_target_of_isLocalDiffeomorph_smul [ContinuousInv G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J J n (Quiver.Total.right : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  intro a
  -- Near `a`, the target is the second component of the local inverse of the slice map, applied
  -- to `σ` of the source.
  obtain ⟨L, hL, heq⟩ := exists_contMDiffAt_and_eventually_eq_inv_hom_right hΦ a
  exact (contMDiffAt_snd.comp a (hL.comp a ((hσ _).comp a
    (hs.contMDiff_chartedSpaceComap (I := J) (n := n) a)))).congr_of_eventuallyEq
    (heq.mono fun b hb ↦ by simp only [Function.comp_apply, hb])

/-- **The target of the pullback along a slice is a local diffeomorphism.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M` for a continuous action, the target
of the pullback of `G ⋉ M` along `σ` is a `C^n` local diffeomorphism for the charts of its total
arrows pulled back along the source. -/
theorem isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul [IsTopologicalGroup G]
    [ContinuousSMul G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    IsLocalDiffeomorph J J n (Quiver.Total.right : Quiver.Total (InducedCategory
      (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  have := isTopologicalGroupoid (D := ActionCategory G M)
    (f := fun x : X ↦ ActionCategory.objEquiv G M (σ x))
    (ActionGroupoid.continuous_objEquiv_comp G M
      (MulAction.continuous_of_continuous_smul_slice hΦ.isLocalHomeomorph.continuous))
  exact IsTopologicalGroupoid.isLocalDiffeomorph_target_of_contMDiff_target _
    (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)

variable [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ X] [T2Space X]
  [SecondCountableTopology X] [T2Space G] [SecondCountableTopology G] [T2Space M]
  [SecondCountableTopology M]

/-- **The slice presentation of a proper action is a proper étale Lie groupoid.** If `G` acts
continuously and properly on `M`, and the slice map `(h, y) ↦ h • σ y` is a smooth local
diffeomorphism `G × X → M`, the pullback of the action groupoid `G ⋉ M` along `σ` is a proper étale
Lie groupoid for the charts of its total arrows pulled back along the source. Its arrows from `x`
to `y` are all the `g ∈ G` with `g • σ x = σ y`, so its isotropy groups are the stabilizers of the
points `σ x`, which are finite. -/
theorem isProperEtaleGroupoid_of_isLocalDiffeomorph_smul [IsTopologicalGroup G]
    [ContinuousSMul G M] [ProperSMul G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) :
    let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    IsProperEtaleGroupoid J J
      (InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) := by
  intro _ _
  have hf := ActionGroupoid.continuous_objEquiv_comp G M
    (MulAction.continuous_of_continuous_smul_slice hΦ.isLocalHomeomorph.continuous)
  have := isTopologicalGroupoid (D := ActionCategory G M) hf
  exact .of_isTopologicalGroupoid
    ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).isLocalDiffeomorph_chartedSpaceComap)
    (isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul hΦ)
    (isProperMap_source_target hf ((ActionGroupoid.isProperMap_source_target_iff G M).2 ‹_›))

end CategoryTheory.InducedCategory
