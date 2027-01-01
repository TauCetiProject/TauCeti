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
trivially on the slices (`CategoryTheory.ActionCategory.stabilizerMulEquivAutInducedCategory`).

The source of this groupoid is a local homeomorphism
(`CategoryTheory.InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul`), so its
total arrows carry the charts of `X` pulled back along the source
(`IsLocalHomeomorph.chartedSpaceComap`). For these charts:

* the inverse label and the target are smooth
  (`CategoryTheory.InducedCategory.contMDiff_inv_label_prodMk_target_of_isLocalDiffeomorph_smul`,
  `CategoryTheory.InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul`, and for a Lie
  group `CategoryTheory.InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul`): near an arrow
  from `x` to `y` labelled `g`, the arrow out of `x'` is labelled `g'` with
  `(g'⁻¹, y') = Φ⁻¹ (σ x')` for the local inverse of `Φ` at `(g⁻¹, y)`, so its inverse label
  `g'⁻¹` and its target `y'` are smooth functions of its source, and for a Lie group so is its
  label `g'`;
* the target is then a local diffeomorphism
  (`CategoryTheory.InducedCategory.isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul`), as in
  any topological groupoid with these charts whose target is smooth
  (`TauCeti.IsTopologicalGroupoid.isLocalDiffeomorph_target_of_contMDiff_target`);
* if `X` is Hausdorff and `X` and `G` are second countable, the pullback is a Lie groupoid
  (`IsLocalDiffeomorph.isLieGroupoid_inducedCategory`);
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

* `CategoryTheory.InducedCategory.contMDiff_inv_label_prodMk_target_of_isLocalDiffeomorph_smul`:
  the inverse label and the target of an arrow of the pullback along a slice depend smoothly on the
  arrow.
* `CategoryTheory.InducedCategory.contMDiff_target_of_isLocalDiffeomorph_smul`: the target of the
  pullback along a slice is smooth for the charts pulled back along the source.
* `CategoryTheory.InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul`: for a Lie group, so
  is the label.
* `CategoryTheory.InducedCategory.isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul`: it is a
  local diffeomorphism.
* `CategoryTheory.InducedCategory.exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul`: every
  arrow of the pullback along a slice extends to maps smooth at its source that relate nearby
  slices.
* `IsLocalDiffeomorph.isLieGroupoid_inducedCategory`: the pullback along a slice is a Lie groupoid,
  without properness of the action.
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

/-- **The inverse labels and targets of the pullback along a slice are smooth.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, the map sending an arrow of the
pullback of `G ⋉ M` along `σ` from `x` to `y` labelled `g` to `(g⁻¹, y)` is `C^n` for the charts of
its total arrows pulled back along the source. -/
theorem contMDiff_inv_label_prodMk_target_of_isLocalDiffeomorph_smul [ContinuousInv G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J (I.prod J) n fun a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦ (a.hom.hom.hom⁻¹, (a.right : X)) := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  intro a
  -- Near an arrow from `x` to `y` labelled `g`, the pair `(g'⁻¹, y')` of the arrow out of `x'` is
  -- the local inverse of the slice map at `(g⁻¹, y)`, applied to `σ x'`.
  -- The inverse label and target of an arrow, as a point of `G × X` sent by the slice map to `σ`
  -- of its source.
  set e := totalHomeomorphPullbackSMul (G := G) σ hσ.continuous
  set κ : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → G × X :=
    fun b ↦ (e b).val.1
  have hκ : Continuous κ := continuous_fst.comp (continuous_subtypeVal.comp e.continuous)
  have hκσ (b) : (fun p : G × X ↦ p.1 • σ p.2) (κ b) = σ b.left :=
    (e b).property.trans (by rw [coe_totalHomeomorphPullbackSMul_apply])
  set L := (hΦ (κ a)).localInverse
  have hev : ∀ᶠ b in 𝓝 a, κ b ∈ L.target :=
    hκ.continuousAt.preimage_mem_nhds (L.open_target.mem_nhds (hΦ (κ a)).localInverse_mem_target)
  -- Near `a`, the inverse label and the target are read off the local inverse of the slice map.
  have hκ' (b) : κ b = (b.hom.hom.hom⁻¹, (b.right : X)) :=
    congrArg (fun p : (G × X) × X ↦ p.1) (coe_totalHomeomorphPullbackSMul_apply hσ.continuous b)
  have heq : ∀ᶠ b in 𝓝 a, (b.hom.hom.hom⁻¹, (b.right : X)) = L (σ b.left) :=
    hev.mono fun b hb ↦ by rw [← hκ' b, ← hκσ b, (hΦ (κ a)).localInverse_left_inv hb]
  have hL : ContMDiffAt I' (I.prod J) n L (σ a.left) := by
    simpa only [hκσ a] using (hΦ (κ a)).contMDiffAt_localInverse
  have hsrc : ContMDiffAt J J n (fun b : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦ (b.left : X)) a :=
    hs.contMDiff_chartedSpaceComap (I := J) (n := n) a
  exact (hL.comp a ((hσ _).comp a hsrc)).congr_of_eventuallyEq heq

/-- **The target of the pullback along a slice is smooth.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, the target of the pullback of
`G ⋉ M` along `σ` is `C^n` for the charts of its total arrows pulled back along the source. -/
theorem contMDiff_target_of_isLocalDiffeomorph_smul [ContinuousInv G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J J n (Quiver.Total.right : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  exact contMDiff_snd.comp (contMDiff_inv_label_prodMk_target_of_isLocalDiffeomorph_smul hΦ)

/-- **The labels of the pullback along a slice are smooth.** If `G` is a `C^n` Lie group and the
slice map `(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, the label `g` of an arrow
of the pullback of `G ⋉ M` along `σ`, the element with `g • σ x = σ y` for an arrow from `x` to `y`,
is a `C^n` function of the arrow for the charts of its total arrows pulled back along the source. -/
theorem contMDiff_label_of_isLocalDiffeomorph_smul [ContinuousInv G] [LieGroup I n G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J I n fun a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦ a.hom.hom.hom := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  have := ((contMDiff_inv I n).comp
    (contMDiff_fst.comp (contMDiff_inv_label_prodMk_target_of_isLocalDiffeomorph_smul hΦ)))
  simpa only [Function.comp_def, inv_inv] using this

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

/-- **Every arrow of the pullback along a slice extends to nearby arrows.** If `G` is a `C^n` Lie
group and the slice map `(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, then for
every arrow `a` from `x` to `y`, labelled `g` (so `g • σ x = σ y`), there are maps `τ : X → X` and
`b : X → G`, both `C^n` at `x`, with `b x' • σ x' = σ (τ x')` near `x`, `τ x = y` and `b x = g`:
the arrows labelled `b x'` from `x'` to `τ x'` form a local section of the arrows through `a`
(the maps are only shown to be smooth at `x`). -/
theorem exists_contMDiffAt_smul_eq_of_isLocalDiffeomorph_smul [LieGroup I n G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :
    ∃ (τ : X → X) (b : X → G), ContMDiffAt J J n τ a.left ∧ ContMDiffAt J I n b a.left ∧
      (∀ᶠ x' in 𝓝 a.left, b x' • σ x' = σ (τ x')) ∧ τ a.left = a.right ∧
        b a.left = a.hom.hom.hom := by
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  -- The slice map sends `(g⁻¹, y)` to `σ x`; near `x`, `(b x'⁻¹, τ x')` is its local inverse
  -- there, applied to `σ x'`.
  set p₀ : G × X := (a.hom.hom.hom⁻¹, a.right)
  have hp₀ : p₀.1 • σ p₀.2 = σ a.left := by
    rw [inv_smul_eq_iff]
    exact (ActionCategory.hom_smul a.hom.hom).symm
  set L := (hΦ p₀).localInverse
  set c : X → G × X := fun x' ↦ L (σ x')
  have hc : ContMDiffAt J (I.prod J) n c a.left := by
    have hL := (hΦ p₀).contMDiffAt_localInverse
    rw [hp₀] at hL
    exact hL.comp a.left (hσ a.left)
  have hc₀ : c a.left = p₀ := by
    simp only [c, ← hp₀]
    exact (hΦ p₀).localInverse_left_inv (hΦ p₀).localInverse_mem_target
  refine ⟨fun x' ↦ (c x').2, fun x' ↦ (c x').1⁻¹, contMDiffAt_snd.comp a.left hc,
    ((contMDiff_inv I n).contMDiffAt).comp a.left (contMDiffAt_fst.comp a.left hc), ?_,
    by simp only [hc₀, p₀], by simp only [hc₀, p₀, inv_inv]⟩
  -- Near `x`, `σ x'` lies in the source of the local inverse, so `c x'` is sent back to `σ x'`.
  have hsrc : L.source ∈ 𝓝 (σ a.left) :=
    hp₀ ▸ L.open_source.mem_nhds (hΦ p₀).localInverse_mem_source
  filter_upwards [(hσ.continuous.continuousAt (x := a.left)).preimage_mem_nhds hsrc] with x' hx'
  rw [eq_comm, ← inv_smul_eq_iff, inv_inv]
  exact (hΦ p₀).localInverse_right_inv hx'

variable [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ X] [T2Space X]
  [SecondCountableTopology X] [SecondCountableTopology G]

/-- **The slice presentation of an action is a Lie groupoid.** If `G` acts continuously on `M`, and
the slice map `(h, y) ↦ h • σ y` is a smooth local diffeomorphism `G × X → M`, the pullback of the
action groupoid `G ⋉ M` along `σ` is a Lie groupoid for the charts of its total arrows pulled back
along the source. Its source and target are local diffeomorphisms. The action need not be proper;
when it is, the groupoid is proper
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`). -/
theorem _root_.IsLocalDiffeomorph.isLieGroupoid_inducedCategory [IsTopologicalGroup G]
    [ContinuousSMul G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) :
    let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    IsLieGroupoid J J
      (InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) := by
  intro _ _
  have hσ := MulAction.continuous_of_continuous_smul_slice hΦ.isLocalHomeomorph.continuous
  have := isTopologicalGroupoid (D := ActionCategory G M)
    (ActionGroupoid.continuous_objEquiv_comp G M hσ)
  -- The arrows are a subspace of `(G × X) × X`, whatever the topology of `M`.
  have : SecondCountableTopology ((fun p : G × X ↦ p.1 • σ p.2).Pullback σ) :=
    inferInstanceAs (SecondCountableTopology {p : (G × X) × X | p.1.1 • σ p.1.2 = σ p.2})
  have : SecondCountableTopology (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
    (totalHomeomorphPullbackSMul (G := G) σ hσ).isInducing.secondCountableTopology
  exact IsTopologicalGroupoid.isLieGroupoid_of_isLocalDiffeomorph
    ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).isLocalDiffeomorph_chartedSpaceComap)
    (isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul hΦ)

variable [T2Space G] [T2Space M] [SecondCountableTopology M]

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
