/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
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
* inversion of arrows is then smooth, being continuous with smooth composite with the source, and
  the target, the composite of the source with inversion, is a local diffeomorphism
  (`CategoryTheory.InducedCategory.isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul`);
* if the action is proper and the spaces are Hausdorff and second countable, the pullback is a
  proper étale Lie groupoid
  (`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`): its
  source-target map is the base change of that of `G ⋉ M`, which is proper exactly when the
  action is.

This is the étale presentation of the orbit space `M ⧸ G` of a locally free proper action built
from slices, keeping the group elements that carry one slice to another. Its objects need not
meet every orbit; when they do, it presents `M ⧸ G`: its coarse space is the orbit space (in the
namespace `CategoryTheory.InducedCategory`,
`isHomeomorph_isomorphismClasses_map_inducedFunctor_of_isLocalHomeomorph_smul`). Countable
families of slices with this property exist for every locally free smooth action on a second
countable manifold (`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`). No
freeness of the action, no effectiveness on slices and no compactness of `G` is assumed.

## Main results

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

/-- A map `σ` is `C^n` when its slice map `(h, y) ↦ h • σ y` is, being its restriction to
`{1} × X`. -/
private theorem contMDiff_of_contMDiff_smul
    (hΦ : ContMDiff (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) : ContMDiff J I' n σ := by
  simpa only [Function.comp_def, id, one_smul] using
    hΦ.comp ((contMDiff_const (c := (1 : G))).prodMk contMDiff_id)

/-- **The target of the pullback along a slice is smooth.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M`, the target of the pullback of
`G ⋉ M` along `σ` is `C^n` for the charts of its total arrows pulled back along the source. Near
an arrow from `x` to `y` labelled `g`, the target of the arrow out of `x'` is the second component
of the local inverse of the slice map at `(g⁻¹, y)`, applied to `σ x'`. -/
theorem contMDiff_target_of_isLocalDiffeomorph_smul [ContinuousInv G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ContMDiff J J n (Quiver.Total.right : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hσ := contMDiff_of_contMDiff_smul hΦ.contMDiff
  intro a
  -- The label and target of an arrow, as a point of `G × X` sent by the slice map to `σ` of its
  -- source.
  set κ : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → G × X :=
    fun b ↦ (b.hom.hom.hom⁻¹, b.right)
  have hκ : Continuous κ :=
    (((ActionGroupoid.continuous_label G M).comp
      (continuous_mapTotal_inducedFunctor _)).inv).prodMk (continuous_target _)
  have hκσ (b) : (fun p : G × X ↦ p.1 • σ p.2) (κ b) = σ b.left :=
    inv_smul_eq_iff.2 (ActionCategory.hom_smul b.hom.hom).symm
  set L := (hΦ (κ a)).localInverse
  have hev : ∀ᶠ b in 𝓝 a, κ b ∈ L.target :=
    hκ.continuousAt.preimage_mem_nhds (L.open_target.mem_nhds (hΦ (κ a)).localInverse_mem_target)
  -- Near `a`, the target is read off the local inverse of the slice map.
  have heq : ∀ᶠ b in 𝓝 a, (b.right : X) = (L (σ b.left)).2 := hev.mono fun b hb ↦ by
    rw [← hκσ b, (hΦ (κ a)).localInverse_left_inv hb]
  have hL : ContMDiffAt I' (I.prod J) n L (σ a.left) := by
    simpa only [hκσ a] using (hΦ (κ a)).contMDiffAt_localInverse
  have hsrc : ContMDiffAt J J n (fun b : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦ (b.left : X)) a :=
    hs.contMDiff_chartedSpaceComap (I := J) (n := n) a
  exact (contMDiffAt_snd.comp a (hL.comp a ((hσ _).comp a hsrc))).congr_of_eventuallyEq heq

/-- **The target of the pullback along a slice is a local diffeomorphism.** If the slice map
`(h, y) ↦ h • σ y` is a `C^n` local diffeomorphism `G × X → M` for a continuous action, the target
of the pullback of `G ⋉ M` along `σ` is a `C^n` local diffeomorphism for the charts of its total
arrows pulled back along the source. Inversion of arrows is continuous, and its composite with the
source is the target, which is `C^n`; so inversion is a `C^n` involution, and the target is the
source composed with it. -/
theorem isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul [IsTopologicalGroup G]
    [ContinuousSMul G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    IsLocalDiffeomorph J J n (Quiver.Total.right : Quiver.Total (InducedCategory
      (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) → _) := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hσ := (contMDiff_of_contMDiff_smul hΦ.contMDiff).continuous
  have := isTopologicalGroupoid (D := ActionCategory G M)
    (f := fun x : X ↦ ActionCategory.objEquiv G M (σ x))
    (by simpa only [Function.comp_def, ActionGroupoid.objectHomeomorph_symm_apply] using
      (ActionGroupoid.objectHomeomorph G M).symm.continuous.comp hσ)
  have hι : ContMDiff J J n fun a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ↦
        (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total _) :=
    hs.contMDiff_chartedSpaceComap_iff.2
      ⟨IsTopologicalGroupoid.continuous_inverse, contMDiff_target_of_isLocalDiffeomorph_smul hΦ⟩
  -- Inversion is a `C^n` involution of the total arrows.
  let ι : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ≃ₘ^n⟮J, J⟯ Quiver.Total _ :=
    { toFun a := ⟨a.right, a.left, inv a.hom⟩
      invFun a := ⟨a.right, a.left, inv a.hom⟩
      left_inv a := by cases a; simp
      right_inv a := by cases a; simp
      contMDiff_toFun := hι
      contMDiff_invFun := hι }
  exact fun a ↦ IsLocalDiffeomorphAt.comp (hf := ι.isLocalDiffeomorph a)
    (hg := hs.isLocalDiffeomorph_chartedSpaceComap (ι a))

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
  have hσ := (contMDiff_of_contMDiff_smul hΦ.contMDiff).continuous
  have hf : Continuous fun x : X ↦ ActionCategory.objEquiv G M (σ x) :=
    by simpa only [Function.comp_def, ActionGroupoid.objectHomeomorph_symm_apply] using
      (ActionGroupoid.objectHomeomorph G M).symm.continuous.comp hσ
  have := isTopologicalGroupoid (D := ActionCategory G M) hf
  exact .of_isTopologicalGroupoid
    ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).isLocalDiffeomorph_chartedSpaceComap)
    (isLocalDiffeomorph_target_of_isLocalDiffeomorph_smul hΦ)
    (isProperMap_source_target hf ((ActionGroupoid.isProperMap_source_target_iff G M).2 ‹_›))

end CategoryTheory.InducedCategory
