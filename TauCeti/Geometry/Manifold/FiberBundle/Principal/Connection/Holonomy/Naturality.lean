/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Naturality of the holonomy representation of a flat connection

Let `f` be a smooth map from the total space of a principal `G`-bundle `P → B` to that of a
principal `G`-bundle `Q → B'`, equivariant for the right actions, `f (x · g) = f x · g`, and lying
over a map `h : B → B'` of the bases. For a flat connection form `A'` on `Q`, the pullback `f^* A'`
is a flat connection form on `P`, and this file compares the holonomy representations
`π₁(B, b) →* G` of `f^* A'` and of `A'`, defined on homotopy classes of continuous loops through the
leaf topologies (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`).

* **Leaf topologies.** `f` is continuous from the leaf topology of `f^* A'` to that of `A'`
  (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.continuous_mk_mpullback`). Near a point of
  `P`, take a horizontal local section `s` of `f^* A'` through it, over an open set `U`. Then
  `f ∘ s` is horizontal for `A'` on `U`, so it is continuous on `U` for the leaf topology of `A'`
  (`WithHorizontalLeafTopology.continuousOn_mk_of_mfderiv_mem_horizontalDistribution`, in the
  namespace `TauCeti.PrincipalBundle`). On the image of `s`, a neighbourhood of the point, `f` is
  `f ∘ s` composed with the projection.
* **Holonomy.** Hence `f` is a map of the leaf coverings of `B` and `B'` lying over `h`, and it
  carries the monodromy of the first along a loop `γ` to the monodromy of the second along `h ∘ γ`
  (`IsCoveringMap.coe_monodromy_mapOfEq`). Reading the monodromy through the free right actions on
  the fibres of `x₀` and `f x₀`, the holonomy representation of `f^* A'` based at `x₀` is that of
  `A'` based at `f x₀`, composed with the map `π₁(B, b) →* π₁(B', h b)` induced by `h`
  (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_mpullback`).

This extends the naturality of the holonomy of `C²` loops,
`TauCeti.PrincipalBundle.IsConnectionForm.holonomy_mpullback`, to all homotopy classes of
continuous loops. For a map of bundles over the same base, `h` is the identity, and the holonomy
representations of `f^* A'` at `x₀` and of `A'` at `f x₀` are equal
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_mpullback_of_proj_eq`).

## Main results

All declarations are in the namespace `TauCeti.PrincipalBundle.WithHorizontalLeafTopology`.

* `continuous_mk_mpullback`: a smooth equivariant map of total spaces is continuous from the leaf
  topology of `f^* A'` to that of `A'`.
* `holonomy_mpullback`: the holonomy representation of `f^* A'` based at `x₀` is that of `A'` based
  at `f x₀`, composed with the map of fundamental groups induced by the base map.
* `holonomy_mpullback_of_proj_eq`: for a map of bundles over the same base, the two holonomy
  representations are equal.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Proposition 6.2 and §9 (holonomy under bundle homomorphisms, and the holonomy of flat
  connections as a homomorphism of the fundamental group).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Theorem 11.7 (holonomy of principal connections and flat connections).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.PrincipalBundle.WithHorizontalLeafTopology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {B' : Type*} {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
  {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]
  [ContMDiffFiberBundle ∞ G Q IB' IG]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1}
  {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q}

/-- **Smooth equivariant maps are continuous for the leaf topologies.** Let `f` be a smooth map
between the total spaces of two principal `G`-bundles, equivariant for the right actions, and let
`A'` be a flat connection form on the target. Then `f` is continuous from the total space with the
leaf topology of the pullback `f^* A'` to the total space with the leaf topology of `A'`. -/
theorem continuous_mk_mpullback (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA' : IsConnectionForm A') (hF : gaugeCurvature β A' = 0)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x) :
    Continuous fun x : WithHorizontalLeafTopology (SmoothForm.mpullback f hf A') ↦
      (⟨f x.toTotalSpace⟩ : WithHorizontalLeafTopology A') := by
  have hA := hA'.mpullback hf hfg
  have hFA := gaugeCurvature_mpullback_eq_zero hf hF
  have hfd : MDifferentiable (IB.prod IG) (IB'.prod IG) f := hf.mdifferentiable (by simp)
  have : LocallyConnectedSpace HB := IB.toHomeomorph.locallyConnectedSpace
  have := ChartedSpace.locallyConnectedSpace HB B
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨s, U, hU, hs, b, hbU, hb⟩ := exists_isHorizontalSectionOn_mem_image_mk hβ hA hFA x
  -- For a horizontal local section `s` of `f^* A'`, the map `f ∘ s` is horizontal for `A'`.
  have hfs : ContinuousOn (fun y ↦ (⟨f (s y)⟩ : WithHorizontalLeafTopology A')) U :=
    continuousOn_mk_of_mfderiv_mem_horizontalDistribution hA' hU
      (fun y hy ↦ ((hfd _).comp y (hs.mdifferentiableAt hU hy)).mdifferentiableWithinAt)
      (fun y hy v ↦ by
        rw [← comp_def f s, mfderiv_comp_apply y (hfd _) (hs.mdifferentiableAt hU hy)]
        have hv := hs.mfderiv_mem y hy v
        rwa [mem_horizontalDistribution, SmoothForm.mpullback_apply_one,
          ← mem_horizontalDistribution] at hv)
  have hproj : Continuous (proj : WithHorizontalLeafTopology (SmoothForm.mpullback f hf A') → B) :=
    ((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.comp
      (continuous_toTotalSpace hβ hA hFA)).congr fun y ↦ (proj_def y).symm
  have hxb : proj x = b := by rw [← hb, proj_mk, hs.proj_apply b hbU]
  -- On the image of `s`, a neighbourhood of `x`, the map is `f ∘ s` composed with the projection.
  refine ((hfs.continuousAt (hU.mem_nhds (hxb ▸ hbU))).comp hproj.continuousAt).congr ?_
  filter_upwards [(isOpen_image_mk hs hU).mem_nhds ⟨b, hbU, hb⟩]
  rintro _ ⟨y, hy, rfl⟩
  simp only [comp_apply, proj_mk, hs.proj_apply y hy]

/-- **Naturality of the holonomy representation.** Let `f` be a smooth map between the total spaces
of two principal `G`-bundles, equivariant for the right actions and lying over a continuous map `h`
of the bases, and let `A'` be a flat connection form on the target. The holonomy representation of
the pullback `f^* A'` based at a point `x₀` over `b` is the holonomy representation of `A'` based
at `f x₀`, composed with the map `π₁(B, b) →* π₁(B', h b)` induced by `h`. -/
theorem holonomy_mpullback (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA' : IsConnectionForm A') (hF : gaugeCurvature β A' = 0)
    (hf : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x) {h : C(B, B')}
    (hfh : ∀ x, ManifoldTotalSpace.proj G Q (f x) = h (ManifoldTotalSpace.proj G P x))
    (hp : IsQuotientCoveringMap
      (proj : WithHorizontalLeafTopology (SmoothForm.mpullback f hf A') → B) Gᵐᵒᵖ)
    (hq : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A' → B') Gᵐᵒᵖ)
    {b : B} {b' : B'} (hb : h b = b') {x₀ : ManifoldTotalSpace G P}
    (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomy hp x₀ hx₀ = (holonomy hq (f x₀) ((hfh x₀).trans ((congrArg h hx₀).trans hb))).comp
      (FundamentalGroup.mapOfEq h hb) := by
  refine MonoidHom.ext fun γ ↦ ?_
  -- `f` is a map of the leaf coverings over `h`, so it carries monodromy along `γ` to monodromy
  -- along its image.
  let F : C(WithHorizontalLeafTopology (SmoothForm.mpullback f hf A'),
      WithHorizontalLeafTopology A') :=
    ⟨fun x ↦ ⟨f x.toTotalSpace⟩, continuous_mk_mpullback hβ hA' hF hf hfg⟩
  have hF' : proj ∘ F = h ∘ proj := funext fun x ↦ by
    simpa only [comp_apply, proj_def, F, ContinuousMap.coe_mk] using hfh x.toTotalSpace
  have hm := hp.isCoveringMap.coe_monodromy_mapOfEq hq.isCoveringMap hF' hb γ
    ⟨⟨x₀⟩, (proj_mk x₀).trans hx₀⟩
    ⟨⟨f x₀⟩, (proj_mk (f x₀)).trans ((hfh x₀).trans ((congrArg h hx₀).trans hb))⟩ rfl
  rw [MonoidHom.comp_apply, eq_comm, holonomy_eq_iff_coe_monodromyPerm_eq hq,
    IsCoveringMap.coe_monodromyPerm, hm, ← IsCoveringMap.coe_monodromyPerm,
    coe_monodromyPerm_eq_op_holonomy_smul hp x₀ hx₀ γ]
  simp only [F, ContinuousMap.coe_mk, hfg]

/-- **Naturality of the holonomy representation over a fixed base.** Let `f` be a smooth map
between the total spaces of two principal `G`-bundles over the same base, equivariant for the right
actions and preserving the fibres, and let `A'` be a flat connection form on the target. The
holonomy representation of the pullback `f^* A'` based at `x₀` is the holonomy representation of
`A'` based at `f x₀`. -/
theorem holonomy_mpullback_of_proj_eq {Q : B → Type*} [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] [ContMDiffFiberBundle ∞ G Q IB IG]
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G Q) EG 1}
    {f : ManifoldTotalSpace G P → ManifoldTotalSpace G Q}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA' : IsConnectionForm A') (hF : gaugeCurvature β A' = 0)
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f)
    (hfg : ∀ (g : G) (x : ManifoldTotalSpace G P), f (op g • x) = op g • f x)
    (hfh : ∀ x, ManifoldTotalSpace.proj G Q (f x) = ManifoldTotalSpace.proj G P x)
    (hp : IsQuotientCoveringMap
      (proj : WithHorizontalLeafTopology (SmoothForm.mpullback f hf A') → B) Gᵐᵒᵖ)
    (hq : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A' → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomy hp x₀ hx₀ = holonomy hq (f x₀) ((hfh x₀).trans hx₀) := by
  rw [holonomy_mpullback hβ hA' hF hf hfg (h := ContinuousMap.id B) hfh hp hq rfl hx₀]
  exact MonoidHom.ext fun γ ↦ congrArg (holonomy hq (f x₀) _) (FundamentalGroup.mapOfEq_id _ γ)

end TauCeti.PrincipalBundle.WithHorizontalLeafTopology
