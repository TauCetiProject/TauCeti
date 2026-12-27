/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The horizontal lift of the universal cover of the base of a flat connection

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B`, let `x₀` be a point of
the total space over `b₀`, and assume that the base and group models are finite dimensional and
boundaryless. Let `ρ : π₁(B, b₀) →* G` be the holonomy representation based at
`x₀` (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`). The total space with the leaf
topology of `A` covers `B`, and the universal cover `X` of `B` is simply connected, so the covering
projection `X → B` lifts uniquely to a map `s : X → P` which is continuous for the leaf topology
and sends the constant path `e₀` to `x₀`. This file constructs this **horizontal lift**
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`) and proves that it is
smooth, horizontal, and equivariant for the holonomy representation:

`s (γ • e) = s e · ρ(γ)⁻¹`.

The lift `s` trivializes the pullback of `(P, A)` to the universal cover. If `B` is path connected,
every point of `P` is of the form `s e · g`. Equivariant objects on `P`, such as tensorial forms,
then give rise to `π₁(B, b₀)`-equivariant objects on `X`.

## Main definitions

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`: the horizontal lift
  `s : X → P` with `s e₀ = x₀`.

## Main results

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift_smul_basepointLift`: the
  lift of the deck translate `γ • e₀` is `x₀ · ρ(γ)⁻¹`.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift_smul`: equivariance under
  the fundamental group.
* `WithHorizontalLeafTopology.exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift`, in the
  namespace `TauCeti.PrincipalBundle`: near every point, the lift is a horizontal local section
  composed with the covering projection.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.contMDiff_universalCoverLift`: smoothness.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.mfderiv_universalCoverLift_mem`:
  horizontality.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift_comp_eq_horizontalLift`:
  a differentiable curve in the universal cover lifts horizontally over its projection.
* `TauCeti.PrincipalBundle.IsConnectionForm.proj_horizontalLift_of_gaugeCurvature_eq_zero`:
  a differentiable curve lifts horizontally from any point over its initial value.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_ofCurve_of_gaugeCurvature_eq_zero`:
  the holonomy representation evaluates a differentiable loop by horizontal lift.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_eq_of_homotopic`: differentiable paths
  homotopic relative to their endpoints give the same parallel transport.
* `TauCeti.PrincipalBundle.IsConnectionForm.holonomy_eq_holonomy_of_homotopic`: differentiable
  loops homotopic relative to the endpoints have equal holonomy.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Volume I, Interscience,
  1963, Chapter II, §9 (flat connections and the holonomy homomorphism).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold
open TauCeti.UniversalCover (basepointLift proj_basepointLift monodromy_basepointLift)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace WithHorizontalLeafTopology

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

section Lift

variable (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

include hp hx₀ in
/-- The covering projection of the universal cover lifts to the total space with the leaf topology,
with prescribed value at the constant path. -/
private theorem existsUnique_continuousMap_lift :
    ∃! F : C(UniversalCover b₀, WithHorizontalLeafTopology A),
      F (basepointLift b₀) = ⟨x₀⟩ ∧ proj ∘ F = UniversalCover.proj :=
  hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨UniversalCover.proj, UniversalCover.continuous_proj b₀⟩ _ _
    ((proj_mk x₀).trans (hx₀.trans (proj_basepointLift b₀).symm))

/-- The horizontal lift as a continuous map into the total space with the leaf topology. -/
private def leafLift : C(UniversalCover b₀, WithHorizontalLeafTopology A) :=
  (existsUnique_continuousMap_lift hp x₀ hx₀).choose

private theorem proj_comp_leafLift :
    proj ∘ leafLift hp x₀ hx₀ = (UniversalCover.proj : UniversalCover b₀ → B) :=
  (existsUnique_continuousMap_lift hp x₀ hx₀).choose_spec.1.2

/-- The **horizontal lift of the universal cover** of the base of a flat connection `A`, based at a
point `x₀` over `b₀`: the unique lift `s : X → P` of the covering projection of the universal cover
that is continuous for the leaf topology of `A` and sends the constant path at `b₀` to `x₀`. -/
def universalCoverLift (e : UniversalCover b₀) : ManifoldTotalSpace G P :=
  (leafLift hp x₀ hx₀ e).toTotalSpace

/-- The horizontal lift sends the constant path at `b₀` to `x₀`. Not `@[simp]`: `simp` first
rewrites the constant path by `TauCeti.UniversalCover.basepointLift_coe`. -/
theorem universalCoverLift_basepointLift :
    universalCoverLift hp x₀ hx₀ (basepointLift b₀) = x₀ :=
  congrArg toTotalSpace (existsUnique_continuousMap_lift hp x₀ hx₀).choose_spec.1.1

/-- The horizontal lift lies over the covering projection of the universal cover. -/
@[simp]
theorem proj_universalCoverLift (e : UniversalCover b₀) :
    ManifoldTotalSpace.proj G P (universalCoverLift hp x₀ hx₀ e) = e.proj :=
  (proj_def _).symm.trans (congrFun (proj_comp_leafLift hp x₀ hx₀) e)

/-- The horizontal lift is continuous for the leaf topology. -/
theorem continuous_mk_universalCoverLift :
    Continuous fun e ↦ (⟨universalCoverLift hp x₀ hx₀ e⟩ : WithHorizontalLeafTopology A) :=
  (leafLift hp x₀ hx₀).continuous

/-- **Uniqueness of the horizontal lift**: a lift of the covering projection of the universal cover
that is continuous for the leaf topology and sends the constant path to `x₀` is the horizontal
lift. -/
theorem eq_universalCoverLift {s : UniversalCover b₀ → ManifoldTotalSpace G P}
    (hs : Continuous fun e ↦ (⟨s e⟩ : WithHorizontalLeafTopology A))
    (hsp : ∀ e, ManifoldTotalSpace.proj G P (s e) = e.proj) (hs₀ : s (basepointLift b₀) = x₀) :
    s = universalCoverLift hp x₀ hx₀ := by
  have h := (existsUnique_continuousMap_lift hp x₀ hx₀).unique (y₁ := ⟨_, hs⟩)
    ⟨WithHorizontalLeafTopology.ext hs₀, funext fun e ↦ (proj_mk _).trans (hsp e)⟩
    (existsUnique_continuousMap_lift hp x₀ hx₀).choose_spec.1
  exact funext fun e ↦ congrArg toTotalSpace (DFunLike.congr_fun h e)

/-- The horizontal lift sends the deck translate of the constant path by `γ` to
`x₀ · ρ(γ)⁻¹`. -/
theorem universalCoverLift_smul_basepointLift (γ : FundamentalGroup B b₀) :
    universalCoverLift hp x₀ hx₀ (γ • (basepointLift b₀ : UniversalCover b₀)) =
      op (holonomy hp x₀ hx₀ γ)⁻¹ • x₀ := by
  -- A map of coverings of `B` intertwines their monodromies.
  have hf := proj_comp_leafLift hp x₀ hx₀
  have h := congrArg Subtype.val ((UniversalCover.isCoveringMap b₀).fiberMap_monodromy
    hp.isCoveringMap (leafLift hp x₀ hx₀) hf (γ⁻¹).toPath (basepointLift b₀))
  have he₀ : Function.fiberMap (leafLift hp x₀ hx₀) hf b₀ (basepointLift b₀) =
      ⟨⟨x₀⟩, (proj_mk x₀).trans hx₀⟩ :=
    Subtype.ext ((Function.fiberMap_apply_coe _ _ _ _).trans
      (existsUnique_continuousMap_lift hp x₀ hx₀).choose_spec.1.1)
  rw [Function.fiberMap_apply_coe, monodromy_basepointLift, he₀, inv_inv] at h
  have h' := coe_monodromyPerm_eq_op_holonomy_smul hp x₀ hx₀ γ⁻¹
  rw [IsCoveringMap.coe_monodromyPerm] at h'
  rw [← map_inv]
  exact congrArg toTotalSpace (h.trans h')

variable [PrincipalBundle G P]

/-- **Equivariance of the horizontal lift**: `s (γ • e) = s e · ρ(γ)⁻¹`, where `ρ` is the holonomy
representation based at `x₀`. -/
theorem universalCoverLift_smul (hA : IsConnectionForm A) (γ : FundamentalGroup B b₀)
    (e : UniversalCover b₀) :
    universalCoverLift hp x₀ hx₀ (γ • e) =
      op (holonomy hp x₀ hx₀ γ)⁻¹ • universalCoverLift hp x₀ hx₀ e := by
  -- Both `e ↦ s (γ • e) · ρ(γ)` and `s` are lifts of the projection with value `x₀` at `e₀`.
  have h := eq_universalCoverLift hp x₀ hx₀
    (s := fun e ↦ op (holonomy hp x₀ hx₀ γ) • universalCoverLift hp x₀ hx₀ (γ • e))
    ((continuous_const_smul hA (op (holonomy hp x₀ hx₀ γ))).comp
      ((continuous_mk_universalCoverLift hp x₀ hx₀).comp
        (ContinuousConstSMul.continuous_const_smul γ)))
    (fun e ↦ by rw [ManifoldTotalSpace.proj_smul, proj_universalCoverLift,
      UniversalCover.proj_smul])
    (by rw [universalCoverLift_smul_basepointLift, op_inv, smul_inv_smul])
  rw [← congrFun h e, op_inv, inv_smul_smul]

end Lift

/-! ### Smoothness and horizontality -/

section Smooth

variable [PrincipalBundle G P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless]
  (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
  (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

include hA hF in
/-- **The horizontal lift is locally a horizontal section.** Near every point `e` of the universal
cover, the horizontal lift is `σ ∘ π` for a horizontal local section `σ` of `P` over a
neighbourhood of `π e`, where `π` is the covering projection. -/
theorem exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift (e : UniversalCover b₀) :
    ∃ (σ : B → ManifoldTotalSpace G P) (U : Set B), IsOpen U ∧ e.proj ∈ U ∧
      IsHorizontalSectionOn A σ U ∧
      universalCoverLift hp x₀ hx₀ =ᶠ[𝓝 e] fun e' ↦ σ e'.proj := by
  obtain ⟨σ, U, hU, hσ, hx⟩ :=
    exists_isHorizontalSectionOn_mem_image_mk hA hF ⟨universalCoverLift hp x₀ hx₀ e⟩
  -- A point `σ c` of the lift lies over `c`.
  have key {e' : UniversalCover b₀} {c : B} (hc : c ∈ U)
      (h : (⟨σ c⟩ : WithHorizontalLeafTopology A) = ⟨universalCoverLift hp x₀ hx₀ e'⟩) :
      c = e'.proj ∧ universalCoverLift hp x₀ hx₀ e' = σ e'.proj := by
    have hs : σ c = universalCoverLift hp x₀ hx₀ e' := congrArg toTotalSpace h
    have hc' : c = e'.proj := by
      rw [← proj_universalCoverLift hp x₀ hx₀ e', ← hs, hσ.proj_apply c hc]
    exact ⟨hc', by rw [← hs, ← hc']⟩
  obtain ⟨c, hc, h⟩ := id hx
  refine ⟨σ, U, hU, (key hc h).1 ▸ hc, hσ, ?_⟩
  filter_upwards [(continuous_mk_universalCoverLift hp x₀ hx₀).continuousAt.preimage_mem_nhds
    ((isOpen_image_mk hσ hU).mem_nhds hx)] with e' ⟨c', hc', h'⟩
  exact (key hc' h').2

include hA hF in
/-- **The horizontal lift is smooth.** -/
theorem contMDiff_universalCoverLift :
    ContMDiff IB (IB.prod IG) ∞ (universalCoverLift hp x₀ hx₀) := fun e ↦ by
  obtain ⟨σ, U, hU, heU, hσ, h⟩ :=
    exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift hA hF hp x₀ hx₀ e
  exact ((hσ.contMDiffOn.contMDiffAt (hU.mem_nhds heU)).comp e
    (UniversalCover.contMDiff_proj b₀).contMDiffAt).congr_of_eventuallyEq h

include hA hF in
/-- **The horizontal lift is horizontal**: its differential takes values in the horizontal
distribution of `A`. -/
theorem mfderiv_universalCoverLift_mem (e : UniversalCover b₀) (v : TangentSpace IB e) :
    mfderiv IB (IB.prod IG) (universalCoverLift hp x₀ hx₀) e v ∈
      horizontalDistribution A (universalCoverLift hp x₀ hx₀ e) := by
  obtain ⟨σ, U, hU, heU, hσ, h⟩ :=
    exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift hA hF hp x₀ hx₀ e
  -- Read the claim as the vanishing of `(s^* A)_e v`, which only depends on `s` near `e`.
  refine mem_horizontalDistribution.2 ((mpullback_apply_one (F := EG) _ A.val e v).symm.trans
    ?_)
  rw [h.mpullback_eq, mpullback_apply_one, ← comp_def σ, mfderiv_comp_apply e
    (hσ.mdifferentiableAt hU heU) (UniversalCover.mdifferentiable_proj b₀ e)]
  exact mem_horizontalDistribution.1 (hσ.mfderiv_mem _ heU _)

include hA hF in
/-- **The horizontal lift along a curve**: the image of a differentiable curve `C` in the universal
cover under the universal lift is the horizontal lift of `π ∘ C` in the base, where `π` is the
covering projection. -/
theorem universalCoverLift_comp_eq_horizontalLift {C : ℝ → UniversalCover b₀}
    (hC : MDifferentiable 𝓘(ℝ, ℝ) IB C) (s : ℝ) :
    universalCoverLift hp x₀ hx₀ ∘ C =
      horizontalLift A (UniversalCover.proj ∘ C) s (universalCoverLift hp x₀ hx₀ (C s)) := by
  have hsd := (contMDiff_universalCoverLift hA hF hp x₀ hx₀).mdifferentiable (by simp)
  exact hA.eq_horizontalLift (hsd.comp hC)
    ((isHorizontalMap_iff.2 (mfderiv_universalCoverLift_mem hA hF hp x₀ hx₀)).comp hC
      fun _ ↦ hsd _) (fun t ↦ proj_universalCoverLift hp x₀ hx₀ _) s

end Smooth

end WithHorizontalLeafTopology

/-! ### Transport of differentiable curves by flat connections -/

variable [PrincipalBundle G P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless]

namespace IsConnectionForm

open WithHorizontalLeafTopology (isQuotientCoveringMap_proj proj_universalCoverLift
  universalCoverLift_basepointLift universalCoverLift_comp_eq_horizontalLift)

/-- For a flat principal connection with finite-dimensional boundaryless base and group models,
the horizontal lift of a differentiable curve from a point over its starting value projects to
the curve. Lift the curve through the universal cover and compose with its horizontal lift. -/
theorem proj_horizontalLift_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) {c : ℝ → B} (hc : MDifferentiable 𝓘(ℝ, ℝ) IB c) {s : ℝ}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = c s) (t : ℝ) :
    ManifoldTotalSpace.proj G P (horizontalLift A c s x₀ t) = c t := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  obtain ⟨C, ⟨hC, hCs, hproj⟩, -⟩ := UniversalCover.existsUnique_mdifferentiable_lifts
    (x₀ := c s) hc s (basepointLift (c s)) (proj_basepointLift (c s))
  have hp := isQuotientCoveringMap_proj hA hF
  have hlift := universalCoverLift_comp_eq_horizontalLift hA hF hp x₀ hx₀ hC s
  rw [hCs, universalCoverLift_basepointLift, hproj] at hlift
  rw [← hlift, comp_apply, proj_universalCoverLift]
  exact congrFun hproj t

/-- For a flat principal connection with finite-dimensional boundaryless base and group models,
the representation evaluates a differentiable loop by the holonomy of its horizontal lift. -/
theorem holonomy_ofCurve_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) {b : B}
    {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) {c : ℝ → B}
    (hc : MDifferentiable 𝓘(ℝ, ℝ) IB c) {s t : ℝ} (hs : c s = b) (ht : c t = b) :
    WithHorizontalLeafTopology.holonomy (isQuotientCoveringMap_proj hA hF) x₀ hx₀
      (FundamentalGroup.ofCurve hc.continuous hs ht) = holonomy A c s t x₀ :=
  WithHorizontalLeafTopology.holonomy_ofCurve_of_proj_horizontalLift hA
    (isQuotientCoveringMap_proj hA hF) hx₀ hc.continuous hs ht
    fun _ ↦ hA.proj_horizontalLift_of_gaugeCurvature_eq_zero hF hc (hx₀.trans hs.symm) _

open scoped unitInterval

variable {x₀ : ManifoldTotalSpace G P} {a b : B} {c c' : ℝ → B}

/-- **Homotopy invariance of flat transport.** For a flat principal connection with
finite-dimensional boundaryless base and group models, differentiable curves agreeing on
`[0, 1]` with paths homotopic relative to their endpoints give the same parallel transport from
time `0` to time `1`. For an initial point outside the starting fibre both lifts are constant. -/
theorem horizontalLift_eq_of_homotopic (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
    {γ γ' : Path a b} (h : γ.Homotopic γ') (hc : MDifferentiable 𝓘(ℝ, ℝ) IB c)
    (hc' : MDifferentiable 𝓘(ℝ, ℝ) IB c') (hγc : ∀ t : I, γ t = c t) (hγc' : ∀ t : I, γ' t = c' t) :
    horizontalLift A c 0 x₀ 1 = horizontalLift A c' 0 x₀ 1 := by
  have h₀ : a = c 0 := by simpa using hγc 0
  have h₀' : a = c' 0 := by simpa using hγc' 0
  by_cases hx₀ : ManifoldTotalSpace.proj G P x₀ = a
  · exact WithHorizontalLeafTopology.horizontalLift_eq_of_homotopicRel_of_proj hA
      (isQuotientCoveringMap_proj hA hF).isCoveringMap
      (γ := γ.toContinuousMap) (γ' := γ'.toContinuousMap) h
      (fun u ↦ (hA.proj_horizontalLift_of_gaugeCurvature_eq_zero hF hc (hx₀.trans h₀) u).trans
        (hγc u).symm)
      (fun u ↦ (hA.proj_horizontalLift_of_gaugeCurvature_eq_zero hF hc' (hx₀.trans h₀') u).trans
        (hγc' u).symm)
  · rw [horizontalLift_of_proj_ne A c 0 x₀ (by rwa [← h₀]),
      horizontalLift_of_proj_ne A c' 0 x₀ (by rwa [← h₀'])]

/-- **Homotopy invariance of flat holonomy.** For a flat principal connection with
finite-dimensional boundaryless base and group models, differentiable curves agreeing on
`[0, 1]` with paths homotopic relative to their endpoints have the same holonomy from time `0`
to time `1`. This includes based loops. For distinct endpoints or a point outside the starting
fibre both holonomies are trivial. -/
theorem holonomy_eq_holonomy_of_homotopic (hA : IsConnectionForm A)
    (hF : gaugeCurvature β A = 0) {γ γ' : Path a b} (h : γ.Homotopic γ')
    (hc : MDifferentiable 𝓘(ℝ, ℝ) IB c) (hc' : MDifferentiable 𝓘(ℝ, ℝ) IB c')
    (hγc : ∀ t : I, γ t = c t) (hγc' : ∀ t : I, γ' t = c' t) :
    holonomy A c 0 1 x₀ = holonomy A c' 0 1 x₀ :=
  holonomy_congr (hA.horizontalLift_eq_of_homotopic hF h hc hc' hγc hγc')

end IsConnectionForm

end TauCeti.PrincipalBundle
