/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The horizontal lift of the universal cover of the base of a flat connection

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` whose leaf projection is a
quotient covering for `Gᵐᵒᵖ`. Fix a point `x₀` of the total space over `b₀`, and let
`ρ : π₁(B, b₀) →* G` be the holonomy representation based at `x₀`
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`). The universal cover `X`
based at `b₀` is simply connected. Its projection `X → B` lifts uniquely to a map `s : X → P`
continuous for the leaf topology and sending the constant path `e₀` to `x₀`. This file constructs
this **horizontal lift** (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`)
and proves smoothness, horizontality and equivariance for the holonomy representation.
The lift, its uniqueness, smoothness and horizontality require only an ordinary leaf covering.
The equivariance law uses the quotient action and reads

`s (γ • e) = s e · ρ(γ)⁻¹`.

In other words `s` trivializes the pullback of `(P, A)` to the universal cover. Every point of
`P` over the path component of `b₀` is of the form `s e · g`. Objects on `P` which are equivariant
under `G`, such as tensorial forms, become objects on `X` which are equivariant under `π₁(B, b₀)`.

## Main definitions

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`: the horizontal lift
  `s : X → P` with `s e₀ = x₀`.

## Main results

* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift_smul_basepointLift`: the
  lift of the deck translate `γ • e₀` is `x₀ · ρ(γ)⁻¹`.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift_smul`: equivariance under
  the fundamental group.
* `IsCoveringMap.contMDiff_universalCoverLift`: smoothness.
* `IsCoveringMap.mfderiv_universalCoverLift_mem`:
  horizontality.
* `IsCoveringMap.universalCoverLift_comp_eq_horizontalLift`:
  along a differentiable curve the lift is the horizontal lift of the projected curve.
* `TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomySet_eq_range_holonomy`: the
  holonomies of `C²` loops form the range of the holonomy representation.
* `TauCeti.PrincipalBundle.IsConnectionForm.centralizer_holonomySet_eq_centralizer_range_holonomy`:
  the two descriptions give the same centralizer.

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
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace WithHorizontalLeafTopology

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

section Lift

variable (hp : IsCoveringMap (proj : WithHorizontalLeafTopology A → B)) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

include hp hx₀ in
/-- The covering projection of the universal cover lifts to the total space with the leaf topology,
with prescribed value at the constant path. -/
private theorem existsUnique_continuousMap_lift :
    ∃! F : C(UniversalCover b₀, WithHorizontalLeafTopology A),
      F (basepointLift b₀) = ⟨x₀⟩ ∧ proj ∘ F = UniversalCover.proj :=
  hp.existsUnique_continuousMap_lifts
    ⟨UniversalCover.proj, UniversalCover.continuous_proj b₀⟩ _ _
    ((proj_mk x₀).trans (hx₀.trans (proj_basepointLift b₀).symm))

/-- The horizontal lift as a continuous map into the total space with the leaf topology. -/
private def leafLift : C(UniversalCover b₀, WithHorizontalLeafTopology A) :=
  (existsUnique_continuousMap_lift hp x₀ hx₀).choose

private theorem proj_comp_leafLift :
    proj ∘ leafLift hp x₀ hx₀ = (UniversalCover.proj : UniversalCover b₀ → B) :=
  (existsUnique_continuousMap_lift hp x₀ hx₀).choose_spec.1.2

/-- Suppose the leaf projection of `A` is a covering.
The **horizontal lift of the universal cover**, based at a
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

end Lift

section Equivariance

variable [∀ b, MulAction Gᵐᵒᵖ (P b)]

variable (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-- The horizontal lift sends the deck translate of the constant path by `γ` to
`x₀ · ρ(γ)⁻¹`. -/
theorem universalCoverLift_smul_basepointLift (γ : FundamentalGroup B b₀) :
    universalCoverLift hp.isCoveringMap x₀ hx₀ (γ • (basepointLift b₀ : UniversalCover b₀)) =
      op (holonomy hp x₀ hx₀ γ)⁻¹ • x₀ := by
  -- A map of coverings of `B` intertwines their monodromies.
  have hf := proj_comp_leafLift hp.isCoveringMap x₀ hx₀
  have h := congrArg Subtype.val ((UniversalCover.isCoveringMap b₀).fiberMap_monodromy
    hp.isCoveringMap (leafLift hp.isCoveringMap x₀ hx₀) hf (γ⁻¹).toPath (basepointLift b₀))
  have he₀ : Function.fiberMap (leafLift hp.isCoveringMap x₀ hx₀) hf b₀ (basepointLift b₀) =
      ⟨⟨x₀⟩, (proj_mk x₀).trans hx₀⟩ :=
    Subtype.ext ((Function.fiberMap_apply_coe _ _ _ _).trans
      (existsUnique_continuousMap_lift hp.isCoveringMap x₀ hx₀).choose_spec.1.1)
  rw [Function.fiberMap_apply_coe, monodromy_basepointLift, he₀, inv_inv] at h
  have h' := coe_monodromyPerm_eq_op_holonomy_smul hp x₀ hx₀ γ⁻¹
  rw [IsCoveringMap.coe_monodromyPerm] at h'
  rw [← map_inv]
  exact congrArg toTotalSpace (h.trans h')

/-- **Equivariance of the horizontal lift**: `s (γ • e) = s e · ρ(γ)⁻¹`, where `ρ` is the holonomy
representation based at `x₀`. -/
theorem universalCoverLift_smul (γ : FundamentalGroup B b₀)
    (e : UniversalCover b₀) :
    universalCoverLift hp.isCoveringMap x₀ hx₀ (γ • e) =
      op (holonomy hp x₀ hx₀ γ)⁻¹ • universalCoverLift hp.isCoveringMap x₀ hx₀ e := by
  -- Both `e ↦ s (γ • e) · ρ(γ)` and `s` are lifts of the projection with value `x₀` at `e₀`.
  have h := eq_universalCoverLift hp.isCoveringMap x₀ hx₀
    (s := fun e ↦ op (holonomy hp x₀ hx₀ γ) • universalCoverLift hp.isCoveringMap x₀ hx₀ (γ • e))
    (((hp.continuous_const_smul (op (holonomy hp x₀ hx₀ γ))).comp
      ((continuous_mk_universalCoverLift hp.isCoveringMap x₀ hx₀).comp
        (ContinuousConstSMul.continuous_const_smul γ))).congr fun _ ↦ smul_mk _ _)
    (fun e ↦ by rw [ManifoldTotalSpace.proj_smul, proj_universalCoverLift,
      UniversalCover.proj_smul])
    (by rw [universalCoverLift_smul_basepointLift hp, op_inv, smul_inv_smul])
  rw [← congrFun h e, op_inv, inv_smul_smul]

end Equivariance

/-! ### Smoothness and horizontality -/

section Smooth

variable (hp : IsCoveringMap (proj : WithHorizontalLeafTopology A → B)) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-- **The horizontal lift is smooth.** Locally it is a horizontal section composed with the
covering projection. -/
theorem _root_.IsCoveringMap.contMDiff_universalCoverLift :
    ContMDiff IB (IB.prod IG) ∞ (universalCoverLift hp x₀ hx₀) := fun e ↦ by
  obtain ⟨ξ, U, hU, heU, hξ, h⟩ :=
    hp.continuous.exists_isHorizontalSectionOn_eventuallyEq_of_continuous_mk
      (continuous_mk_universalCoverLift hp x₀ hx₀) (proj_universalCoverLift hp x₀ hx₀) e
  exact ((hξ.contMDiffOn.contMDiffAt (hU.mem_nhds heU)).comp e
    (UniversalCover.contMDiff_proj b₀).contMDiffAt).congr_of_eventuallyEq h

/-- **The horizontal lift is horizontal**: its differential takes values in the horizontal
distribution of `A`. -/
theorem _root_.IsCoveringMap.mfderiv_universalCoverLift_mem
    (e : UniversalCover b₀) (v : TangentSpace IB e) :
    mfderiv IB (IB.prod IG) (universalCoverLift hp x₀ hx₀) e v ∈
      horizontalDistribution A (universalCoverLift hp x₀ hx₀ e) :=
  (hp.continuous.isHorizontalMap_of_continuous_mk (IM := IB)
    (continuous_mk_universalCoverLift hp x₀ hx₀)).mfderiv_mem e v

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (hA : IsConnectionForm A)

include hA in
/-- Suppose the leaf projection of a principal connection is a covering. The horizontal
lift of the universal covering map `π` sends a differentiable curve `C` to the horizontal lift
of the projected curve `π ∘ C` through its value at time `s`. -/
theorem _root_.IsCoveringMap.universalCoverLift_comp_eq_horizontalLift
    {C : ℝ → UniversalCover b₀}
    (hC : MDifferentiable 𝓘(ℝ, ℝ) IB C) (s : ℝ) :
    universalCoverLift hp x₀ hx₀ ∘ C =
      horizontalLift A (UniversalCover.proj ∘ C) s (universalCoverLift hp x₀ hx₀ (C s)) := by
  have hsd := (hp.contMDiff_universalCoverLift x₀ hx₀).mdifferentiable (by simp)
  exact hA.eq_horizontalLift
    (hsd.comp hC) ((isHorizontalMap_iff.2 (hp.mfderiv_universalCoverLift_mem x₀ hx₀)).comp
      hC fun _ ↦ hsd _) (fun t ↦ proj_universalCoverLift hp x₀ hx₀ _) s

end Smooth

variable [∀ b, MulAction Gᵐᵒᵖ (P b)]

section Holonomy

variable (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

variable [PrincipalBundle G P] (hA : IsConnectionForm A)

include hA in
/-- Suppose the leaf projection of a principal connection is a quotient covering. A differentiable
curve in the universal cover from the constant path to its translate by `γ⁻¹` projects to a loop
whose holonomy is the value of the holonomy representation at `γ`. -/
theorem _root_.IsQuotientCoveringMap.holonomy_proj_eq
    {γ : FundamentalGroup B b₀} {C : ℝ → UniversalCover b₀}
    (hC : MDifferentiable 𝓘(ℝ, ℝ) IB C) {s t : ℝ} (hs : C s = basepointLift b₀)
    (ht : C t = γ⁻¹ • (basepointLift b₀ : UniversalCover b₀)) :
    PrincipalBundle.holonomy A (UniversalCover.proj ∘ C) s t x₀ = holonomy hp x₀ hx₀ γ := by
  apply holonomy_eq_of_horizontalLift_eq
  have he := congrFun (hp.isCoveringMap.universalCoverLift_comp_eq_horizontalLift x₀ hx₀ hA hC s) t
  rw [comp_apply, hs, ht, universalCoverLift_basepointLift,
    universalCoverLift_smul_basepointLift hp, map_inv, inv_inv] at he
  exact he.symm

end Holonomy

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- For a principal connection whose leaf projection is a quotient covering, the holonomies of `C²`
loops form the range of the holonomy representation. To realize a representation value, project
a `C²` curve from the constant path to its deck translate. -/
theorem holonomySet_eq_range_holonomy [PrincipalBundle G P] (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap (proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ) {b : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    holonomySet A x₀ = range (holonomy hp x₀ hx₀) := by
  refine Subset.antisymm ?_ ?_
  · intro _ hh
    obtain ⟨γ, s, t, hγ, hs, hts, rfl⟩ := mem_holonomySet.1 hh
    exact ⟨_, holonomy_ofCurve hA hp hx₀ (hγ.mdifferentiable two_ne_zero)
      (hs.trans hx₀) (hts.trans (hs.trans hx₀))⟩
  rintro _ ⟨γ, rfl⟩
  have := IB.locallyPathConnectedSpace_of_chartedSpace B
  have := IB.semilocallySimplyConnectedSpace B
  obtain ⟨C, hC, h₀, h₁⟩ := exists_contMDiff_curve (I := IB) (n := 2)
    (basepointLift b : UniversalCover b) (γ⁻¹ • (basepointLift b : UniversalCover b))
  have hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 (UniversalCover.proj ∘ C) :=
    (UniversalCover.contMDiff_proj b).comp hC
  have h₀' : (UniversalCover.proj ∘ C) 0 = b := by rw [comp_apply, h₀ 0 le_rfl, proj_basepointLift]
  have h₁' : (UniversalCover.proj ∘ C) 1 = b := by
    rw [comp_apply, h₁ 1 le_rfl, UniversalCover.proj_smul, proj_basepointLift]
  exact mem_holonomySet.2 ⟨_, 0, 1, hc, h₀'.trans hx₀.symm, h₁'.trans h₀'.symm,
    hp.holonomy_proj_eq x₀ hx₀ hA (hC.mdifferentiable two_ne_zero) (h₀ 0 le_rfl) (h₁ 1 le_rfl)⟩

end WithHorizontalLeafTopology

variable [∀ b, MulAction Gᵐᵒᵖ (P b)]

/-- For a principal connection whose leaf projection is a quotient covering, the holonomies of `C²`
loops and the image of the holonomy representation have the same centralizer. -/
theorem IsConnectionForm.centralizer_holonomySet_eq_centralizer_range_holonomy
    [PrincipalBundle G P] (hA : IsConnectionForm A)
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology A → B) Gᵐᵒᵖ)
    {b : B} {x₀ : ManifoldTotalSpace G P} (hx₀ : ManifoldTotalSpace.proj G P x₀ = b) :
    Subgroup.centralizer (holonomySet A x₀) =
      Subgroup.centralizer (range (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)) := by
  rw [WithHorizontalLeafTopology.holonomySet_eq_range_holonomy hA hp x₀ hx₀]

end TauCeti.PrincipalBundle
