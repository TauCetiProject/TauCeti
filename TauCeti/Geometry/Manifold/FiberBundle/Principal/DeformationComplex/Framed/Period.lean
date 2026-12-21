/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.DeRham.Period
public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# Periods of the framed deformation space of a flat connection

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B`, with Lie algebra `𝔤`,
fix a point `x₀` of the total space over `b`, and let `ρ : π₁(B, b) →* G` be the holonomy
representation of `A` based at `x₀`.

**The lift of the universal cover.** Parallel transport from `x₀` along the paths from `b` defines
a map `Φ : UniversalCover b → P` from the universal cover of `B` based at `b`
(`TauCeti.PrincipalBundle.IsConnectionForm.universalCoverLift`): the point `[γ]` of the universal
cover, a homotopy class of paths from `b`, goes to the endpoint of the lift of `γ` through `x₀` in
the leaf covering of the flat connection. It lies over the projection, `π (Φ e) = e.proj`, sends
the base point to `x₀`, and intertwines the deck transformations with the holonomy:
`Φ (g • e) = Φ e · ρ(g)⁻¹` (`TauCeti.PrincipalBundle.IsConnectionForm.universalCoverLift_smul`).
Near every point it is a horizontal local section composed with the projection of the universal
cover, so it is smooth and horizontal, and it pulls `A` back to `0`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_universalCoverLift`).

**Periods.** Pulling back along `Φ` trivializes the deformation complex: for a tensorial form `a`
the pullback of `d_A a` is `d (Φ^* a)`, since `Φ^* A = 0`. So for a tensorial one-form `a` with
`d_A a = 0` the form `Φ^* a` is a closed `𝔤`-valued one-form on the simply connected universal
cover, and its integral from the base point `e₀` to `g • e₀` does not depend on the path. This is
the **period** of `a` along `g ∈ π₁(B, b)` (`TauCeti.PrincipalBundle.adPeriod`):

`c_a(g) = ∫_{e₀}^{g • e₀} Φ^* a`.

* **Cocycle identity.** Since `Φ ∘ (g • ·) = R_{ρ(g)⁻¹} ∘ Φ` and `R_h^* a = Ad(h⁻¹) a`, the
  periods form a group `1`-cocycle of the adjoint representation `Ad ∘ ρ`:
  `c_a(g h) = Ad(ρ g) (c_a h) + c_a g` (`TauCeti.PrincipalBundle.adPeriod_mul`).
* **Exact forms.** For a section `ξ` of the adjoint bundle, `Φ^* (d_A ξ) = d (ξ ∘ Φ)`, so the
  periods of `d_A ξ` are the coboundary of the value `ξ(x₀)`:
  `c_(d_A ξ)(g) = Ad(ρ g) (ξ x₀) - ξ x₀`
  (`TauCeti.PrincipalBundle.adPeriod_adCovariantDeriv`).

Hence the periods vanish on the covariant derivatives of the sections vanishing at `x₀`, and they
descend to the framed deformation space
`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.period`). The resulting map
`T_fr → Z¹(π₁(B, b); 𝔤_(Ad ρ))` carries the coboundary `𝔤 → T_fr` of the framed deformation space
to the coboundary `v ↦ (g ↦ Ad(ρ g) v - v)` of group cohomology
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.period_coboundary`). This is the de Rham side of
the comparison of the framed deformation space with the group cocycles of the holonomy
representation. The bijectivity of the period map is not proved here.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.universalCoverLift`: the lift `UniversalCover b → P`
  of the universal cover by parallel transport from `x₀`.
* `TauCeti.PrincipalBundle.adPeriod`: the periods of the closed tensorial one-forms.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.period`: the periods on the framed deformation
  space.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_universalCoverLift`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_universalCoverLift_mem`: the lift is smooth
  and horizontal.
* `TauCeti.PrincipalBundle.IsConnectionForm.universalCoverLift_smul`: it intertwines the deck
  transformations with the holonomy.
* `TauCeti.PrincipalBundle.adPeriod_mul`: the periods form a `1`-cocycle of `Ad ∘ ρ`.
* `TauCeti.PrincipalBundle.adPeriod_adCovariantDeriv`: the periods of `d_A ξ` are the coboundary
  of `ξ(x₀)`.
* `TauCeti.PrincipalBundle.adFramedDeformationSpace.period_coboundary`: the period map carries the
  coboundary of the framed deformation space to the coboundary of group cohomology.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1.2 (the tangent space of the representation variety and the de Rham complex of a
  flat bundle).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set Topology
open scoped ContDiff Manifold Topology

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
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace IsConnectionForm

variable (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0) (x₀ : ManifoldTotalSpace G P)

/-! ### The lift of the universal cover -/

/-- **The lift of the universal cover by parallel transport** from a point `x₀` of the total space,
for a flat connection: the point `[γ]` of the universal cover of `B` based at the projection of
`x₀`, a homotopy class of paths, goes to the endpoint of the lift of `γ` through `x₀` in the leaf
covering of the connection. -/
def universalCoverLift (e : UniversalCover (ManifoldTotalSpace.proj G P x₀)) :
    ManifoldTotalSpace G P :=
  ((WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF).isCoveringMap.monodromy e.path
    ⟨⟨x₀⟩, WithHorizontalLeafTopology.proj_mk x₀⟩ : WithHorizontalLeafTopology A).toTotalSpace

/-- The lift of a point of the universal cover lies over its projection. -/
@[simp]
theorem proj_universalCoverLift (e : UniversalCover (ManifoldTotalSpace.proj G P x₀)) :
    ManifoldTotalSpace.proj G P (hA.universalCoverLift hβ hF x₀ e) = e.proj := by
  rw [universalCoverLift, ← WithHorizontalLeafTopology.proj_def]
  exact ((WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF).isCoveringMap.monodromy
    e.path ⟨⟨x₀⟩, WithHorizontalLeafTopology.proj_mk x₀⟩).property

/-- The lift of the base point of the universal cover is `x₀`. -/
theorem universalCoverLift_basepointLift :
    hA.universalCoverLift hβ hF x₀ (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
      UniversalCover _) = x₀ := by
  rw [universalCoverLift, UniversalCover.basepointLift_coe]
  simp [IsCoveringMap.monodromy_refl]

/-- **The lift of the universal cover intertwines the deck transformations with the holonomy**:
`Φ (g • e) = Φ e · ρ(g)⁻¹` for the holonomy representation `ρ` based at `x₀`. The deck
transformation `g` prepends the loop `g⁻¹`, along which parallel transport sends `x₀` to
`x₀ · ρ(g)⁻¹`, and parallel transport commutes with the right action. -/
theorem universalCoverLift_smul (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀))
    (e : UniversalCover (ManifoldTotalSpace.proj G P x₀)) :
    hA.universalCoverLift hβ hF x₀ (g • e) =
      op (WithHorizontalLeafTopology.holonomy
        (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g)⁻¹ •
        hA.universalCoverLift hβ hF x₀ e := by
  rcases e with ⟨y, q⟩
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF
  have hg : hp.isCoveringMap.monodromy g⁻¹.toPath ⟨⟨x₀⟩, WithHorizontalLeafTopology.proj_mk x₀⟩ =
      hp.toPermFiber _ (op (WithHorizontalLeafTopology.holonomy hp x₀ rfl g)⁻¹)
        ⟨⟨x₀⟩, WithHorizontalLeafTopology.proj_mk x₀⟩ := by
    refine Subtype.ext ?_
    have h := WithHorizontalLeafTopology.coe_monodromyPerm_eq_op_holonomy_smul hp x₀ rfl g⁻¹
    rw [IsCoveringMap.coe_monodromyPerm, map_inv] at h
    exact h.trans (by simp)
  rw [universalCoverLift, universalCoverLift, UniversalCover.smul_mk,
    IsCoveringMap.monodromy_trans_apply, hg, IsQuotientCoveringMap.monodromy_toPermFiber]
  simp

end IsConnectionForm

variable (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0) (x₀ : ManifoldTotalSpace G P)

/-- The **adjoint action of the holonomy**: the representation `Ad ∘ ρ` of the fundamental group
`π₁(B, b₀)` on `𝔤`, for the holonomy representation `ρ` of a flat connection based at `x₀`. The
periods are `1`-cocycles of this representation (`TauCeti.PrincipalBundle.adPeriod_mul`). -/
def adHolonomyRepresentation :
    Representation ℝ (FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) EG where
  toFun g := (Lie.adjointContinuousLinearMap (I := IG) (WithHorizontalLeafTopology.holonomy
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g) :
      GroupLieAlgebra IG G →ₗ[ℝ] GroupLieAlgebra IG G)
  map_one' := by
    ext v
    rw [map_one, Lie.adjointContinuousLinearMap_one]
    rfl
  map_mul' g h := by
    ext v
    rw [map_mul, Lie.adjointContinuousLinearMap_mul]
    rfl

@[simp]
theorem adHolonomyRepresentation_apply
    (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) (v : EG) :
    adHolonomyRepresentation hβ hA hF x₀ g v =
      Lie.adjointContinuousLinearMap (I := IG) (WithHorizontalLeafTopology.holonomy
        (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g) v := by
  rfl

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

namespace IsConnectionForm

variable (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0) (x₀ : ManifoldTotalSpace G P)

/-- The lift of the universal cover is the lift `F` of the projection through the leaf covering
with `F e₀ = x₀`: a map of coverings intertwines monodromy, and the monodromy of the universal
cover along the class `e.path` sends the base point to `e`. -/
private theorem exists_continuous_eq_universalCoverLift :
    ∃ F : C(UniversalCover (ManifoldTotalSpace.proj G P x₀), WithHorizontalLeafTopology A),
      ∀ e, F e = ⟨hA.universalCoverLift hβ hF x₀ e⟩ := by
  set b := ManifoldTotalSpace.proj G P x₀
  have hq := (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF).isCoveringMap
  obtain ⟨F, ⟨hF₀, hFp⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨UniversalCover.proj, UniversalCover.continuous_proj b⟩
    (UniversalCover.basepointLift b) (⟨x₀⟩ : WithHorizontalLeafTopology A)
    ((WithHorizontalLeafTopology.proj_mk x₀).trans (UniversalCover.proj_basepointLift b).symm)
  refine ⟨F, fun e ↦ ?_⟩
  have h := congrArg Subtype.val ((UniversalCover.isCoveringMap b).fiberMap_monodromy hq F hFp
    e.path (UniversalCover.basepointLift b))
  have he₀ : Function.fiberMap F hFp b (UniversalCover.basepointLift b) =
      ⟨⟨x₀⟩, WithHorizontalLeafTopology.proj_mk x₀⟩ :=
    Subtype.ext ((Function.fiberMap_apply_coe _ _ _ _).trans hF₀)
  have hmon : ((UniversalCover.isCoveringMap b).monodromy e.path
      (UniversalCover.basepointLift b) : UniversalCover b) = e := by
    rw [show UniversalCover.basepointLift b = ⟨UniversalCover.mk b (.refl b), rfl⟩ from
      Subtype.ext (UniversalCover.basepointLift_coe b), UniversalCover.monodromy_mk,
      Path.Homotopic.Quotient.refl_trans]
  rw [Function.fiberMap_apply_coe, hmon, he₀] at h
  exact h

/-- **The lift of the universal cover is continuous for the leaf topology.** -/
theorem continuous_universalCoverLift_mk :
    Continuous fun e : UniversalCover (ManifoldTotalSpace.proj G P x₀) ↦
      (⟨hA.universalCoverLift hβ hF x₀ e⟩ : WithHorizontalLeafTopology A) := by
  obtain ⟨F, hF'⟩ := hA.exists_continuous_eq_universalCoverLift hβ hF x₀
  exact F.continuous.congr hF'

/-- **Near each point, the lift of the universal cover is a horizontal local section composed with
the projection.** -/
theorem exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift
    (e : UniversalCover (ManifoldTotalSpace.proj G P x₀)) :
    ∃ (s : B → ManifoldTotalSpace G P) (U : Set B), IsOpen U ∧ e.proj ∈ U ∧
      IsHorizontalSectionOn A s U ∧
        hA.universalCoverLift hβ hF x₀ =ᶠ[𝓝 e] fun e' ↦ s e'.proj := by
  obtain ⟨U, hU, hpU, s, hs, hsp⟩ :=
    hA.exists_isHorizontalSectionOn_of_gaugeCurvature_eq_zero hβ hF
      (hA.universalCoverLift hβ hF x₀ e)
  rw [proj_universalCoverLift] at hpU hsp
  refine ⟨s, U, hU, hpU, hs, ?_⟩
  -- The image of `s` over `U` is open for the leaf topology and contains the lift of `e`.
  have hW := (WithHorizontalLeafTopology.isOpen_image_mk hs hU).preimage
    (hA.continuous_universalCoverLift_mk hβ hF x₀)
  filter_upwards [hW.mem_nhds ⟨e.proj, hpU, congrArg WithHorizontalLeafTopology.mk hsp⟩]
    with e' ⟨c, hc, hce'⟩
  have hce : s c = hA.universalCoverLift hβ hF x₀ e' :=
    congrArg WithHorizontalLeafTopology.toTotalSpace hce'
  have hc' : c = e'.proj := by
    rw [← hs.proj_apply c hc, hce, proj_universalCoverLift]
  rw [← hce, hc']

/-- **The lift of the universal cover is smooth.** -/
theorem contMDiff_universalCoverLift :
    ContMDiff IB (IB.prod IG) ∞ (hA.universalCoverLift hβ hF x₀) := fun e ↦ by
  obtain ⟨s, U, hU, heU, hs, heq⟩ :=
    hA.exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift hβ hF x₀ e
  exact (((hs.contMDiffOn.contMDiffAt (hU.mem_nhds heU)).comp e
    (UniversalCover.contMDiff_proj (I := IB) _).contMDiffAt)).congr_of_eventuallyEq heq

/-- **The lift of the universal cover is horizontal**: its differential takes values in the
horizontal distribution of the connection. -/
theorem mfderiv_universalCoverLift_mem (e : UniversalCover (ManifoldTotalSpace.proj G P x₀))
    (v : TangentSpace IB e) :
    mfderiv IB (IB.prod IG) (hA.universalCoverLift hβ hF x₀) e v ∈
      horizontalDistribution A (hA.universalCoverLift hβ hF x₀ e) := by
  obtain ⟨s, U, hU, heU, hs, heq⟩ :=
    hA.exists_isHorizontalSectionOn_eventuallyEq_universalCoverLift hβ hF x₀ e
  have hd := ((hs.mdifferentiableAt hU heU).hasMFDerivAt.comp e
    ((UniversalCover.mdifferentiable_proj (I := IB) _) e).hasMFDerivAt).congr_of_eventuallyEq_abuse
    heq
  have hx : hA.universalCoverLift hβ hF x₀ e = s e.proj := heq.eq_of_nhds
  rw [hd.mfderiv]
  -- The two sides differ only in the base point `Φ e = s e.proj` of their tangent spaces.
  have key : ∀ y : ManifoldTotalSpace G P, y = s e.proj → ∀ w : TangentSpace (IB.prod IG) y,
      w = (mfderiv IB (IB.prod IG) s e.proj (mfderiv IB IB UniversalCover.proj e v) :
        TangentSpace (IB.prod IG) y) → w ∈ horizontalDistribution A y := by
    rintro y rfl w rfl
    exact hs.mfderiv_mem _ heU _
  exact key _ hx _ rfl

/-- **The lift of the universal cover pulls the connection back to zero.** -/
theorem mpullback_universalCoverLift :
    SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
      (hA.contMDiff_universalCoverLift hβ hF x₀) A = 0 :=
  Subtype.ext <| funext fun e ↦ ContinuousAlternatingMap.ext fun v ↦ by
    have h := mem_horizontalDistribution.mp (hA.mfderiv_universalCoverLift_mem hβ hF x₀ e (v 0))
    have hv : (fun i ↦ mfderiv IB (IB.prod IG) (hA.universalCoverLift hβ hF x₀) e (v i)) =
        ![mfderiv IB (IB.prod IG) (hA.universalCoverLift hβ hF x₀) e (v 0)] :=
      funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [SmoothForm.mpullback_apply, hv, h]
    rfl

/-- **Pulling back along the lift of the universal cover trivializes the covariant exterior
derivative**: `Φ^* (d_A b) = d (Φ^* b)` for a one-form `b`, since `Φ^* A = 0`. -/
theorem mpullback_universalCoverLift_gaugeCovariantExtDeriv
    (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
        (hA.contMDiff_universalCoverLift hβ hF x₀) (gaugeCovariantExtDeriv β A b) =
      mextDerivₗ IB 1 (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
        (hA.contMDiff_universalCoverLift hβ hF x₀) b) := by
  rw [mpullback_gaugeCovariantExtDeriv, hA.mpullback_universalCoverLift hβ hF x₀,
    gaugeCovariantExtDeriv_zero]

/-- **Pulling back along the lift of the universal cover trivializes the covariant derivative**:
`Φ^* (d_A ξ) = d (Φ^* ξ)` for a function `ξ`, since `Φ^* A = 0`. -/
theorem mpullback_universalCoverLift_gaugeCovariantDeriv
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) :
    SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
        (hA.contMDiff_universalCoverLift hβ hF x₀) (gaugeCovariantDeriv β A ξ) =
      mextDerivₗ IB 0 (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
        (hA.contMDiff_universalCoverLift hβ hF x₀) ξ) := by
  rw [mpullback_gaugeCovariantDeriv, hA.mpullback_universalCoverLift hβ hF x₀,
    ← gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv, gaugeCovariantExtDeriv_zero]

end IsConnectionForm

/-! ### Periods -/

variable [T2Space B]

omit [T2Space B] in
/-- The pullback along the lift of the universal cover of a tensorial one-form `b` with
`d_A b = 0` is closed. -/
private theorem mextDeriv_mpullback_universalCoverLift
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mextDeriv (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
      (hA.contMDiff_universalCoverLift hβ hF x₀)
        ((b : adTensorialForms G P IB IG 1) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).val = 0 := by
  have hb : gaugeCovariantExtDeriv β A
      ((b : adTensorialForms G P IB IG 1) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) =
      0 := by
    rw [← coe_adCovariantExtDeriv hβ hA, LinearMap.mem_ker.mp b.property, ZeroMemClass.coe_zero]
  have h := hA.mpullback_universalCoverLift_gaugeCovariantExtDeriv hβ hF x₀
    ((b : adTensorialForms G P IB IG 1) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  rw [hb, map_zero] at h
  rw [← mextDerivₗ_apply, ← h]
  rfl

/-- The path class from the base point of the universal cover to its translate by `g`, unique
since the universal cover is simply connected. -/
private def basePathClass (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) :
    Path.Homotopic.Quotient (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
      UniversalCover (ManifoldTotalSpace.proj G P x₀))
      (g • (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
        UniversalCover (ManifoldTotalSpace.proj G P x₀))) :=
  .mk (PathConnectedSpace.somePath _ _)

/-- The **periods** of a flat connection form `A` based at a point `x₀` of the total space. For a
tensorial one-form `b` with `d_A b = 0` and an element `g` of the fundamental group `π₁(B, b₀)`
of the base at the projection `b₀` of `x₀`, the period `c_b(g)` is the integral of the closed form
`Φ^* b` from the base point of the universal cover to its translate by `g`, where `Φ` is the lift
of the universal cover by parallel transport from `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.universalCoverLift`). The periods form a `1`-cocycle of
the adjoint action of the holonomy representation (`TauCeti.PrincipalBundle.adPeriod_mul`). -/
def adPeriod : LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ]
    (FundamentalGroup B (ManifoldTotalSpace.proj G P x₀) → EG) where
  toFun b g := pathClassIntegral (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
    (hA.contMDiff_universalCoverLift hβ hF x₀)
      ((b : adTensorialForms G P IB IG 1) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).val (basePathClass x₀ g)
  map_add' b b' := funext fun g ↦ by
    simp only [Submodule.coe_add, map_add, Pi.add_apply]
    exact pathClassIntegral_add ((SmoothForm.isSmoothForm _).of_le (by simp))
      (mextDeriv_mpullback_universalCoverLift hβ hA hF x₀ b)
      ((SmoothForm.isSmoothForm _).of_le (by simp))
      (mextDeriv_mpullback_universalCoverLift hβ hA hF x₀ b') _
  map_smul' c b := funext fun g ↦ by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, Pi.smul_apply]
    exact pathClassIntegral_smul c _

/-- The period of `b` along `g` is the integral of `Φ^* b` along any path class from the base
point of the universal cover to its translate by `g`. -/
theorem adPeriod_apply (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀))
    (γ : Path.Homotopic.Quotient (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
      UniversalCover (ManifoldTotalSpace.proj G P x₀))
      (g • (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
        UniversalCover (ManifoldTotalSpace.proj G P x₀)))) :
    adPeriod hβ hA hF x₀ b g = pathClassIntegral (SmoothForm.mpullback
      (hA.universalCoverLift hβ hF x₀) (hA.contMDiff_universalCoverLift hβ hF x₀)
        ((b : adTensorialForms G P IB IG 1) :
          SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)).val γ := by
  rw [Subsingleton.elim γ (basePathClass x₀ g)]
  rfl

omit [T2Space B] in
/-- The pullback of `Φ^* b` along a deck transformation `g` is `Ad(ρ g) (Φ^* b)`, since
`Φ (g • e) = Φ e · ρ(g)⁻¹` and `R_h^* b = Ad(h⁻¹) b`. -/
private theorem mpullback_smul_mpullback_universalCoverLift
    (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀))
    (b : adTensorialForms G P IB IG 1) :
    SmoothForm.mpullback (fun e ↦ g • e) (contMDiff_const_smul (I := IB) (n := ∞) g)
        (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
          (hA.contMDiff_universalCoverLift hβ hF x₀)
          (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) =
      SmoothForm.mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG)
          (WithHorizontalLeafTopology.holonomy
            (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g))
        (SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
          (hA.contMDiff_universalCoverLift hβ hF x₀)
          (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) := by
  set k := (WithHorizontalLeafTopology.holonomy
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g)⁻¹
  have hcomp : hA.universalCoverLift hβ hF x₀ ∘ (fun e ↦ g • e) =
      (fun y : ManifoldTotalSpace G P ↦ op k • y) ∘ hA.universalCoverLift hβ hF x₀ :=
    funext fun e ↦ hA.universalCoverLift_smul hβ hF x₀ g e
  rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _
      ((contMDiff_const_smul (I := IB.prod IG) (op k)).comp
        (hA.contMDiff_universalCoverLift hβ hF x₀)) hcomp,
    ← SmoothForm.mpullback_mpullback _ _ (hA.contMDiff_universalCoverLift hβ hF x₀)
      (contMDiff_const_smul (I := IB.prod IG) (op k)),
    (mem_adTensorialForms.1 b.property).mpullback_op_smul,
    SmoothForm.mpullback_mapCoeff (F := EG) (G := EG)
      (Lie.adjointContinuousLinearMap (I := IG) k⁻¹),
    inv_inv]

/-- **The periods form a group `1`-cocycle** of the adjoint action `Ad ∘ ρ` of the holonomy
representation `ρ` based at `x₀`: `c_b(g h) = Ad(ρ g) (c_b h) + c_b g`. -/
theorem adPeriod_mul (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (g h : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) :
    adPeriod hβ hA hF x₀ b (g * h) =
      adHolonomyRepresentation hβ hA hF x₀ g (adPeriod hβ hA hF x₀ b h) +
        adPeriod hβ hA hF x₀ b g := by
  set e₀ := (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
    UniversalCover (ManifoldTotalSpace.proj G P x₀))
  set φ := SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
    (hA.contMDiff_universalCoverLift hβ hF x₀)
    ((b : adTensorialForms G P IB IG 1) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  have hφ : IsSmoothForm IB 1 φ.val := (SmoothForm.isSmoothForm _).of_le (by simp)
  have hφc : mextDeriv φ.val = 0 := mextDeriv_mpullback_universalCoverLift hβ hA hF x₀ b
  -- A path from `g • e₀` to `(g h) • e₀`: the translate by `g` of a path from `e₀` to `h • e₀`.
  set γ₂ : Path.Homotopic.Quotient (g • e₀) ((g * h) • e₀) :=
    ((basePathClass x₀ h).map ⟨fun e ↦ g • e, continuous_const_smul g⟩).cast rfl (mul_smul g h e₀)
  rw [adPeriod_apply hβ hA hF x₀ b (g * h) ((basePathClass x₀ g).trans γ₂),
    pathClassIntegral_trans, add_comm, adHolonomyRepresentation_apply]
  congr 1
  rw [pathClassIntegral_cast, ← pathClassIntegral_mpullback
      ((contMDiff_const_smul (I := IB) (n := ∞) g).of_le (by simp)) hφ hφc,
    ← SmoothForm.coe_mpullback _ (contMDiff_const_smul (I := IB) (n := ∞) g),
    mpullback_smul_mpullback_universalCoverLift,
    SmoothForm.coe_mapCoeff (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG)
      (WithHorizontalLeafTopology.holonomy
        (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA hF) x₀ rfl g))]
  exact pathClassIntegral_mapCoeff (F := EG) (G := EG) _ hφ hφc _

/-- The period along the identity of the fundamental group vanishes. -/
@[simp]
theorem adPeriod_one (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adPeriod hβ hA hF x₀ b 1 = 0 := by
  simpa using adPeriod_mul hβ hA hF x₀ b 1 1

/-- **The periods of an exact form are a coboundary.** For a section `ξ` of the adjoint bundle,
the periods of `d_A ξ` are `c_(d_A ξ)(g) = Ad(ρ g) (ξ x₀) - ξ x₀`: the pullback `Φ^* (d_A ξ)` is the
differential of `ξ ∘ Φ`, and `Φ (g • e₀) = x₀ · ρ(g)⁻¹`. -/
theorem adPeriod_adCovariantDeriv (ξ : adTensorialForms G P IB IG 0)
    (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) :
    adPeriod hβ hA hF x₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ g =
      adHolonomyRepresentation hβ hA hF x₀ g (evalAdTensorialForms IB IG x₀ ξ) -
        evalAdTensorialForms IB IG x₀ ξ := by
  set e₀ := (UniversalCover.basepointLift (ManifoldTotalSpace.proj G P x₀) :
    UniversalCover (ManifoldTotalSpace.proj G P x₀))
  set ψ := SmoothForm.mpullback (hA.universalCoverLift hβ hF x₀)
    (hA.contMDiff_universalCoverLift hβ hF x₀)
    ((ξ : adTensorialForms G P IB IG 0) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)
  -- The value of `ψ = ξ ∘ Φ` at a point `e` is the value of `ξ` at `Φ e`.
  have hψ (e : UniversalCover (ManifoldTotalSpace.proj G P x₀)) : ψ.val e 0 =
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
        (hA.universalCoverLift hβ hF x₀ e) 0 := by
    rw [SmoothForm.mpullback_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  have h := pathClassIntegral_mextDeriv ((SmoothForm.isSmoothForm ψ).of_le (by simp))
    (basePathClass x₀ g)
  rw [← mextDerivₗ_apply, ← hA.mpullback_universalCoverLift_gaugeCovariantDeriv hβ hF x₀, hψ,
    hψ, hA.universalCoverLift_smul hβ hF x₀, hA.universalCoverLift_basepointLift hβ hF x₀,
    (mem_adTensorialForms.1 ξ.property).apply_op_smul_zero, inv_inv] at h
  rw [adPeriod_apply hβ hA hF x₀ _ g (basePathClass x₀ g), adHolonomyRepresentation_apply,
    evalAdTensorialForms_apply]
  simpa only [coe_adCovariantDeriv] using h

/-- The periods of the covariant derivative of a section vanishing at `x₀` vanish. -/
private theorem adPeriod_eq_zero_of_mem (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (hb : b ∈ ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
      (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype) :
    adPeriod hβ hA hF x₀ b = 0 := by
  obtain ⟨ξ, hξ, hξb⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hb)
  have hb' : b = ⟨adCovariantDeriv hβ hA ξ,
      adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA hF ξ⟩ :=
    Subtype.ext hξb.symm
  funext g
  rw [hb', adPeriod_adCovariantDeriv, LinearMap.mem_ker.1 hξ, map_zero, sub_zero, Pi.zero_apply]

namespace adFramedDeformationSpace

/-- The **periods on the framed deformation space** of a flat connection: the periods
`TauCeti.PrincipalBundle.adPeriod` of the closed tensorial one-forms vanish on the covariant
derivatives of the sections of the adjoint bundle vanishing at `x₀`, so they descend to
`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`. The image consists of `1`-cocycles of
the adjoint action of the holonomy (`TauCeti.PrincipalBundle.adFramedDeformationSpace.period_mul`).
-/
def period : adFramedDeformationSpace hβ hA x₀ →ₗ[ℝ]
    (FundamentalGroup B (ManifoldTotalSpace.proj G P x₀) → EG) :=
  Submodule.liftQ _ (adPeriod hβ hA hF x₀) fun b hb ↦
    LinearMap.mem_ker.2 (adPeriod_eq_zero_of_mem hβ hA hF x₀ b hb)

/-- The periods of the class of a closed tensorial one-form are its periods. -/
@[simp]
theorem period_mk (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    period hβ hA hF x₀ (mk hβ hA x₀ b) = adPeriod hβ hA hF x₀ b := by
  rw [mk_apply, period, Submodule.liftQ_apply]

/-- **The periods on the framed deformation space are `1`-cocycles** of the adjoint action
`Ad ∘ ρ` of the holonomy representation. -/
theorem period_mul (t : adFramedDeformationSpace hβ hA x₀)
    (g h : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) :
    period hβ hA hF x₀ t (g * h) =
      adHolonomyRepresentation hβ hA hF x₀ g (period hβ hA hF x₀ t h) +
        period hβ hA hF x₀ t g := by
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA x₀ t
  simp only [period_mk, adPeriod_mul]

/-- **The period map carries the coboundary of the framed deformation space to the coboundary of
group cohomology**: the periods of the coboundary of `v ∈ 𝔤` are `g ↦ Ad(ρ g) v - v`. -/
theorem period_coboundary (v : EG) (g : FundamentalGroup B (ManifoldTotalSpace.proj G P x₀)) :
    period hβ hA hF x₀ (coboundary hβ hA x₀ hF v) g =
      adHolonomyRepresentation hβ hA hF x₀ g v - v := by
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [evalAdTensorialForms_apply, coboundary_eval, period_mk, adPeriod_adCovariantDeriv,
    evalAdTensorialForms_apply]

end adFramedDeformationSpace

end TauCeti.PrincipalBundle
