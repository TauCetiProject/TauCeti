/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.CentralCurvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward.Naturality
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

/-!
# De Rham and group cohomology for central curvature

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected σ-compact
Hausdorff base without boundary, with Lie algebra `𝔤`, and suppose that its curvature is
**central**: every bracket `[F_A(v, w), z]` vanishes. This holds for flat connections, and also for
the Yang–Mills connections over a surface with a fixed central curvature, such as the projectively
flat connections on a unitary bundle of nonzero degree. The connection induced on the adjoint bundle
`ad P` is then flat, although `A` need not be, and `A` has in general no holonomy representation
`π₁(B, b₀) → G`, only the adjoint holonomy representation `σ` of `π₁(B, b₀)` on `𝔤`
(`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`). This file shows that the
comparison of the deformation complex of `A` with group cohomology only depends on the adjoint
bundle: the framed deformation space `T_fr` of `A` at `x₀`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is isomorphic to the space of cocycles
`Z¹(π₁(B, b₀); σ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁`).
On the class of a loop with holonomy `h`, the cocycle of `[b]` takes the value `-Ad(h) v`, where `v`
is the integral of `b` along the horizontal lift of the loop through `x₀`. Every class of
`π₁(B, b₀)` contains such a loop, so this determines the isomorphism. The coboundary of `v ∈ 𝔤` in
`T_fr` corresponds to the group coboundary `γ ↦ σ(γ) v - v`.

**Method.** The case of a flat connection
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`) is applied to a
flat companion of `A` (`TauCeti.PrincipalBundle.IsConnectionForm.exists_isFlatCompanion`): a flat
connection `A'` on the extension of structure group `Q = P ×_φ H` along
`φ = Ad ⊕ 1 : G → GL(𝔤 × ℝ)`, with the canonical map `f : P → Q` and `G`-equivariant linear maps
`N : 𝔤 → 𝔥` and `r : 𝔥 → 𝔤` with `r ∘ N = 1`. They give maps of tensorial forms which commute
with the covariant derivatives: the extension `b ↦ N_* b` with `f^* (N_* b) = N ∘ b`
(`TauCeti.PrincipalBundle.extendAdTensorialForms`), and the restriction `η ↦ r ∘ f^* η`
(`TauCeti.PrincipalBundle.restrictAdTensorialForms`), which is a left inverse of it. So the
deformation complex of `A` is a direct summand of that of `A'`.

The horizontal lift of the universal cover to `Q` through `f(x₀)` takes its values in `f(P)`,
because along each smooth path it is the image of a horizontal lift to `P`. Hence the holonomies of
`A'` lie in `φ(G)`, and the period cocycle of `N_* (r ∘ f^* η)` is `N ∘ r` applied to that of `η`.
It follows that `b ↦ r ∘ (period cocycle of N_* b)` is a surjection of the closed forms onto
`Z¹(π₁(B, b₀); σ)` whose kernel consists of the forms `d_A ξ` with `ξ(x₀) = 0`. Its values on loops
do not depend on the companion: the period of `N_* b` for `A'` along a loop is `N` of the period of
`b` for `A`, and the holonomy of `A'` is `φ` of that of `A`.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁`:
  the isomorphism `T_fr ≃ Z¹(π₁(B, b₀); σ)`.

## Main results

* `IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁_mk_ofCurve`,
  `IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁_ofCurve` (in the namespace
  `TauCeti.PrincipalBundle`): its values on the classes of `C²` loops, which determine it.
* `IsConnectionForm.coe_adFramedDeformationSpaceEquivAdHolonomyCocycles₁_coboundary` (in the
  namespace `TauCeti.PrincipalBundle`): compatibility with the coboundaries.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (connections with central curvature and
  representations of central extensions of the fundamental group).
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the comparison for flat connections).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756 (the local theory at a central value of the curvature).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj proj_fiberwiseMap)
open TauCeti.UniversalCover (basepointLift)
open TauCeti.PrincipalBundle.WithHorizontalLeafTopology (universalCoverLift
  contMDiff_universalCoverLift universalCoverLift_basepointLift)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type} {G : Type*}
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

/-! ### The period map of a flat companion -/

section Companion

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]
  {β' : EH →L[ℝ] EH →L[ℝ] EH} {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ∀ b, P b → Q b} {φ : G →* H} {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG}

namespace IsFlatCompanion

variable [PrincipalBundle G P] [PrincipalBundle H Q] [FiniteDimensional ℝ EH]
  [IH.Boundaryless] [IB.Boundaryless]

/-! #### The horizontal lift of the universal cover -/

variable [FiniteDimensional ℝ EB] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B]
  (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A')) Hᵐᵒᵖ) {b₀ : B}
  {x₀ : ManifoldTotalSpace G P} (hx₀ : proj H Q (fiberwiseMap f x₀) = b₀)

/-- **Reduction of the horizontal lift**: the horizontal lift of the universal cover to `Q` based at
a point of the image of `P` takes its values in the image of `P`, because along every smooth path it
is the image of a horizontal lift to `P`. -/
private theorem exists_fiberwiseMap_eq (h : IsFlatCompanion β β' A A' f φ N r)
    (e : UniversalCover b₀) :
    ∃ p : ManifoldTotalSpace G P,
      fiberwiseMap f p = universalCoverLift hp (fiberwiseMap f x₀) hx₀ e := by
  have : CompleteSpace EH := FiniteDimensional.completeSpace ℝ EH
  have : CompleteSpace EG :=
    ContinuousLinearMap.HasLeftInverse.completeSpace (L := N) ⟨r, h.retract⟩
  obtain ⟨c, -, hc⟩ := (PathConnectedSpace.somePath
    (basepointLift b₀ : UniversalCover b₀) e).exists_homotopic_contMDiff_extend (J := IB) ⊤
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (UniversalCover.proj ∘ c.extend) :=
    ((UniversalCover.contMDiff_proj b₀).comp hc).of_le (by simp)
  have h₁ := WithHorizontalLeafTopology.universalCoverLift_comp_eq_horizontalLift
    h.isConnectionForm' h.flat hp _ hx₀ (hc.mdifferentiable (by simp)) 0
  have hx₀' : proj G P x₀ = (UniversalCover.proj ∘ c.extend) 0 := by
    rw [comp_apply, c.extend_zero, UniversalCover.proj_basepointLift, ← hx₀, proj_fiberwiseMap]
  refine ⟨horizontalLift A (UniversalCover.proj ∘ c.extend) 0 x₀ 1, ?_⟩
  rw [h.isConnectionForm.fiberwiseMap_horizontalLift h.isConnectionForm' h.mpullback_eq hγ hx₀']
  have h₂ := congrFun h₁ 1
  rw [comp_apply, c.extend_one, c.extend_zero, universalCoverLift_basepointLift] at h₂
  exact h₂.symm

/-- The horizontal primitives of two closed forms on `Q` whose pullbacks to `P` are related by a
coefficient map are related by the same coefficient map. -/
private theorem horizontalPrimitive_eq (h : IsFlatCompanion β β' A A' f φ N r) {T : EH →L[ℝ] EH}
    {η η' : LinearMap.ker (adCovariantExtDeriv h.lie' h.isConnectionForm')}
    (hη : SmoothForm.mpullback _ h.contMDiff η'.val.val =
      SmoothForm.mapCoeff T (SmoothForm.mpullback _ h.contMDiff η.val.val))
    (e : UniversalCover b₀) :
    (IsConnectionForm.horizontalPrimitive h.lie' h.isConnectionForm' h.flat hp _ hx₀ η').val e 0 =
      T ((IsConnectionForm.horizontalPrimitive h.lie' h.isConnectionForm' h.flat hp _ hx₀
        η).val e 0) := by
  have hs := contMDiff_universalCoverLift h.isConnectionForm' h.flat hp _ hx₀
  -- The values of the two forms at points of the image of `P` are related by `T`.
  have key (y : ManifoldTotalSpace H Q) (hy : ∃ p : ManifoldTotalSpace G P, fiberwiseMap f p = y)
      (v : Fin 1 → TangentSpace (IB.prod IH) y) : η'.val.val.val y v = T (η.val.val.val y v) := by
    obtain ⟨p, rfl⟩ := hy
    exact (mem_adTensorialForms.1 η.val.property).apply_fiberwiseMap_eq
      (mem_adTensorialForms.1 η'.val.property) h.contMDiff hη p v
  refine (IsConnectionForm.horizontalPrimitive_apply_eq_sub h.lie' h.isConnectionForm' h.flat hp _
    hx₀ (f := SmoothForm.mapCoeff T (IsConnectionForm.horizontalPrimitive h.lie'
      h.isConnectionForm' h.flat hp _ hx₀ η)) ?_ e).trans ?_
  · rw [SmoothForm.mextDerivₗ_mapCoeff, IsConnectionForm.mextDerivₗ_horizontalPrimitive]
    refine SmoothBundleForm.ext fun e v ↦ ?_
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply _ hs,
      SmoothForm.mpullback_apply _ hs]
    exact (key _ (h.exists_fiberwiseMap_eq hp hx₀ e) _).symm
  · have h₀ := IsConnectionForm.horizontalPrimitive_basepointLift h.lie' h.isConnectionForm' h.flat
      hp _ hx₀ η
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, h₀,
      map_zero T, sub_zero]

/-! #### The period map -/

variable [FiniteDimensional ℝ EG] [IG.Boundaryless]

/-- The extension of closed forms. -/
private def extendKer (h : IsFlatCompanion β β' A A' f φ N r) :
    LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm) →ₗ[ℝ]
      LinearMap.ker (adCovariantExtDeriv h.lie' h.isConnectionForm') :=
  (extendAdTensorialForms 1 h.contMDiff h.map_op_smul h.map_ad).restrict fun b hb ↦ by
    rw [LinearMap.mem_ker, IsConnectionForm.adCovariantExtDeriv_extendAdTensorialForms h.lie h.lie'
      h.isConnectionForm h.isConnectionForm' h.contMDiff_hom h.map_op_smul h.mpullback_eq h.map_ad,
      LinearMap.mem_ker.1 hb, map_zero]

/-- If `b = r ∘ f^* η`, the period cocycle of the extension `N_* b` is `N ∘ r` applied to the period
cocycle of `η`. -/
private theorem periodCocycle_extendKer (h : IsFlatCompanion β β' A A' f φ N r)
    {η : LinearMap.ker (adCovariantExtDeriv h.lie' h.isConnectionForm')}
    {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    (hb : b.val = restrictAdTensorialForms 1 h.contMDiff h.map_op_smul h.retract_ad η.val)
    (γ : FundamentalGroup B b₀) :
    IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀ (h.extendKer b) γ =
      N (r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀ η γ)) := by
  rw [IsConnectionForm.periodCocycle_apply, IsConnectionForm.periodCocycle_apply]
  refine h.horizontalPrimitive_eq hp hx₀ (T := N ∘L r) ?_ _
  refine (mpullback_extendAdTensorialForms h.contMDiff h.map_op_smul h.map_ad b.val).trans ?_
  rw [hb, coe_restrictAdTensorialForms]
  exact SmoothBundleForm.ext fun x v ↦ by
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearMap.comp_apply]

variable {σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)}
  (hσ : ∀ γ, ∃ g : G, WithHorizontalLeafTopology.holonomy hp _ hx₀ γ = φ g ∧
    σ γ = Lie.adjointRepresentation ℝ IG G g)

omit [PrincipalBundle G P] [PrincipalBundle H Q] [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]
  [IG.Boundaryless] [IH.Boundaryless] [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
include hσ in
/-- The retraction `r` intertwines the adjoint holonomy representation of the flat companion with
the adjoint holonomy representation `σ` of `A`. -/
private theorem retract_adHolonomyRep_ρ (h : IsFlatCompanion β β' A A' f φ N r)
    (γ : FundamentalGroup B b₀) (T : EH) :
    r ((adHolonomyRep hp _ hx₀).ρ γ T) = σ γ (r T) := by
  obtain ⟨g, hg, hσg⟩ := hσ γ
  refine (congrArg r ((adHolonomyRep_ρ_apply hp _ hx₀ γ T).trans ?_)).trans
    ((h.retract_ad g T).trans ?_)
  · rw [hg]
  · rw [hσg]
    exact (Lie.adjointRepresentation_apply g _).symm

omit [PrincipalBundle G P] [PrincipalBundle H Q] [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]
  [IG.Boundaryless] [IH.Boundaryless] [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
include hσ in
/-- The embedding `N` intertwines the adjoint holonomy representation `σ` of `A` with the adjoint
holonomy representation of the flat companion. -/
private theorem adHolonomyRep_ρ_map (h : IsFlatCompanion β β' A A' f φ N r)
    (γ : FundamentalGroup B b₀) (v : EG) :
    (adHolonomyRep hp _ hx₀).ρ γ (N v) = N (σ γ v) := by
  obtain ⟨g, hg, hσg⟩ := hσ γ
  refine (adHolonomyRep_ρ_apply hp _ hx₀ γ (N v)).trans ?_
  rw [hg, ← h.map_ad, hσg]
  exact congrArg N (Lie.adjointRepresentation_apply g v).symm

include hσ in
/-- The period map `b ↦ r ∘ c`, where `c` is the period cocycle of the extension `N_* b` of `b` for
the flat companion. -/
private def period (h : IsFlatCompanion β β' A A' f φ N r) :
    LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm) →ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.of σ) where
  toFun b := ⟨fun γ ↦ r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀
      (h.extendKer b) γ), (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ ↦
    (congrArg r ((groupCohomology.mem_cocycles₁_iff _).1 (IsConnectionForm.periodCocycle h.lie'
      h.isConnectionForm' h.flat hp _ hx₀ (h.extendKer b)).property γ δ)).trans
        ((map_add r _ _).trans (congrArg (· + _) (h.retract_adHolonomyRep_ρ hp hx₀ hσ γ _)))⟩
  map_add' b b' := groupCohomology.cocycles₁_ext fun γ ↦ by
    rw [map_add, map_add]
    -- The sums of cocycles on both sides are evaluated by `cocycles₁.coe_add`. It cannot be
    -- rewritten with, because the cocycle inside `r` also occurs in the proof of the cocycle law.
    refine Eq.trans ?_ (congrFun (groupCohomology.cocycles₁.coe_add _ _) γ).symm
    exact (congrArg r (congrFun (groupCohomology.cocycles₁.coe_add _ _) γ)).trans (map_add r _ _)
  map_smul' a b := groupCohomology.cocycles₁_ext fun γ ↦ by
    rw [map_smul, map_smul]
    -- As for sums, with `cocycles₁.coe_smul`.
    refine Eq.trans ?_ (congrFun (groupCohomology.cocycles₁.coe_smul _ _) γ).symm
    exact (congrArg r (congrFun (groupCohomology.cocycles₁.coe_smul _ _) γ)).trans (map_smul r _ _)

private theorem period_apply (h : IsFlatCompanion β β' A A' f φ N r)
    (b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm))
    (γ : FundamentalGroup B b₀) :
    h.period hp hx₀ hσ b γ = r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp
      _ hx₀ (h.extendKer b) γ) :=
  rfl

/-- The values of the period map on the classes of loops, in terms of `A` only. -/
private theorem period_ofCurve (h : IsFlatCompanion β β' A A' f φ N r)
    (b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)) {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ} (hs : c s = b₀) (ht : c t = b₀) :
    h.period hp hx₀ hσ b (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
        (horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) c s t
          x₀ : EG)) := by
  have hx₀' : proj G P x₀ = c s := by rw [hs, ← hx₀, proj_fiberwiseMap]
  rw [period_apply, IsConnectionForm.periodCocycle_ofCurve (hc := hc.of_le (by norm_num)),
    h.isConnectionForm.holonomy_fiberwiseMap h.isConnectionForm' h.mpullback_eq h.map_op_smul hc
      hx₀' (ht.trans hs.symm)]
  have hN := h.isConnectionForm.horizontalPeriod_fiberwiseMap h.isConnectionForm' h.mpullback_eq
    (mpullback_extendAdTensorialForms h.contMDiff h.map_op_smul h.map_ad b.val) hc hx₀' t
  refine (map_neg r _).trans (congrArg (Neg.neg (α := EG)) ((h.retract_ad _ _).trans ?_))
  exact congrArg _ ((congrArg r hN).trans (h.retract _))

/-- The period map of a covariant derivative `d_A ξ` is the coboundary of `ξ(x₀)`. -/
private theorem period_adCovariantDeriv (h : IsFlatCompanion β β' A A' f φ N r)
    {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    {ξ : adTensorialForms G P IB IG 0} (hξ : adCovariantDeriv h.lie h.isConnectionForm ξ = b) :
    ⇑(h.period hp hx₀ hσ b) =
      (groupCohomology.d₀₁ (Rep.of σ)).hom (evalAdTensorialForms IB IG x₀ ξ) := by
  funext γ
  have hb : h.extendKer b = ⟨adCovariantDeriv h.lie' h.isConnectionForm'
      (extendAdTensorialForms 0 h.contMDiff h.map_op_smul h.map_ad ξ),
      adCovariantDeriv_mem_ker_adCovariantExtDeriv h.lie' h.isConnectionForm'
        (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero h.flat) _⟩ :=
    Subtype.ext ((congrArg (extendAdTensorialForms 1 h.contMDiff h.map_op_smul h.map_ad)
      hξ.symm).trans (IsConnectionForm.adCovariantDeriv_extendAdTensorialForms h.lie h.lie'
        h.isConnectionForm h.isConnectionForm' h.contMDiff_hom h.map_op_smul h.mpullback_eq
        h.map_ad ξ).symm)
  rw [period_apply, hb, IsConnectionForm.coe_periodCocycle_adCovariantDeriv,
    evalAdTensorialForms_extendAdTensorialForms]
  refine (congrArg r (groupCohomology.d₀₁_hom_apply (adHolonomyRep hp _ hx₀) _ γ)).trans
    (((map_sub r _ _).trans ?_).trans (groupCohomology.d₀₁_hom_apply (Rep.of σ) _ γ).symm)
  rw [h.retract_adHolonomyRep_ρ hp hx₀ hσ, h.retract, Rep.of_ρ]
  -- The two sides differ only in the type of the subtraction: `Rep.of` is an abbreviation, so the
  -- underlying module of `Rep.of σ` is the Lie algebra by definition.
  rfl

variable [PathConnectedSpace B]

/-- The kernel of the period map consists of the covariant derivatives of the sections vanishing at
`x₀`. -/
private theorem exists_of_period_eq_zero (h : IsFlatCompanion β β' A A' f φ N r)
    {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    (hb : h.period hp hx₀ hσ b = 0) :
    ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv h.lie h.isConnectionForm ξ = b := by
  obtain ⟨ζ, hζ, hζb⟩ := (IsConnectionForm.periodCocycle_eq_zero_iff h.lie' h.isConnectionForm'
    h.flat hp _ hx₀ (h.extendKer b)).1 <| groupCohomology.cocycles₁_ext fun γ ↦ by
      refine (h.periodCocycle_extendKer hp hx₀ (η := h.extendKer b)
        (restrictAdTensorialForms_extendAdTensorialForms h.contMDiff h.map_op_smul h.map_ad
          h.retract_ad h.retract b.val).symm γ).trans ?_
      rw [← h.period_apply hp hx₀ hσ, hb]
      refine Eq.trans ?_ (congrFun groupCohomology.cocycles₁.coe_zero γ).symm
      exact (congrArg N (congrFun groupCohomology.cocycles₁.coe_zero γ)).trans (map_zero N)
  refine ⟨restrictAdTensorialForms 0 h.contMDiff h.map_op_smul h.retract_ad ζ, ?_, ?_⟩
  · rw [evalAdTensorialForms_restrictAdTensorialForms, hζ, map_zero]
  · rw [IsConnectionForm.adCovariantDeriv_restrictAdTensorialForms h.lie h.lie'
      h.isConnectionForm h.isConnectionForm' h.contMDiff_hom h.map_op_smul h.mpullback_eq
      h.retract_ad, hζb]
    exact restrictAdTensorialForms_extendAdTensorialForms h.contMDiff h.map_op_smul h.map_ad
      h.retract_ad h.retract b.val

/-- Every cocycle is in the image of the period map. -/
private theorem period_surjective [SigmaCompactSpace B] (h : IsFlatCompanion β β' A A' f φ N r)
    : Surjective (h.period hp hx₀ hσ) := fun c ↦ by
  obtain ⟨η, hη⟩ := IsConnectionForm.periodCocycle_surjective h.lie' h.isConnectionForm' h.flat hp _
    hx₀ ⟨fun γ ↦ N (c γ), (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ ↦
      (congrArg N ((groupCohomology.mem_cocycles₁_iff _).1 c.property γ δ)).trans
        ((map_add N _ _).trans (congrArg (· + _) (h.adHolonomyRep_ρ_map hp hx₀ hσ γ _).symm))⟩
  refine ⟨⟨restrictAdTensorialForms 1 h.contMDiff h.map_op_smul h.retract_ad η.val, ?_⟩,
    groupCohomology.cocycles₁_ext fun γ ↦ ?_⟩
  · rw [LinearMap.mem_ker, IsConnectionForm.adCovariantExtDeriv_restrictAdTensorialForms h.lie
      h.lie' h.isConnectionForm h.isConnectionForm' h.contMDiff_hom h.map_op_smul h.mpullback_eq
      h.retract_ad, LinearMap.mem_ker.1 η.property, map_zero]
  · rw [period_apply, h.periodCocycle_extendKer hp hx₀ (η := η) rfl, h.retract, hη]
    exact h.retract _

include hp hx₀ hσ in
/-- **The framed deformation space is the space of cocycles** of an adjoint holonomy representation
`σ` of `A`, with the given values on loops, in such a way that the coboundary `[d_A ξ]` of
`v = ξ(x₀)` corresponds to the group coboundary of `v`. -/
private theorem exists_equiv_cocycles₁ [SigmaCompactSpace B] (h : IsFlatCompanion β β' A A' f φ N r)
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    ∃ Ψ : adFramedDeformationSpace h.lie h.isConnectionForm x₀ ≃ₗ[ℝ]
        groupCohomology.cocycles₁ (Rep.of σ),
      (∀ (b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)) (c : ℝ → B)
        (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (s t : ℝ) (hs : c s = b₀) (ht : c t = b₀),
        Ψ (adFramedDeformationSpace.mk h.lie h.isConnectionForm x₀ b)
            (FundamentalGroup.ofCurve hc.continuous hs ht) =
          Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
            (horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) c s t
              x₀ : EG))) ∧
      ∀ v : EG, ⇑(Ψ (adFramedDeformationSpace.coboundary h.lie h.isConnectionForm x₀ hF v)) =
        (groupCohomology.d₀₁ (Rep.of σ)).hom v := by
  let Per := h.period hp hx₀ hσ
  have hPer : ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map
      (adCovariantDeriv h.lie h.isConnectionForm)).comap
        (LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)).subtype =
      LinearMap.ker Per := by
    ext b
    rw [LinearMap.mem_ker, ← Submodule.Quotient.mk_eq_zero, ← adFramedDeformationSpace.mk_apply,
      adFramedDeformationSpace.mk_eq_zero_iff]
    refine ⟨fun ⟨ξ, hξ, hξb⟩ ↦ groupCohomology.cocycles₁_ext fun γ ↦ ?_,
      h.exists_of_period_eq_zero hp hx₀ hσ⟩
    rw [h.period_adCovariantDeriv hp hx₀ hσ hξb, hξ]
    exact (congrFun (map_zero (groupCohomology.d₀₁ _).hom) γ).trans
      (congrFun groupCohomology.cocycles₁.coe_zero γ).symm
  refine ⟨(Submodule.quotEquivOfEq _ _ hPer).trans
    (Per.quotKerEquivOfSurjective (h.period_surjective hp hx₀ hσ)),
    fun b c hc s t hs ht ↦ ?_, fun v ↦ ?_⟩
  · rw [adFramedDeformationSpace.mk_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact h.period_ofCurve hp hx₀ hσ b hc hs ht
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [evalAdTensorialForms_apply, adFramedDeformationSpace.coboundary_eval,
    adFramedDeformationSpace.mk_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hξ := h.period_adCovariantDeriv hp hx₀ hσ (ξ := ξ)
    (b := ⟨adCovariantDeriv h.lie h.isConnectionForm ξ,
      adCovariantDeriv_mem_ker_adCovariantExtDeriv h.lie h.isConnectionForm hF ξ⟩) rfl
  rwa [evalAdTensorialForms_apply] at hξ

end IsFlatCompanion

end Companion

/-! ### Connections with central curvature -/

namespace IsConnectionForm

variable [PrincipalBundle G P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [IG.Boundaryless] [T2Space B] [SigmaCompactSpace B]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
  (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) {b₀ : B} (x₀ : ManifoldTotalSpace G P)
  (hx₀ : proj G P x₀ = b₀)

variable [PathConnectedSpace B]

include hx₀ in
/-- The existence of the isomorphism
`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivAdHolonomyCocycles₁`, by the
flat companion. -/
private theorem exists_adFramedDeformationSpace_equiv_cocycles₁ :
    ∃ Ψ : adFramedDeformationSpace hβ hA x₀ ≃ₗ[ℝ]
        groupCohomology.cocycles₁ (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀)),
      (∀ (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) (c : ℝ → B)
        (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (s t : ℝ) (hs : c s = b₀) (ht : c t = b₀),
        Ψ (adFramedDeformationSpace.mk hβ hA x₀ b)
            (FundamentalGroup.ofCurve hc.continuous hs ht) =
          Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
            (horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) c s t
              x₀ : EG))) ∧
      ∀ v : EG, ⇑(Ψ (adFramedDeformationSpace.coboundary hβ hA x₀ hF v)) =
        (groupCohomology.d₀₁
          (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀))).hom v := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  obtain ⟨φ, hφ, _, _, N, r, A', h⟩ := exists_isFlatCompanion hβ hA hF
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj h.isConnectionForm' h.flat
  refine h.exists_equiv_cocycles₁ hp ((proj_fiberwiseMap _ x₀).trans hx₀) (fun γ ↦ ?_) hF
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  exact ⟨_, h.holonomy_ofCurve_eq hp _ hc h₀ h₁,
    adHolonomyRepresentation_ofCurve hβ hA hF x₀ hx₀ hc h₀ h₁⟩

/-- **The framed deformation space of a connection with central curvature is a space of group
cocycles.** Over a connected σ-compact Hausdorff base, the framed deformation space of `A` at `x₀`
is isomorphic to the space of one-cocycles of `π₁(B, b₀)` with values in the adjoint holonomy
representation `σ`. On the class of a loop with holonomy `h` based at `x₀`, the cocycle of the class
of a form `b` takes the value `-Ad(h) v`, where `v` is the horizontal period of `b` along the loop
(`adFramedDeformationSpaceEquivAdHolonomyCocycles₁_mk_ofCurve` in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`). Since every class of `π₁(B, b₀)` contains a `C²` loop,
this determines the isomorphism. -/
def adFramedDeformationSpaceEquivAdHolonomyCocycles₁ :
    adFramedDeformationSpace hβ hA x₀ ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀)) :=
  (exists_adFramedDeformationSpace_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose

/-- **The cocycle of the class of a form on loops**: on the class of a `C²` loop `c` with holonomy
`h` based at `x₀`, the cocycle of the class of a form `b` takes the value `-Ad(h) v`, where `v` is
the horizontal period of `b` along `c`. -/
theorem adFramedDeformationSpaceEquivAdHolonomyCocycles₁_mk_ofCurve
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) {c : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c)
    {s t : ℝ} (hs : c s = b₀) (ht : c t = b₀) :
    adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF x₀ hx₀
        (adFramedDeformationSpace.mk hβ hA x₀ b)
        (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
        (horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) c s t
          x₀ : EG)) :=
  (exists_adFramedDeformationSpace_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose_spec.1 b c hc s t hs ht

/-- **The cocycle of a class on loops**: on the class of a `C²` loop `c` with holonomy `h` based at
`x₀`, the cocycle of a class `x` of the framed deformation space takes the value `-Ad(h) v`, where
`v` is the period of `x` along `c`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod`). -/
theorem adFramedDeformationSpaceEquivAdHolonomyCocycles₁_ofCurve
    (x : adFramedDeformationSpace hβ hA x₀) {c : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ}
    (hs : c s = b₀) (ht : c t = b₀) :
    adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF x₀ hx₀ x
        (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
        (adFramedDeformationSpace.horizontalPeriod hβ hA x₀ hc (hx₀.trans hs.symm)
          (ht.trans hs.symm) x)) := by
  obtain ⟨b, rfl⟩ := adFramedDeformationSpace.mk_surjective hβ hA x₀ x
  rw [adFramedDeformationSpaceEquivAdHolonomyCocycles₁_mk_ofCurve (hc := hc),
    adFramedDeformationSpace.horizontalPeriod_mk]

/-- **The coboundaries correspond**: the coboundary `[d_A ξ]` of `v = ξ(x₀)` corresponds to the
group coboundary `γ ↦ σ(γ) v - v`. -/
theorem coe_adFramedDeformationSpaceEquivAdHolonomyCocycles₁_coboundary (v : EG) :
    ⇑(adFramedDeformationSpaceEquivAdHolonomyCocycles₁ hβ hA hF x₀ hx₀
        (adFramedDeformationSpace.coboundary hβ hA x₀ hF v)) =
      (groupCohomology.d₀₁ (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀))).hom v :=
  (exists_adFramedDeformationSpace_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose_spec.2 v

end IsConnectionForm

end TauCeti.PrincipalBundle
