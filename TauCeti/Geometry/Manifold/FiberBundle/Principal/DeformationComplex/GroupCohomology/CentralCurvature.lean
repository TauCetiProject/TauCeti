/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.Basic
import TauCeti.Geometry.Lie.Adjoint.Intertwiner
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Intertwining
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward.Naturality
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# De Rham and group cohomology for central curvature

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a connected σ-compact
Hausdorff base without boundary, with Lie algebra `𝔤`, and suppose that its curvature is
**central**: every bracket `[F_A(v, w), z]` vanishes. This holds for flat connections, and also for
the Yang–Mills connections over a surface with a fixed central curvature, such as the projectively
flat connections on a unitary bundle of nonzero degree. The connection induced on the adjoint bundle
`ad P` is then flat, although `A` need not be, and `A` has in general no holonomy representation
`π₁(B, b₀) → G`. This file shows that the comparison of the deformation complex of `A` with group
cohomology only depends on the adjoint bundle.

* **The adjoint holonomy representation.** There is exactly one representation `σ` of `π₁(B, b₀)` on
  `𝔤` which sends the class of every smooth loop `c` to `Ad(hol_{x₀}(c))`, where the holonomy of `A`
  is based at a point `x₀` of the total space over `b₀`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`). For a flat connection
  it is `Ad ∘ ρ`, for the holonomy representation `ρ`.
* **The framed deformation space.** The framed deformation space `T_fr` of `A` at `x₀`
  (`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is isomorphic to the space of cocycles
  `Z¹(π₁(B, b₀); σ)`, and the coboundary of `v ∈ 𝔤` in `T_fr` corresponds to the group coboundary
  `γ ↦ σ(γ) v - v`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_adFramedDeformationSpace_equiv_cocycles₁`).

**Method.** The case of a flat connection
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`) is applied to a
flat connection on another bundle. Let `φ = Ad ⊕ 1 : G → H = GL(𝔤 × ℝ)`, let `f : P → Q` be the
canonical map to the extension of structure group `Q = P ×_φ H`, and let `A'` be the pushforward of
`A` to `Q`, the connection form with `f^* A' = dφ ∘ A`. Since `dφ` vanishes on the centre of `𝔤`,
the connection `A'` is flat. There are `G`-equivariant linear maps `N : 𝔤 → 𝔥` and `r : 𝔥 → 𝔤` with
`r ∘ N = 1` (`TauCeti.Lie.exists_monoidHom_units_retract`), and they give maps of tensorial forms
which commute with the covariant derivatives: the extension `b ↦ N_* b` with `f^* (N_* b) = N ∘ b`,
and the restriction `η ↦ r ∘ f^* η`, which is a left inverse of it. So the deformation complex of
`A` is a direct summand of that of `A'`.

The horizontal lift of the universal cover to `Q` through `f(x₀)` takes its values in `f(P)`,
because along each smooth path it is the image of a horizontal lift to `P`. Hence the holonomies of
`A'` lie in `φ(G)`, and the period cocycle of `N_* (r ∘ f^* η)` is `N ∘ r` applied to that of `η`.
It follows that `b ↦ r ∘ (period cocycle of N_* b)` is a surjection of the closed forms onto
`Z¹(π₁(B, b₀); σ)` whose kernel consists of the forms `d_A ξ` with `ξ(x₀) = 0`.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`: the adjoint holonomy
  representation of a connection with central curvature.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_ofCurve`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_adHolonomyRepresentation`: its values on smooth
  loops, which characterize it.
* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_eq_comp_holonomy`: the
  case of a flat connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.invariants_adHolonomyRepresentation`: its
  invariants are the holonomy invariants of `A`, the values at `x₀` of the parallel sections of
  `ad P`.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_adFramedDeformationSpace_equiv_cocycles₁`:
  the isomorphism `T_fr ≃ Z¹(π₁(B, b₀); σ)`.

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
  contMDiff_universalCoverLift proj_universalCoverLift mfderiv_universalCoverLift_mem
  universalCoverLift_basepointLift)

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

/-! ### Flat companions -/

/-- `σ` is the adjoint action of the holonomies of `A` along smooth loops based at `x₀`. -/
private def IsAdHolonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {b₀ : B} (x₀ : ManifoldTotalSpace G P)
    (σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)) : Prop :=
  ∀ (c : ℝ → B) (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (s t : ℝ) (hs : c s = b₀) (ht : c t = b₀),
    σ (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Lie.adjointRepresentation ℝ IG G (holonomy A c s t x₀)

section Companion

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]
  {β' : EH →L[ℝ] EH →L[ℝ] EH} {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ∀ b, P b → Q b} {φ : G →* H} {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG}

/-- A **flat companion** of a connection form `A` on `P`: a flat connection form `A'` on a principal
`H`-bundle `Q`, an equivariant map `f : P → Q` along `φ : G → H` with `f^* A' = dφ ∘ A`, and a
`G`-equivariant linear embedding `N : 𝔤 → 𝔥` with a `G`-equivariant retraction `r`. -/
private structure IsFlatCompanion (β : EG →L[ℝ] EG →L[ℝ] EG) (β' : EH →L[ℝ] EH →L[ℝ] EH)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1)
    (f : ∀ b, P b → Q b) (φ : G →* H) (N : EG →L[ℝ] EH) (r : EH →L[ℝ] EG) : Prop where
  lie : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆
  lie' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆
  isConnectionForm : IsConnectionForm A
  isConnectionForm' : IsConnectionForm A'
  flat : gaugeCurvature β' A' = 0
  contMDiff_hom : ContMDiff IG IH ∞ φ
  contMDiff : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)
  map_op_smul : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p
  mpullback_eq : SmoothForm.mpullback _ contMDiff A' =
    SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A
  retract : ∀ v, r (N v) = v
  map_ad : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
    Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v)
  retract_ad : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
    Lie.adjointContinuousLinearMap (I := IG) g (r T)

namespace IsFlatCompanion

/-- The values of `f^* A'` are the images under `dφ` of the values of `A`. -/
private theorem mpullback_apply (h : IsFlatCompanion β β' A A' f φ N r)
    (x : ManifoldTotalSpace G P)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) :
    (SmoothForm.mpullback _ h.contMDiff A').val x v =
      φ.groupLieAlgebraMap IG IH (A.val x v) := by
  rw [h.mpullback_eq, SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
  exact RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _

/-! #### Extension of tensorial forms -/

variable [PrincipalBundle G P] [PrincipalBundle H Q]

/-- For every tensorial form `b` on `P`, the form `N ∘ b` is the pullback of a tensorial form on
`Q`. -/
private theorem exists_extend (h : IsFlatCompanion β β' A A' f φ N r)
    {k : ℕ} (b : adTensorialForms G P IB IG k) :
    ∃ η : adTensorialForms H Q IB IH k,
      SmoothForm.mpullback _ h.contMDiff η.val = SmoothForm.mapCoeff N b.val := by
  obtain ⟨η, hη, hηb⟩ := exists_isAdTensorialForm_mpullback_fiberwiseMap_eq (φ := φ) (IH := IH)
    (c := SmoothForm.mapCoeff N b.val) (f := f) (fun x v i ξ ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        (mem_adTensorialForms.1 b.property).apply_update_rightFundamentalVectorField, map_zero])
    (fun g x v ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
        (mem_adTensorialForms.1 b.property).apply_mfderiv_op_smul, h.map_ad, map_inv])
    h.contMDiff h.map_op_smul
  exact ⟨⟨η, mem_adTensorialForms.2 hη⟩, hηb⟩

omit [PrincipalBundle G P] in
/-- A tensorial form on `Q` is determined by its pullback to `P`. -/
private theorem ext_of_mpullback (h : IsFlatCompanion β β' A A' f φ N r)
    {k : ℕ} {η η' : adTensorialForms H Q IB IH k}
    (hη : SmoothForm.mpullback _ h.contMDiff η.val = SmoothForm.mpullback _ h.contMDiff η'.val) :
    η = η' :=
  Subtype.ext ((mem_adTensorialForms.1 η.property).eq_of_mpullback_fiberwiseMap_eq
    (mem_adTensorialForms.1 η'.property) h.contMDiff hη)

/-- The extension `b ↦ N_* b` of tensorial forms, characterized by `f^* (N_* b) = N ∘ b`. -/
private def extend (h : IsFlatCompanion β β' A A' f φ N r)
    (k : ℕ) : adTensorialForms G P IB IG k →ₗ[ℝ] adTensorialForms H Q IB IH k where
  toFun b := (h.exists_extend b).choose
  map_add' b b' := h.ext_of_mpullback <| by
    rw [(h.exists_extend _).choose_spec, Submodule.coe_add, Submodule.coe_add, map_add, map_add,
      (h.exists_extend _).choose_spec, (h.exists_extend _).choose_spec]
  map_smul' c b := h.ext_of_mpullback <| by
    rw [(h.exists_extend _).choose_spec, RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul,
      map_smul, map_smul, (h.exists_extend _).choose_spec]

private theorem mpullback_extend (h : IsFlatCompanion β β' A A' f φ N r)
    {k : ℕ} (b : adTensorialForms G P IB IG k) :
    SmoothForm.mpullback _ h.contMDiff (h.extend k b).val = SmoothForm.mapCoeff N b.val :=
  (h.exists_extend b).choose_spec

/-- The restriction `η ↦ r ∘ f^* η` of tensorial forms. -/
private def restrict (h : IsFlatCompanion β β' A A' f φ N r)
    (k : ℕ) : adTensorialForms H Q IB IH k →ₗ[ℝ] adTensorialForms G P IB IG k :=
  (SmoothForm.mapCoeff r ∘ₗ SmoothForm.mpullback _ h.contMDiff).restrict fun _ hη ↦
    mem_adTensorialForms.2 ((mem_adTensorialForms.1 hη).mapCoeff_mpullback_fiberwiseMap h.contMDiff
      h.map_op_smul h.retract_ad)

private theorem coe_restrict (h : IsFlatCompanion β β' A A' f φ N r)
    {k : ℕ} (η : adTensorialForms H Q IB IH k) :
    (h.restrict k η).val = SmoothForm.mapCoeff r (SmoothForm.mpullback _ h.contMDiff η.val) :=
  rfl

/-- Restriction is a left inverse of extension. -/
private theorem restrict_extend (h : IsFlatCompanion β β' A A' f φ N r)
    {k : ℕ} (b : adTensorialForms G P IB IG k) :
    h.restrict k (h.extend k b) = b := by
  refine Subtype.ext ?_
  rw [coe_restrict, mpullback_extend]
  exact SmoothBundleForm.ext fun x v ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, h.retract]

/-! #### Covariant derivatives -/

variable [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]

omit [PrincipalBundle G P] [PrincipalBundle H Q] in
/-- `N [A(v), a] = [(f^* A')(v), N a]`. -/
private theorem map_bracket (h : IsFlatCompanion β β' A A' f φ N r)
    (x : ManifoldTotalSpace G P)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) (a : EG) :
    N (β (A.val x v) a) = β' ((SmoothForm.mpullback _ h.contMDiff A').val x v) (N a) := by
  rw [h.mpullback_apply]
  exact (congrArg N (h.lie _ _)).trans
    ((φ.apply_lie_eq_lie_groupLieAlgebraMap_of_adjointContinuousLinearMap h.contMDiff_hom N h.map_ad
      _ a).trans (h.lie' _ _).symm)

omit [PrincipalBundle G P] [PrincipalBundle H Q] in
/-- `r [(f^* A')(v), T] = [A(v), r T]`. -/
private theorem retract_bracket (h : IsFlatCompanion β β' A A' f φ N r)
    (x : ManifoldTotalSpace G P)
    (v : Fin 1 → TangentSpace (IB.prod IG) x) (T : EH) :
    r (β' ((SmoothForm.mpullback _ h.contMDiff A').val x v) T) = β (A.val x v) (r T) := by
  rw [h.mpullback_apply]
  exact (congrArg r (h.lie' _ _)).trans
    ((φ.apply_lie_groupLieAlgebraMap_eq_lie_of_adjointContinuousLinearMap h.contMDiff_hom r
      h.retract_ad _ T).trans (h.lie _ _).symm)

variable [IG.Boundaryless] [IH.Boundaryless]

/-- Extension commutes with the covariant derivatives of sections. -/
private theorem adCovariantDeriv_extend (h : IsFlatCompanion β β' A A' f φ N r)
    (ξ : adTensorialForms G P IB IG 0) :
    adCovariantDeriv h.lie' h.isConnectionForm' (h.extend 0 ξ) =
      h.extend 1 (adCovariantDeriv h.lie h.isConnectionForm ξ) :=
  h.ext_of_mpullback <| by
    rw [mpullback_extend, coe_adCovariantDeriv, coe_adCovariantDeriv,
      mpullback_gaugeCovariantDeriv, mpullback_extend,
      mapCoeff_gaugeCovariantDeriv_of_forall_apply h.map_bracket]

/-- Restriction commutes with the covariant derivatives of sections. -/
private theorem adCovariantDeriv_restrict (h : IsFlatCompanion β β' A A' f φ N r)
    (ζ : adTensorialForms H Q IB IH 0) :
    adCovariantDeriv h.lie h.isConnectionForm (h.restrict 0 ζ) =
      h.restrict 1 (adCovariantDeriv h.lie' h.isConnectionForm' ζ) :=
  Subtype.ext <| by
    rw [coe_restrict, coe_adCovariantDeriv, coe_adCovariantDeriv, coe_restrict,
      mpullback_gaugeCovariantDeriv,
      mapCoeff_gaugeCovariantDeriv_of_forall_apply h.retract_bracket]

variable [IB.Boundaryless]

/-- Extension commutes with the covariant exterior derivatives of one-forms. -/
private theorem adCovariantExtDeriv_extend (h : IsFlatCompanion β β' A A' f φ N r)
    (b : adTensorialForms G P IB IG 1) :
    adCovariantExtDeriv h.lie' h.isConnectionForm' (h.extend 1 b) =
      h.extend 2 (adCovariantExtDeriv h.lie h.isConnectionForm b) :=
  h.ext_of_mpullback <| by
    rw [mpullback_extend, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv,
      mpullback_gaugeCovariantExtDeriv, mpullback_extend,
      mapCoeff_gaugeCovariantExtDeriv_of_forall_apply h.map_bracket]

/-- Restriction commutes with the covariant exterior derivatives of one-forms. -/
private theorem adCovariantExtDeriv_restrict (h : IsFlatCompanion β β' A A' f φ N r)
    (η : adTensorialForms H Q IB IH 1) :
    adCovariantExtDeriv h.lie h.isConnectionForm (h.restrict 1 η) =
      h.restrict 2 (adCovariantExtDeriv h.lie' h.isConnectionForm' η) :=
  Subtype.ext <| by
    rw [coe_restrict, coe_adCovariantExtDeriv, coe_adCovariantExtDeriv, coe_restrict,
      mpullback_gaugeCovariantExtDeriv,
      mapCoeff_gaugeCovariantExtDeriv_of_forall_apply h.retract_bracket]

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
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : T2Space H := IH.t2Space_of_lieGroup ∞
  obtain ⟨c, -, hc⟩ := (PathConnectedSpace.somePath
    (basepointLift b₀ : UniversalCover b₀) e).exists_homotopic_contMDiff_extend (J := IB) ⊤
  have hs := contMDiff_universalCoverLift h.isConnectionForm' h.flat hp _ hx₀
  have hsd := hs.mdifferentiable (by simp)
  have hcd := hc.mdifferentiable (by simp)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 (UniversalCover.proj ∘ c.extend) :=
    ((UniversalCover.contMDiff_proj b₀).comp hc).of_le (by simp)
  have h₁ := h.isConnectionForm'.eq_horizontalLift hγ (hsd.comp hcd)
    ((isHorizontalMap_iff.2 (mfderiv_universalCoverLift_mem h.isConnectionForm' h.flat hp _
      hx₀)).comp hcd fun _ ↦ hsd _)
    (fun t ↦ proj_universalCoverLift hp _ hx₀ _) 0
  have hx₀' : proj G P x₀ = (UniversalCover.proj ∘ c.extend) 0 := by
    rw [comp_apply, c.extend_zero, UniversalCover.proj_basepointLift, ← hx₀, proj_fiberwiseMap]
  refine ⟨horizontalLift A (UniversalCover.proj ∘ c.extend) 0 x₀ 1, ?_⟩
  rw [h.isConnectionForm.fiberwiseMap_horizontalLift h.isConnectionForm' h.mpullback_eq hγ hx₀']
  have h₂ := congrFun h₁ 1
  rw [comp_apply, comp_apply, c.extend_one, c.extend_zero, universalCoverLift_basepointLift] at h₂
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

/-! #### The representation -/

omit [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B] [LocallyPathConnectedSpace B]
  [SemilocallySimplyConnectedSpace B] in
/-- The holonomy representation of the flat companion sends the class of a loop to the image under
`φ` of the holonomy of `A`. -/
private theorem holonomy_ofCurve_eq (h : IsFlatCompanion β β' A A' f φ N r) {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ} (hs : c s = b₀) (ht : c t = b₀) :
    WithHorizontalLeafTopology.holonomy hp _ hx₀ (FundamentalGroup.ofCurve hc.continuous hs ht) =
      φ (holonomy A c s t x₀) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : T2Space H := IH.t2Space_of_lieGroup ∞
  rw [WithHorizontalLeafTopology.holonomy_ofCurve h.isConnectionForm' hp hx₀ hc hs ht]
  exact h.isConnectionForm.holonomy_fiberwiseMap h.isConnectionForm' h.mpullback_eq h.map_op_smul
    hc (by rw [hs, ← hx₀, proj_fiberwiseMap]) (ht.trans hs.symm)

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- Every holonomy of the flat companion is the image of an element of `G`. -/
private theorem exists_holonomy_eq (h : IsFlatCompanion β β' A A' f φ N r)
    (γ : FundamentalGroup B b₀) :
    ∃ g : G, WithHorizontalLeafTopology.holonomy hp _ hx₀ γ = φ g ∧
      ∀ σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G),
        IsAdHolonomy A x₀ σ → σ γ = Lie.adjointRepresentation ℝ IG G g := by
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  exact ⟨holonomy A c 0 1 x₀, h.holonomy_ofCurve_eq hp hx₀ hc h₀ h₁,
    fun σ hσ ↦ hσ c hc 0 1 h₀ h₁⟩

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
include hp hx₀ in
/-- The adjoint holonomies of `A` form a representation of the fundamental group: `γ` acts by
`r ∘ Ad(ρ'(γ)) ∘ N`, where `ρ'` is the holonomy representation of the flat companion. -/
private theorem exists_isAdHolonomy (h : IsFlatCompanion β β' A A' f φ N r) :
    ∃ σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G),
      IsAdHolonomy A x₀ σ := by
  let ρ := WithHorizontalLeafTopology.holonomy hp _ hx₀
  let L (a : H) : EG →ₗ[ℝ] EG :=
    (r ∘L (show EH →L[ℝ] EH from Lie.adjointContinuousLinearMap (I := IH) a) ∘L N).toLinearMap
  have hL (g : G) : L (φ g) = Lie.adjointRepresentation ℝ IG G g := LinearMap.ext fun v ↦
    ((h.retract_ad g (N v)).trans (congrArg (Lie.adjointContinuousLinearMap (I := IG) g)
      (h.retract v))).trans (Lie.adjointRepresentation_apply g v).symm
  have hmul (γ δ : FundamentalGroup B b₀) : L (ρ (γ * δ)) = L (ρ γ) ∘ₗ L (ρ δ) := by
    obtain ⟨g, hg, -⟩ := h.exists_holonomy_eq hp hx₀ γ
    obtain ⟨k, hk, -⟩ := h.exists_holonomy_eq hp hx₀ δ
    rw [map_mul, show ρ γ = φ g from hg, show ρ δ = φ k from hk, ← map_mul, hL, hL, hL, map_mul]
    exact Module.End.mul_eq_comp _ _
  have hone : L (ρ 1) = LinearMap.id := by
    rw [map_one, ← map_one φ, hL, map_one]
    exact Module.End.one_eq_id
  exact ⟨⟨⟨fun γ ↦ L (ρ γ), hone⟩, hmul⟩, fun c hc s t hs ht ↦
    (congrArg L (h.holonomy_ofCurve_eq hp hx₀ hc hs ht)).trans (hL _)⟩

/-! #### The period map -/

/-- The extension of closed forms. -/
private def extendKer (h : IsFlatCompanion β β' A A' f φ N r) :
    LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm) →ₗ[ℝ]
      LinearMap.ker (adCovariantExtDeriv h.lie' h.isConnectionForm') :=
  (h.extend 1).restrict fun b hb ↦ by
    rw [LinearMap.mem_ker, h.adCovariantExtDeriv_extend, LinearMap.mem_ker.1 hb, map_zero]

/-- If `b = r ∘ f^* η`, the period cocycle of the extension `N_* b` is `N ∘ r` applied to the period
cocycle of `η`. -/
private theorem periodCocycle_extendKer (h : IsFlatCompanion β β' A A' f φ N r)
    {η : LinearMap.ker (adCovariantExtDeriv h.lie' h.isConnectionForm')}
    {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    (hb : b.val = h.restrict 1 η.val) (γ : FundamentalGroup B b₀) :
    IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀ (h.extendKer b) γ =
      N (r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀ η γ)) := by
  rw [IsConnectionForm.periodCocycle_apply, IsConnectionForm.periodCocycle_apply]
  refine h.horizontalPrimitive_eq hp hx₀ (T := N ∘L r) ?_ _
  refine (h.mpullback_extend b.val).trans ?_
  rw [hb, coe_restrict]
  exact SmoothBundleForm.ext fun x v ↦ by
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearMap.comp_apply]

variable {σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)}

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- The retraction `r` intertwines the adjoint holonomy representation of the flat companion with
the adjoint holonomy representation `σ` of `A`. -/
private theorem retract_adHolonomyRep_ρ (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) (γ : FundamentalGroup B b₀) (T : EH) :
    r ((adHolonomyRep hp _ hx₀).ρ γ T) = σ γ (r T) := by
  obtain ⟨g, hg, hσg⟩ := h.exists_holonomy_eq hp hx₀ γ
  refine (congrArg r ((adHolonomyRep_ρ_apply hp _ hx₀ γ T).trans ?_)).trans
    ((h.retract_ad g T).trans ?_)
  · rw [hg]
  · rw [hσg σ hσ]
    exact (Lie.adjointRepresentation_apply g _).symm

omit [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] in
/-- The embedding `N` intertwines the adjoint holonomy representation `σ` of `A` with the adjoint
holonomy representation of the flat companion. -/
private theorem adHolonomyRep_ρ_map (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) (γ : FundamentalGroup B b₀) (v : EG) :
    (adHolonomyRep hp _ hx₀).ρ γ (N v) = N (σ γ v) := by
  obtain ⟨g, hg, hσg⟩ := h.exists_holonomy_eq hp hx₀ γ
  refine (adHolonomyRep_ρ_apply hp _ hx₀ γ (N v)).trans ?_
  rw [hg, ← h.map_ad, hσg σ hσ]
  exact congrArg N (Lie.adjointRepresentation_apply g v).symm

/-- The period map `b ↦ r ∘ c`, where `c` is the period cocycle of the extension `N_* b` of `b` for
the flat companion. -/
private def period (h : IsFlatCompanion β β' A A' f φ N r) (hσ : IsAdHolonomy A x₀ σ) :
    LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm) →ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.of σ) where
  toFun b := ⟨fun γ ↦ r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp _ hx₀
      (h.extendKer b) γ), (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ ↦
    (congrArg r ((groupCohomology.mem_cocycles₁_iff _).1 (IsConnectionForm.periodCocycle h.lie'
      h.isConnectionForm' h.flat hp _ hx₀ (h.extendKer b)).property γ δ)).trans
        ((map_add r _ _).trans (congrArg (· + _) (h.retract_adHolonomyRep_ρ hp hx₀ hσ γ _)))⟩
  map_add' b b' := groupCohomology.cocycles₁_ext fun γ ↦ by
    rw [map_add, map_add]
    exact map_add r _ _
  map_smul' a b := groupCohomology.cocycles₁_ext fun γ ↦ by
    rw [map_smul, map_smul]
    exact map_smul r _ _

private theorem period_apply (h : IsFlatCompanion β β' A A' f φ N r) (hσ : IsAdHolonomy A x₀ σ)
    (b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm))
    (γ : FundamentalGroup B b₀) :
    h.period hp hx₀ hσ b γ = r (IsConnectionForm.periodCocycle h.lie' h.isConnectionForm' h.flat hp
      _ hx₀ (h.extendKer b) γ) :=
  rfl

/-- The period map of a covariant derivative `d_A ξ` is the coboundary of `ξ(x₀)`. -/
private theorem period_adCovariantDeriv (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    {ξ : adTensorialForms G P IB IG 0} (hξ : adCovariantDeriv h.lie h.isConnectionForm ξ = b) :
    ⇑(h.period hp hx₀ hσ b) =
      (groupCohomology.d₀₁ (Rep.of σ)).hom (evalAdTensorialForms IB IG x₀ ξ) := by
  funext γ
  have hb : h.extendKer b = ⟨adCovariantDeriv h.lie' h.isConnectionForm' (h.extend 0 ξ),
      adCovariantDeriv_mem_ker_adCovariantExtDeriv h.lie' h.isConnectionForm'
        (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero h.flat) _⟩ :=
    Subtype.ext ((congrArg (h.extend 1) hξ.symm).trans (h.adCovariantDeriv_extend ξ).symm)
  have hξ₀ : evalAdTensorialForms IB IH (fiberwiseMap f x₀) (h.extend 0 ξ) =
      N (evalAdTensorialForms IB IG x₀ ξ) := by
    rw [evalAdTensorialForms_apply, evalAdTensorialForms_apply,
      ← SmoothForm.mpullback_apply_zero _ h.contMDiff, h.mpullback_extend, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply]
  rw [period_apply, hb, IsConnectionForm.coe_periodCocycle_adCovariantDeriv, hξ₀]
  refine (congrArg r (groupCohomology.d₀₁_hom_apply (adHolonomyRep hp _ hx₀) _ γ)).trans
    (((map_sub r _ _).trans ?_).trans (groupCohomology.d₀₁_hom_apply (Rep.of σ) _ γ).symm)
  rw [h.retract_adHolonomyRep_ρ hp hx₀ hσ, h.retract]
  rfl

variable [PathConnectedSpace B]

/-- The kernel of the period map consists of the covariant derivatives of the sections vanishing at
`x₀`. -/
private theorem exists_of_period_eq_zero (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) {b : LinearMap.ker (adCovariantExtDeriv h.lie h.isConnectionForm)}
    (hb : h.period hp hx₀ hσ b = 0) :
    ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv h.lie h.isConnectionForm ξ = b := by
  obtain ⟨ζ, hζ, hζb⟩ := (IsConnectionForm.periodCocycle_eq_zero_iff h.lie' h.isConnectionForm'
    h.flat hp _ hx₀ (h.extendKer b)).1 <| groupCohomology.cocycles₁_ext fun γ ↦ by
      refine (h.periodCocycle_extendKer hp hx₀ (η := h.extendKer b)
        (h.restrict_extend b.val).symm γ).trans ?_
      rw [← h.period_apply hp hx₀ hσ, hb]
      exact map_zero N
  refine ⟨h.restrict 0 ζ, ?_, ?_⟩
  · rw [evalAdTensorialForms_apply] at hζ ⊢
    rw [coe_restrict, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      SmoothForm.mpullback_apply_zero _ h.contMDiff, hζ, map_zero]
  · rw [h.adCovariantDeriv_restrict, hζb]
    exact h.restrict_extend b.val

/-- Every cocycle is in the image of the period map. -/
private theorem period_surjective [SigmaCompactSpace B] (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) : Surjective (h.period hp hx₀ hσ) := fun c ↦ by
  obtain ⟨η, hη⟩ := IsConnectionForm.periodCocycle_surjective h.lie' h.isConnectionForm' h.flat hp _
    hx₀ ⟨fun γ ↦ N (c γ), (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ ↦
      (congrArg N ((groupCohomology.mem_cocycles₁_iff _).1 c.property γ δ)).trans
        ((map_add N _ _).trans (congrArg (· + _) (h.adHolonomyRep_ρ_map hp hx₀ hσ γ _).symm))⟩
  refine ⟨⟨h.restrict 1 η.val, ?_⟩, groupCohomology.cocycles₁_ext fun γ ↦ ?_⟩
  · rw [LinearMap.mem_ker, h.adCovariantExtDeriv_restrict, LinearMap.mem_ker.1 η.property, map_zero]
  · rw [period_apply, h.periodCocycle_extendKer hp hx₀ (η := η) rfl, h.retract, hη]
    exact h.retract _

include hp hx₀ in
/-- **The framed deformation space is the space of cocycles** of an adjoint holonomy representation
`σ` of `A`, in such a way that the coboundary `[d_A ξ]` of `v = ξ(x₀)` corresponds to the group
coboundary of `v`. -/
private theorem exists_equiv_cocycles₁ [SigmaCompactSpace B] (h : IsFlatCompanion β β' A A' f φ N r)
    (hσ : IsAdHolonomy A x₀ σ) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    ∃ Ψ : adFramedDeformationSpace h.lie h.isConnectionForm x₀ ≃ₗ[ℝ]
        groupCohomology.cocycles₁ (Rep.of σ),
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
    exact congrFun (map_zero (groupCohomology.d₀₁ _).hom) γ
  refine ⟨(Submodule.quotEquivOfEq _ _ hPer).trans
    (Per.quotKerEquivOfSurjective (h.period_surjective hp hx₀ hσ)), fun v ↦ ?_⟩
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

omit [IG.Boundaryless] in
/-- **A connection with central curvature has a flat companion**: the pushforward of `A` to the
extension of the structure group along a homomorphism `φ` which is trivial on `ker Ad`. -/
private theorem isFlatCompanion_extend {H EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [FiniteDimensional ℝ EH] [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
    [IH.Boundaryless] [Group H] [TopologicalSpace H] [ChartedSpace HH H] [ContinuousMul H]
    [LieGroup IH ∞ H] (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)
    {φ : G →* H} (hφ : ContMDiff IG IH ∞ φ) [ContMDiffFiberBundle ∞ H (Extend P φ hφ.continuous)
      IB IH]
    (hker : ∀ g, Lie.adjointContinuousLinearMap (I := IG) g = ContinuousLinearMap.id ℝ _ → φ g = 1)
    {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG} (hrN : ∀ v, r (N v) = v)
    (hN : ∀ g (v : EG), N (Lie.adjointContinuousLinearMap (I := IG) g v) =
      Lie.adjointContinuousLinearMap (I := IH) (φ g) (N v))
    (hr : ∀ g (T : EH), r (Lie.adjointContinuousLinearMap (I := IH) (φ g) T) =
      Lie.adjointContinuousLinearMap (I := IG) g (r T)) :
    ∃ A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H (Extend P φ hφ.continuous)) EH 1,
      IsFlatCompanion β (GroupLieAlgebra.bracketCLM IH H) A A'
      (fun _ ↦ Extend.inl φ hφ.continuous : ∀ b, P b → Extend P φ hφ.continuous b) φ N r := by
  have hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H)
      (fun _ ↦ Extend.inl φ hφ.continuous : ∀ b, P b → Extend P φ hφ.continuous b)) := by
    rw [ManifoldTotalSpace.fiberwiseMap_eq]
    exact Extend.contMDiff_inl hφ.continuous hφ
  have hfφ (b : B) (p : P b) (g : G) := Extend.inl_smul φ hφ.continuous p g
  have hA' := hA.pushforwardForm (hf := hf) hφ hfφ
  have hAA' := hA.mpullback_pushforwardForm (hf := hf) hφ hfφ
  have hβ' := GroupLieAlgebra.bracketCLM_apply (I := IH) (G := H)
  exact ⟨_, hβ, hβ', hA, hA', gaugeCurvature_eq_zero_of_mpullback_fiberwiseMap hβ hβ' hφ hA' hAA'
    fun x v ↦ φ.groupLieAlgebraMap_eq_zero_of_forall_lie_eq_zero hφ hker fun z ↦
      (hβ _ z).symm.trans (hF x v z), hφ, hf, hfφ, hAA', hrN, hN, hr⟩

variable (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
  (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) {b₀ : B} (x₀ : ManifoldTotalSpace G P)
  (hx₀ : proj G P x₀ = b₀)

include hβ hA hF hx₀ in
/-- **The flat companion of a connection with central curvature**, on the extension of the
structure group along `Ad ⊕ 1 : G → GL(𝔤 × ℝ)`, shows that the adjoint holonomies of `A` form a
representation of the fundamental group, and that over a connected base the framed deformation
space of `A` is the space of cocycles of every such representation. -/
private theorem exists_isAdHolonomy_and_equiv_cocycles₁ :
    ∃ σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G), IsAdHolonomy A x₀ σ ∧
      ∀ [PathConnectedSpace B]
        (σ' : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)),
        IsAdHolonomy A x₀ σ' →
          ∃ Ψ : adFramedDeformationSpace hβ hA x₀ ≃ₗ[ℝ] groupCohomology.cocycles₁ (Rep.of σ'),
            ∀ v : EG, ⇑(Ψ (adFramedDeformationSpace.coboundary hβ hA x₀ hF v)) =
              (groupCohomology.d₀₁ (Rep.of σ')).hom v := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  obtain ⟨φ, N, r, hφ, hker, hrN, hN, hr⟩ := Lie.exists_monoidHom_units_retract (I := IG) (G := G)
  have : ContinuousMul ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ := inferInstance
  have := Extend.contMDiffFiberBundle (P := P) (IB := IB) IG (hρ := hφ.continuous) hφ
  obtain ⟨A', h⟩ := isFlatCompanion_extend hβ hA hF hφ hker hrN hN hr
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj h.isConnectionForm' h.flat
  obtain ⟨σ, hσ⟩ := h.exists_isAdHolonomy hp ((proj_fiberwiseMap _ x₀).trans hx₀)
  exact ⟨σ, hσ, fun σ' hσ' ↦
    h.exists_equiv_cocycles₁ hp ((proj_fiberwiseMap _ x₀).trans hx₀) hσ' hF⟩

/-- The **adjoint holonomy representation** of a connection `A` with central curvature: the
representation of `π₁(B, b₀)` on the Lie algebra which sends the class of a smooth loop to `Ad(h)`,
where `h` is the holonomy of `A` along the loop based at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_ofCurve`). The holonomy `h`
itself depends on the loop and not only on its homotopy class, unless `A` is flat. -/
def adHolonomyRepresentation :
    Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G) :=
  (exists_isAdHolonomy_and_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose

/-- The adjoint holonomy representation sends the class of a `C²` loop `c`, run through from time
`s` to time `t`, to `Ad(h)`, where `h` is the holonomy of `A` along the loop based at `x₀`. -/
theorem adHolonomyRepresentation_ofCurve {c : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ}
    (hs : c s = b₀) (ht : c t = b₀) :
    adHolonomyRepresentation hβ hA hF x₀ hx₀
        (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Lie.adjointRepresentation ℝ IG G (holonomy A c s t x₀) :=
  (exists_isAdHolonomy_and_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose_spec.1 c hc s t hs ht

/-- Every operator of the adjoint holonomy representation is `Ad(h)` for a holonomy `h` of `A`
based at `x₀`. -/
theorem exists_mem_holonomySet_adHolonomyRepresentation_eq (γ : FundamentalGroup B b₀) :
    ∃ g ∈ holonomySet A x₀,
      adHolonomyRepresentation hβ hA hF x₀ hx₀ γ = Lie.adjointRepresentation ℝ IG G g := by
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  exact ⟨_, mem_holonomySet.2 ⟨c, 0, 1, hc, h₀.trans hx₀.symm, h₁.trans h₀.symm, rfl⟩,
    adHolonomyRepresentation_ofCurve hβ hA hF x₀ hx₀ hc h₀ h₁⟩

/-- **Uniqueness of the adjoint holonomy representation**: a representation of `π₁(B, b₀)` on the
Lie algebra which sends the class of every `C²` loop, run through from time `0` to time `1`, to the
adjoint action of its holonomy is the adjoint holonomy representation. -/
theorem eq_adHolonomyRepresentation
    {σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)}
    (hσ : ∀ (c : ℝ → B) (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (h₀ : c 0 = b₀) (h₁ : c 1 = b₀),
      σ (FundamentalGroup.ofCurve hc.continuous h₀ h₁) =
        Lie.adjointRepresentation ℝ IG G (holonomy A c 0 1 x₀)) :
    σ = adHolonomyRepresentation hβ hA hF x₀ hx₀ := MonoidHom.ext fun γ ↦ by
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  exact (hσ c hc h₀ h₁).trans
    (adHolonomyRepresentation_ofCurve hβ hA hF x₀ hx₀ hc h₀ h₁).symm

/-- For a flat connection the adjoint holonomy representation is `Ad ∘ ρ`, where `ρ` is the holonomy
representation. -/
theorem adHolonomyRepresentation_eq_comp_holonomy (hF' : gaugeCurvature β A = 0)
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) :
    adHolonomyRepresentation hβ hA (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero hF') x₀
        hx₀ =
      (Lie.adjointRepresentation ℝ IG G).comp (WithHorizontalLeafTopology.holonomy hp x₀ hx₀) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  exact (eq_adHolonomyRepresentation hβ hA _ x₀ hx₀ fun c hc h₀ h₁ ↦ congrArg _
    (WithHorizontalLeafTopology.holonomy_ofCurve hA hp hx₀ hc h₀ h₁)).symm

/-- The invariants of the adjoint holonomy representation are the holonomy invariants of `A`, so by
`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq` they form a space of the
dimension of the space `H⁰_A(B; ad P)` of parallel sections. -/
theorem invariants_adHolonomyRepresentation :
    (adHolonomyRepresentation hβ hA hF x₀ hx₀).invariants = holonomyInvariants A x₀ := by
  ext v
  rw [Representation.mem_invariants, mem_holonomyInvariants]
  refine ⟨fun hv h hh ↦ ?_, fun hv γ ↦ ?_⟩
  · obtain ⟨c, s, t, hc, hs, hts, rfl⟩ := mem_holonomySet.1 hh
    rw [← Lie.adjointRepresentation_apply, ← adHolonomyRepresentation_ofCurve hβ hA hF x₀ hx₀
      hc (hs.trans hx₀) ((hts.trans hs).trans hx₀)]
    exact hv _
  · obtain ⟨g, hg, hγ⟩ :=
      exists_mem_holonomySet_adHolonomyRepresentation_eq hβ hA hF x₀ hx₀ γ
    rw [hγ, Lie.adjointRepresentation_apply]
    exact hv g hg

/-- An `Ad`-invariant bilinear form is invariant under the adjoint holonomy representation. -/
theorem isInvariantForm_adHolonomyRepresentation
    {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
    (hΦ : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ) :
    Representation.IsInvariantForm (adHolonomyRepresentation hβ hA hF x₀ hx₀) Φ := by
  rw [Representation.isInvariantForm_iff_isIsometry] at hΦ ⊢
  intro γ
  obtain ⟨g, -, hγ⟩ := exists_mem_holonomySet_adHolonomyRepresentation_eq hβ hA hF x₀ hx₀ γ
  rw [hγ]
  exact hΦ g

variable [PathConnectedSpace B]

/-- **The framed deformation space of a connection with central curvature is a space of group
cocycles.** Over a connected σ-compact Hausdorff base, the framed deformation space of `A` at `x₀`
is isomorphic to the space of one-cocycles of `π₁(B, b₀)` with values in the adjoint holonomy
representation `σ`, in such a way that the coboundary `[d_A ξ]` of `v = ξ(x₀)` corresponds to the
group coboundary `γ ↦ σ(γ) v - v`. -/
theorem exists_adFramedDeformationSpace_equiv_cocycles₁ :
    ∃ Ψ : adFramedDeformationSpace hβ hA x₀ ≃ₗ[ℝ]
        groupCohomology.cocycles₁ (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀)),
      ∀ v : EG, ⇑(Ψ (adFramedDeformationSpace.coboundary hβ hA x₀ hF v)) =
        (groupCohomology.d₀₁
          (Rep.of (adHolonomyRepresentation hβ hA hF x₀ hx₀))).hom v :=
  (exists_isAdHolonomy_and_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose_spec.2 _
    (exists_isAdHolonomy_and_equiv_cocycles₁ hβ hA hF x₀ hx₀).choose_spec.1

end IsConnectionForm

end TauCeti.PrincipalBundle
