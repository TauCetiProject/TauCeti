/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.Intertwiner
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward.Naturality
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.Topology

/-!
# The adjoint holonomy representation of a connection with central curvature

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` over a σ-compact Hausdorff
base without boundary. Assume the base and group models are finite-dimensional and write `𝔤`
for the Lie algebra of `G`. Suppose the curvature is **central**, so every bracket
`[F_A(v, w), z]` vanishes. This holds for flat connections, and also for the Yang–Mills
connections over a surface with a fixed central curvature, such as the projectively flat connections
on a unitary bundle of nonzero degree. The holonomy of `A` along a `C²` loop can depend on the
representative of its based homotopy class, so `A` has in general no holonomy
representation `π₁(B, b₀) → G`. This file shows that the adjoint action of its holonomy does
descend to the fundamental group.

* **The adjoint holonomy representation.** There is exactly one representation `σ` of `π₁(B, b₀)` on
  `𝔤` which sends the class of every `C²` loop `c` to `Ad(hol_{x₀}(c))`, where the holonomy of `A`
  is based at a point `x₀` of the total space over `b₀`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`). Its invariants are
  the holonomy invariants of `A`. When the leaf projection of `A` is a quotient covering for the
  right action of `G`, we have `σ = Ad ∘ ρ` for the holonomy representation `ρ`. In particular,
  flatness gives this covering when the group model is boundaryless.

**Method.** Let `φ = Ad ⊕ 1 : G → H = GL(𝔤 × ℝ)`, let `f : P → Q` be the canonical map to the
extension of structure group `Q = P ×_φ H`, and let `A'` be the pushforward of `A` to `Q`, the
connection form with `f^* A' = dφ ∘ A`. Since `dφ` vanishes on the centre of `𝔤`, the connection
`A'` is flat. There are `G`-equivariant linear maps `N : 𝔤 → 𝔥` and `r : 𝔥 → 𝔤` with `r ∘ N = 1`
(`TauCeti.Lie.exists_monoidHom_units_retract`). These data form a **flat companion** of `A`
(`TauCeti.PrincipalBundle.IsFlatCompanion`,
`TauCeti.PrincipalBundle.IsConnectionForm.exists_isFlatCompanion`). The model of `H` is
finite-dimensional and boundaryless, so the leaf projection of `A'` is a quotient covering for
the right action of `H`. Its holonomy representation `ρ'` sends the class of a `C²` loop to the
image under `φ` of the holonomy of `A`
(`TauCeti.PrincipalBundle.IsFlatCompanion.holonomy_ofCurve_eq`), so `γ ↦ r ∘ Ad(ρ'(γ)) ∘ N` is a
representation which sends the class of every `C²` loop to the adjoint action of its holonomy.

## Main definitions

* `TauCeti.PrincipalBundle.IsFlatCompanion`: a flat connection form on a smooth fibre bundle
  with a fibrewise right action, an equivariant map from `P` and an equivariant embedding of
  `𝔤` with an equivariant retraction. The holonomy comparison assumes both bundles are principal.
* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation`: the adjoint holonomy
  representation of a connection with central curvature.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.exists_isFlatCompanion`: a connection with central
  curvature has a flat companion.
* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_ofCurve`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_adHolonomyRepresentation`: its values on `C²`
  loops, which characterize it.
* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_op_smul`: changing the base
  point `x₀` in its fibre conjugates it by the adjoint action.
* `TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_eq_comp_holonomy`:
  `σ = Ad ∘ ρ` when the leaf projection is a quotient covering for the right action of `G`.
* `TauCeti.PrincipalBundle.IsConnectionForm.invariants_adHolonomyRepresentation`: its
  invariants are the holonomy invariants of `A`. For a preconnected base and boundaryless
  group model these are the values at `x₀` of parallel sections of `ad P`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (connections with central curvature and
  representations of central extensions of the fundamental group).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap proj proj_fiberwiseMap)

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

/-- `σ` is the adjoint action of the holonomies of `A` along `C²` loops based at `x₀`. -/
private def IsAdHolonomy (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    {b₀ : B} (x₀ : ManifoldTotalSpace G P)
    (σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G)) : Prop :=
  ∀ (c : ℝ → B) (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) (s t : ℝ) (hs : c s = b₀) (ht : c t = b₀),
    σ (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Lie.adjointRepresentation ℝ IG G (holonomy A c s t x₀)

/-! ### Flat companions -/

section Companion

variable {H : Type*} {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]
  {β' : EH →L[ℝ] EH →L[ℝ] EH} {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
  {f : ∀ b, P b → Q b} {φ : G →* H} {N : EG →L[ℝ] EH} {r : EH →L[ℝ] EG}

/-- A **flat companion** of a connection form `A` on `P`: a flat connection form `A'` on a smooth
fibre bundle `Q` with a fibrewise right `H`-action, a smooth fibrewise map `f : P → Q`
equivariant along a smooth homomorphism `φ : G → H` with `f^* A' = dφ ∘ A`, and a continuous
linear embedding `N : 𝔤 → 𝔥` with a continuous linear retraction `r`, both `G`-equivariant. -/
structure IsFlatCompanion (β : EG →L[ℝ] EG →L[ℝ] EG) (β' : EH →L[ℝ] EH →L[ℝ] EH)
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

/-- The map of total spaces of a flat companion intertwines right translations via `φ`. -/
theorem fiberwiseMap_op_smul (h : IsFlatCompanion β β' A A' f φ N r)
    (x : ManifoldTotalSpace G P) (g : G) :
    fiberwiseMap (F' := H) f (op g • x) = op (φ g) • fiberwiseMap f x :=
  ManifoldTotalSpace.fiberwiseMap_smul (f := fun a : Gᵐᵒᵖ ↦ op (φ a.unop))
    (fun b p a ↦ h.map_op_smul b p a.unop) (op g) x

variable [PrincipalBundle G P] [PrincipalBundle H Q] [CompleteSpace EG]
  (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A')) Hᵐᵒᵖ) {b₀ : B}
  {x₀ : ManifoldTotalSpace G P} (hx₀ : proj H Q (fiberwiseMap f x₀) = b₀)

/-- Suppose both bundles are principal, the source group model is complete, and the leaf
projection of the flat companion is a quotient covering for the right action of `H`.
On the class of a `C²` loop at `b₀`, the companion's holonomy representation based at `f(x₀)`
gives the image under `φ` of the holonomy of `A` based at `x₀`.
The image of the source lift gives a projecting lift in the companion
without a completeness assumption on the target group model. -/
theorem holonomy_ofCurve_eq (h : IsFlatCompanion β β' A A' f φ N r) {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ} (hs : c s = b₀) (ht : c t = b₀) :
    WithHorizontalLeafTopology.holonomy hp _ hx₀ (FundamentalGroup.ofCurve hc.continuous hs ht) =
      φ (holonomy A c s t x₀) := by
  have hx : proj G P x₀ = c s := by rw [hs, ← hx₀, proj_fiberwiseMap]
  have hproj (u : ℝ) :
      proj H Q (horizontalLift A' c s (fiberwiseMap f x₀) u) = c u := by
    rw [← h.isConnectionForm.fiberwiseMap_horizontalLift h.isConnectionForm' h.mpullback_eq hc,
      proj_fiberwiseMap, h.isConnectionForm.proj_horizontalLift hc hx]
  rw [WithHorizontalLeafTopology.holonomy_ofCurve_of_proj_horizontalLift h.isConnectionForm' hp
    hx₀ hc.continuous hs ht (fun _ ↦ hproj _)]
  exact h.isConnectionForm.holonomy_fiberwiseMap (φ := φ) h.isConnectionForm' h.mpullback_eq
    (h.fiberwiseMap_op_smul x₀) hc

variable [IB.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B]

/-- With complete source group model, each value of the companion representation lies in `φ(G)`
by choosing a `C²` representative of the loop class. -/
private theorem exists_holonomy_eq (h : IsFlatCompanion β β' A A' f φ N r)
    (γ : FundamentalGroup B b₀) :
    ∃ g : G, WithHorizontalLeafTopology.holonomy hp _ hx₀ γ = φ g := by
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  exact ⟨holonomy A c 0 1 x₀, h.holonomy_ofCurve_eq hp hx₀ hc h₀ h₁⟩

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
    obtain ⟨g, hg⟩ := h.exists_holonomy_eq hp hx₀ γ
    obtain ⟨k, hk⟩ := h.exists_holonomy_eq hp hx₀ δ
    rw [map_mul, show ρ γ = φ g from hg, show ρ δ = φ k from hk, ← map_mul, hL, hL, hL, map_mul]
    exact Module.End.mul_eq_comp _ _
  have hone : L (ρ 1) = LinearMap.id := by
    rw [map_one, ← map_one φ, hL, map_one]
    exact Module.End.one_eq_id
  exact ⟨⟨⟨fun γ ↦ L (ρ γ), hone⟩, hmul⟩, fun c hc s t hs ht ↦
    (congrArg L (h.holonomy_ofCurve_eq hp hx₀ hc hs ht)).trans (hL _)⟩

end IsFlatCompanion

end Companion

/-! ### Connections with central curvature -/

namespace IsConnectionForm

variable [PrincipalBundle G P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  [IB.Boundaryless] [T2Space B] [SigmaCompactSpace B]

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
  (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0)

include hβ hA hF in
/-- **A connection with central curvature has a flat companion**: the pushforward of `A` to the
extension of the structure group along `Ad ⊕ 1 : G → GL(𝔤 × ℝ)`. -/
theorem exists_isFlatCompanion :
    ∃ (φ : G →* ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ)
      (hφ : ContMDiff IG 𝓘(ℝ, (EG × ℝ) →L[ℝ] (EG × ℝ)) ∞ φ)
      (_ : ContinuousMul ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ)
      (_ : ContMDiffFiberBundle ∞ ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ (Extend P φ hφ.continuous) IB
        𝓘(ℝ, (EG × ℝ) →L[ℝ] (EG × ℝ)))
      (N : EG →L[ℝ] (EG × ℝ) →L[ℝ] (EG × ℝ)) (r : ((EG × ℝ) →L[ℝ] (EG × ℝ)) →L[ℝ] EG)
      (A' : SmoothForm (IB.prod 𝓘(ℝ, (EG × ℝ) →L[ℝ] (EG × ℝ)))
        (ManifoldTotalSpace ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ (Extend P φ hφ.continuous))
        ((EG × ℝ) →L[ℝ] (EG × ℝ)) 1),
      IsFlatCompanion β
        (GroupLieAlgebra.bracketCLM 𝓘(ℝ, (EG × ℝ) →L[ℝ] (EG × ℝ)) ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ) A A'
        (fun _ ↦ Extend.inl φ hφ.continuous) φ N r := by
  obtain ⟨φ, N, r, hφ, hker, hrN, hN, hr⟩ := Lie.exists_monoidHom_units_retract (I := IG) (G := G)
  have hmul : ContinuousMul ((EG × ℝ) →L[ℝ] (EG × ℝ))ˣ := inferInstance
  have := Extend.contMDiffFiberBundle (P := P) (IB := IB) IG (hρ := hφ.continuous) hφ
  obtain ⟨A', h⟩ := isFlatCompanion_extend hβ hA hF hφ hker hrN hN hr
  exact ⟨φ, hφ, hmul, this, N, r, A', h⟩

variable {b₀ : B} (x₀ : ManifoldTotalSpace G P) (hx₀ : proj G P x₀ = b₀)

include hβ hA hF hx₀ in
/-- The adjoint holonomies of a connection with central curvature form a representation of the
fundamental group, by the flat companion on the extension of the structure group along
`Ad ⊕ 1 : G → GL(𝔤 × ℝ)`. -/
private theorem exists_isAdHolonomy :
    ∃ σ : Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G), IsAdHolonomy A x₀ σ := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  obtain ⟨φ, hφ, _, _, N, r, A', h⟩ := exists_isFlatCompanion hβ hA hF
  exact h.exists_isAdHolonomy (WithHorizontalLeafTopology.isQuotientCoveringMap_proj
    h.isConnectionForm' h.flat) ((proj_fiberwiseMap _ x₀).trans hx₀)

/-- The **adjoint holonomy representation** of a connection `A` with central curvature: the
representation of `π₁(B, b₀)` on the Lie algebra which sends the class of a `C²` loop to `Ad(h)`,
where `h` is the holonomy of `A` along the loop based at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.adHolonomyRepresentation_ofCurve`). The holonomy `h`
itself can vary within a based homotopy class when `A` is not flat. -/
def adHolonomyRepresentation :
    Representation ℝ (FundamentalGroup B b₀) (GroupLieAlgebra IG G) :=
  (exists_isAdHolonomy hβ hA hF x₀ hx₀).choose

/-- The adjoint holonomy representation sends the class of a `C²` loop `c`, run through from time
`s` to time `t`, to `Ad(h)`, where `h` is the holonomy of `A` along the loop based at `x₀`. -/
theorem adHolonomyRepresentation_ofCurve {c : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ}
    (hs : c s = b₀) (ht : c t = b₀) :
    adHolonomyRepresentation hβ hA hF x₀ hx₀
        (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Lie.adjointRepresentation ℝ IG G (holonomy A c s t x₀) :=
  (exists_isAdHolonomy hβ hA hF x₀ hx₀).choose_spec c hc s t hs ht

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

/-- **Change of the point of the fibre**: the adjoint holonomy representation based at `x₀ · g` is
the conjugate `Ad(g⁻¹) ∘ σ ∘ Ad(g)` of the one based at `x₀`. -/
theorem adHolonomyRepresentation_op_smul (g : G) (γ : FundamentalGroup B b₀) :
    adHolonomyRepresentation hβ hA hF (op g • x₀) ((ManifoldTotalSpace.proj_smul _ x₀).trans hx₀)
        γ =
      Lie.adjointRepresentation ℝ IG G g⁻¹ ∘ₗ adHolonomyRepresentation hβ hA hF x₀ hx₀ γ ∘ₗ
        Lie.adjointRepresentation ℝ IG G g := by
  obtain ⟨c, hc, h₀, h₁, rfl⟩ := FundamentalGroup.exists_contMDiff_ofCurve_eq IB 2 γ
  rw [adHolonomyRepresentation_ofCurve hβ hA hF x₀ hx₀ hc h₀ h₁,
    adHolonomyRepresentation_ofCurve hβ hA hF _ _ hc h₀ h₁,
    hA.holonomy_op_smul, map_mul, map_mul,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- When the leaf projection of `A` is a quotient covering for the right action of `G`, the
adjoint holonomy representation is `Ad ∘ ρ`, where `ρ` is the holonomy representation. -/
theorem adHolonomyRepresentation_eq_comp_holonomy
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) :
    adHolonomyRepresentation hβ hA hF x₀ hx₀ =
      (Lie.adjointRepresentation ℝ IG G).comp (WithHorizontalLeafTopology.holonomy hp x₀ hx₀) := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  exact (eq_adHolonomyRepresentation hβ hA hF x₀ hx₀ fun c hc h₀ h₁ ↦ congrArg _
    (WithHorizontalLeafTopology.holonomy_ofCurve hA hp hx₀ hc h₀ h₁)).symm

/-- The invariants of the adjoint holonomy representation are the holonomy invariants of `A`.
If the base is preconnected and the group model is boundaryless, they have the same dimension
as the space `H⁰_A(B; ad P)` of parallel sections by
`TauCeti.PrincipalBundle.IsConnectionForm.finrank_ker_adCovariantDeriv_eq`. -/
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
end IsConnectionForm

end TauCeti.PrincipalBundle
