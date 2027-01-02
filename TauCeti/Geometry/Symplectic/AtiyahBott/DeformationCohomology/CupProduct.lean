/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Period.SurfaceGroup.CupProduct
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.FirstCohomology
public import TauCeti.Geometry.Symplectic.AtiyahBott.DeformationCohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.CupPairing
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup.FundamentalChain

/-!
# The Atiyah–Bott form is the cup product pairing of the surface group

Let `P → Σ` be a smooth principal `G`-bundle over a closed connected oriented surface, `κ` a
bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a flat connection
with holonomy representation `ρ : π₁(Σ, b₀) →* G`. Let `e : S⁺(g, 0) ≃* π₁(Σ, b₀)` be an
identification of the fundamental group with the closed orientable surface group of genus `g`.

For tensorial one-forms `a`, `b` with `d_A a = d_A b = 0`, with period cocycles
`u_a, u_b ∈ Z¹(π₁(Σ, b₀); 𝔤_(Ad ρ))`
(`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle`),

`∫_Σ κ(a ∧ b) = ± κ(u_a ⌣ u_b)[r]`,

where the right-hand side is the cup product paired through `κ` and evaluated on the fundamental
two-chain of the relator `r` of `S⁺(g, 0)`, Goldman's pairing
(`Representation.orientableCocyclesPairing`). The sign `TauCeti.fundamentalChainSign o e` depends
only on the orientation `o` of `Σ` and on `e`, and not on the bundle, the connection, the forms or
`κ`. So the isomorphism `H¹_A(Σ; ad P) ≃ H¹(π₁(Σ, b₀); 𝔤_(Ad ρ))`
(`TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1`) carries the Atiyah–Bott form to
Goldman's form on the cohomology of the surface group, up to this sign.

On the universal cover `p : X → Σ` the pullbacks of `a` and `b` along the horizontal lift `X → P`
have primitives `f_a`, `f_b : X → 𝔤`, and `p^* κ(a ∧ b) = κ(df_a ∧ df_b)`. The primitives change
under a deck transformation `γ` by `f(γ x) = Ad(ρ γ) f(x) + u(γ)`, so the formula is the comparison
of integration with the cup product in a local system
(`TauCeti.integralTopForm_eq_fundamentalChainSign_mul_evalFundamentalChain_cup`).

## Main definitions

* `TauCeti.PrincipalBundle.adHolonomySurfaceRepresentation`: the representation of `S⁺(g, 0)` on
  `𝔤` by the adjoint operators of the holonomies.

## Main results

* `TauCeti.PrincipalBundle.atiyahBottForm_eq_fundamentalChainSign_mul_orientableCocyclesPairing`:
  the Atiyah–Bott form of two forms is the cup product pairing of their period cocycles, up to sign.
* `adCohomologyOne.atiyahBottForm_eq_fundamentalChainSign_mul_orientableH1Pairing`, in the namespace
  `TauCeti.PrincipalBundle`: the Atiyah–Bott form on `H¹_A(Σ; ad P)` is the cup product pairing on
  the first cohomology of the surface group, up to sign.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the cup product pairing on `H¹(π; 𝔤_(Ad ρ))` and the de Rham description).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the symplectic form on the space of connections).
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold
open TauCeti.UniversalCover (basepointLift)
open TauCeti.PrincipalBundle.WithHorizontalLeafTopology (universalCoverLift
  contMDiff_universalCoverLift proj_universalCoverLift)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type} {G : Type*}
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  {Φ : LinearMap.BilinForm ℝ (GroupLieAlgebra IG G)}
  (hΦ : ∀ u v : GroupLieAlgebra IG G, Φ u v = κ u v)

/-- The representation of the surface group `S⁺(g, 0)` on the Lie algebra by the adjoint operators
of the holonomies of a flat connection, for an identification `e : S⁺(g, 0) ≃* π₁(B, b₀)`. -/
abbrev adHolonomySurfaceRepresentation
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀) :
    Representation ℝ (SurfaceGroup.Orientable g 0) (GroupLieAlgebra IG G) :=
  ((Lie.adjointRepresentation ℝ IG G).comp (WithHorizontalLeafTopology.holonomy hp x₀ hx₀)).comp
    (e : SurfaceGroup.Orientable g 0 →* FundamentalGroup B b₀)

omit [PrincipalBundle G P] in
/-- An element `γ` of the surface group acts by the adjoint operator of the holonomy of `e γ`. Not
`@[simp]`: `simp` first unfolds the representation in the left-hand side. -/
theorem adHolonomySurfaceRepresentation_apply
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀) (γ : SurfaceGroup.Orientable g 0)
    (v : GroupLieAlgebra IG G) :
    adHolonomySurfaceRepresentation hp x₀ hx₀ e γ v = Lie.adjointContinuousLinearMap (I := IG)
      (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ (e γ)) v :=
  Lie.adjointRepresentation_apply _ v

omit [PrincipalBundle G P] in
include hκ hΦ in
/-- An `Ad`-invariant form on `𝔤` is invariant for the holonomies. -/
theorem isInvariantForm_adHolonomySurfaceRepresentation
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) {g : ℕ}
    (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀) :
    Representation.IsInvariantForm (adHolonomySurfaceRepresentation hp x₀ hx₀ e) Φ := by
  have h : Representation.IsInvariantForm (Lie.adjointRepresentation ℝ IG G) Φ :=
    Representation.isInvariantForm_iff.2 fun g u v ↦ by
      rw [hΦ, hΦ, Lie.adjointRepresentation_apply, Lie.adjointRepresentation_apply]
      exact hκ g u v
  exact (h.comp _).comp _

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  [T2Space B] [PathConnectedSpace B] [CompactSpace B]
  (o : Manifold.Orientation IB B (Fin 2))
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A) (hF : gaugeCurvature β A = 0)
  (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) {g : ℕ}
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)

omit [PathConnectedSpace B] [CompactSpace B] in
/-- On the universal cover, `κ(a ∧ b)` is `κ(df_a ∧ df_b)` for the horizontal primitives `f_a`,
`f_b`. -/
private theorem mpullback_proj_adPairing_eq (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    SmoothForm.mpullback UniversalCover.proj (UniversalCover.contMDiff_proj b₀)
        (adPairing κ hκ (a : adTensorialForms G P IB IG 1) b) =
      SmoothForm.wedgeWith κ
        (mextDerivₗ IB 0 (IsConnectionForm.horizontalPrimitive hβ hA hF hp x₀ hx₀ a))
        (mextDerivₗ IB 0 (IsConnectionForm.horizontalPrimitive hβ hA hF hp x₀ hx₀ b)) := by
  have hs := contMDiff_universalCoverLift hA hF hp x₀ hx₀
  have hcomp : ManifoldTotalSpace.proj G P ∘ universalCoverLift hp x₀ hx₀ =
      (UniversalCover.proj : UniversalCover b₀ → B) :=
    funext (proj_universalCoverLift hp x₀ hx₀)
  have h := congrArg (SmoothForm.mpullback _ hs)
    (mpullback_proj_adPairing (hκ := hκ) (η := (a : adTensorialForms G P IB IG 1))
      (η' := (b : adTensorialForms G P IB IG 1)))
  rw [SmoothForm.mpullback_mpullback] at h
  rw [IsConnectionForm.mextDerivₗ_horizontalPrimitive,
    IsConnectionForm.mextDerivₗ_horizontalPrimitive]
  refine Eq.trans ?_ (h.trans (SmoothForm.mpullback_wedgeWith _ _ _ _ _))
  congr 2
  exact hcomp.symm

include hΦ in
/-- **The Atiyah–Bott form is the cup product pairing of the period cocycles.** Let `A` be a flat
connection over a closed connected oriented surface, with holonomy representation `ρ` based at `x₀`,
and `e : S⁺(g, 0) ≃* π₁(B, b₀)`. For tensorial one-forms `a`, `b` with `d_A a = d_A b = 0`, the
integral `Ω(a, b) = ∫_B κ(a ∧ b)` is Goldman's cup product pairing of the period cocycles of `a` and
`b`, up to the sign `fundamentalChainSign o e`. -/
theorem atiyahBottForm_eq_fundamentalChainSign_mul_orientableCocyclesPairing
    (a b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    atiyahBottForm hκ o (a : adTensorialForms G P IB IG 1) b =
      ((fundamentalChainSign o e : ℤ) : ℝ) *
        Representation.orientableCocyclesPairing
          (adHolonomySurfaceRepresentation hp x₀ hx₀ e) Φ
          (groupCohomology.cocycles₁CompEquiv _ e
            (IsConnectionForm.periodCocycle hβ hA hF hp x₀ hx₀ a))
          (groupCohomology.cocycles₁CompEquiv _ e
            (IsConnectionForm.periodCocycle hβ hA hF hp x₀ hx₀ b)) := by
  -- The adjoint operators of the holonomies, as operators of the model space `EG` of `𝔤`.
  let L : FundamentalGroup B b₀ → EG →L[ℝ] EG := fun γ ↦ Lie.adjointContinuousLinearMap (I := IG)
    (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ)
  let c (a : LinearMap.ker (adCovariantExtDeriv hβ hA)) (γ : FundamentalGroup B b₀) : EG :=
    IsConnectionForm.periodCocycle hβ hA hF hp x₀ hx₀ a γ
  have hL (γ δ : FundamentalGroup B b₀) (v : EG) : L (γ * δ) v = L γ (L δ v) := by
    have h (γ : FundamentalGroup B b₀) (v : GroupLieAlgebra IG G) :
        (adHolonomyRep hp x₀ hx₀).ρ γ v = L γ v := adHolonomyRep_ρ_apply hp x₀ hx₀ γ v
    refine (h (γ * δ) v).symm.trans ?_
    rw [map_mul]
    exact (h γ _).trans (congrArg (L γ) (h δ v))
  have hf (a : LinearMap.ker (adCovariantExtDeriv hβ hA)) (γ : FundamentalGroup B b₀)
      (x : UniversalCover b₀) :
      (IsConnectionForm.horizontalPrimitive hβ hA hF hp x₀ hx₀ a).val (γ • x) 0 =
        L γ ((IsConnectionForm.horizontalPrimitive hβ hA hF hp x₀ hx₀ a).val x 0) + c a γ :=
    (IsConnectionForm.horizontalPrimitive_smul hβ hA hF hp x₀ hx₀ a γ x).trans
      (congrArg (L γ _ + ·) (IsConnectionForm.periodCocycle_apply hβ hA hF hp x₀ hx₀ a γ).symm)
  rw [atiyahBottForm_apply, Representation.orientableCocyclesPairing_eq_evalFundamentalChain]
  refine (integralTopForm_eq_fundamentalChainSign_mul_evalFundamentalChain_cup o e (fun γ ↦ hκ _) hL
    (hf a) (hf b) (mpullback_proj_adPairing_eq hκ hβ hA hF hp x₀ hx₀ a b)).trans ?_
  congr 2
  funext γ δ
  rw [groupCohomology.cocycles₁CompEquiv_apply, groupCohomology.cocycles₁CompEquiv_apply, hΦ]
  exact congrArg (κ _) (adHolonomySurfaceRepresentation_apply hp x₀ hx₀ e γ _).symm

namespace adCohomologyOne

include hΦ in
/-- **The Atiyah–Bott form on `H¹_A` is the cup product pairing.** For a flat connection over a
closed connected oriented surface, the isomorphism
`H¹_A(B; ad P) ≃ H¹(π₁(B, b₀); 𝔤_(Ad ρ)) ≃ H¹(S⁺(g, 0); 𝔤_(Ad ρ))` carries the Atiyah–Bott form to
Goldman's cup product pairing, up to the sign `fundamentalChainSign o e`. -/
theorem atiyahBottForm_eq_fundamentalChainSign_mul_orientableH1Pairing (hκs : ∀ u v, κ u v = κ v u)
    (x y : adCohomologyOne hβ hA) :
    atiyahBottForm hκ o hβ hκs hA x y =
      ((fundamentalChainSign o e : ℤ) : ℝ) *
        Representation.orientableH1Pairing
          (adHolonomySurfaceRepresentation hp x₀ hx₀ e) Φ
          (isInvariantForm_adHolonomySurfaceRepresentation hκ hΦ hp x₀ hx₀ e)
          (groupCohomology.H1CompEquiv _ e
            (IsConnectionForm.adCohomologyOneEquivH1 hβ hA hF hp x₀ hx₀ x))
          (groupCohomology.H1CompEquiv _ e
            (IsConnectionForm.adCohomologyOneEquivH1 hβ hA hF hp x₀ hx₀ y)) := by
  obtain ⟨a, rfl⟩ := mk_surjective hβ hA x
  obtain ⟨b, rfl⟩ := mk_surjective hβ hA y
  rw [atiyahBottForm_mk_mk, IsConnectionForm.adCohomologyOneEquivH1_mk,
    IsConnectionForm.adCohomologyOneEquivH1_mk, groupCohomology.H1CompEquiv_H1π,
    groupCohomology.H1CompEquiv_H1π, Representation.orientableH1Pairing_H1π,
    atiyahBottForm_eq_fundamentalChainSign_mul_orientableCocyclesPairing hκ hΦ o hβ hA hF hp x₀ hx₀
      e]

end adCohomologyOne

end TauCeti.PrincipalBundle
