/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.UniversalCover
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed.Period
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.UniversalCover
import TauCeti.RepresentationTheory.Affine

/-!
# The framed deformation space of a flat connection as a space of group cocycles

For the cocycle description we assume finite-dimensional boundaryless base and group models.

Let `A` be a flat connection form on a smooth principal `G`-bundle `P → B` over a connected
σ-compact Hausdorff base without boundary, with Lie algebra `𝔤`. Fix a point `x₀` of the total space
over `b₀`, and let `ρ : π₁(B, b₀) →* G` be the holonomy representation based at `x₀`. This file
proves that the framed deformation space
`T_fr = ker (d_A : Ω¹ → Ω²) / d_A {ξ ∈ Ω⁰ | ξ(x₀) = 0}`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace`) is the space of one-cocycles of the fundamental
group with values in the representation `𝔤_(Ad ρ)`
(`TauCeti.PrincipalBundle.adHolonomyRep`):

`T_fr ≃ Z¹(π₁(B, b₀); 𝔤_(Ad ρ))`

(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`).

Let `s : X → P` be the horizontal lift of the universal cover `X → B` with `s e₀ = x₀`, where `e₀`
is the constant path (`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.universalCoverLift`).
Since `s^* A = 0`, the pullback along `s` turns the covariant derivatives into the exterior
derivative, and it identifies the forms on `B` with values in `ad P` with the `𝔤`-valued forms on
`X` which are equivariant for `Ad ρ`.

* **The cocycle.** If `d_A b = 0`, then `s^* b` is closed, and has a unique primitive `f : X → 𝔤`
  with `f(e₀) = 0`
  (`TauCeti.PrincipalBundle.IsConnectionForm.horizontalPrimitive`). It satisfies
  `f (γ • e) = Ad(ρ γ) f(e) + c(γ)` with `c(γ) = f (γ • e₀)`, so `c` is a cocycle, the **period
  cocycle** of `b` (`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle`).
* **Loops.** On the class `γ` of a `C¹` loop `α` with holonomy `h` at `x₀`, the period cocycle of
  `b` takes the value `-Ad(h) ∫_L b`, where `L` is the horizontal lift of `α` through `x₀`
  (`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_ofCurve`). Indeed `L = s ∘ C` for the
  lift `C` of `α` to `X` through `e₀`, which ends at `γ⁻¹ • e₀`, so
  `∫_L b = f (γ⁻¹ • e₀) = c(γ⁻¹)`. Every class of `π₁(B, b₀)` contains such a loop, so these values
  determine the cocycle.
* **Coboundaries.** The period cocycle of `d_A ξ` is `γ ↦ Ad(ρ γ) ξ(x₀) - ξ(x₀)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.coe_periodCocycle_adCovariantDeriv`).
* **The kernel.** If `c = 0`, then `f` is equivariant, so it is the pullback of a section `ξ` of
  `ad P`, for which `b = d_A ξ` and `ξ(x₀) = 0`
  (`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_eq_zero_iff`).
* **Surjectivity.** A cocycle `c` defines an action of `π₁(B, b₀)` on `𝔤` by the affine maps
  `v ↦ Ad(ρ γ) v + c(γ)`, and there is a smooth map `f : X → 𝔤` equivariant for it
  (`TauCeti.UniversalCover.exists_contMDiff_smul_eq_apply`). Its differential is equivariant for
  `Ad ρ`, so it is the pullback of a form `b` with values in `ad P`, with `d_A b = 0`. The period
  cocycle of `b` differs from `c` by the coboundary of `f(e₀)`
  (`TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_surjective`).

Under the isomorphism the coboundary `𝔤 → T_fr` of the framed deformation space becomes the
coboundary `v ↦ (γ ↦ Ad(ρ γ) v - v)` of group cohomology, so the exact sequence
`0 → 𝔤 / ev(H⁰_A) → T_fr → H¹_A → 0` corresponds to `0 → 𝔤 / 𝔤^ρ → Z¹ → H¹ → 0`. The isomorphism of
the last terms is `TauCeti.PrincipalBundle.IsConnectionForm.adCohomologyOneEquivH1`.

The base `B` lives in `Type`, because the group cohomology of Mathlib takes the group in the
universe of the coefficient ring `ℝ`.

## Main definitions

* `TauCeti.PrincipalBundle.adHolonomyRep`: the representation `𝔤_(Ad ρ)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalPrimitive`: the primitive on the universal
  cover.
* `TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle`: the period cocycle.
* `TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceToCocycles₁`: the injective map
  `T_fr → Z¹(π₁(B, b₀); 𝔤_(Ad ρ))` induced by the period cocycle.
* `TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`: the
  isomorphism `T_fr ≃ Z¹(π₁(B, b₀); 𝔤_(Ad ρ))`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.horizontalPrimitive_smul`: equivariance of the
  primitive.
* `TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_ofCurve`: the period cocycle on
  `C¹` loops in terms of horizontal periods.
* `TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁_ofCurve`: the
  corresponding formula for framed deformation classes on `C²` loops.
* `TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_eq_zero_iff`,
  `TauCeti.PrincipalBundle.IsConnectionForm.coe_periodCocycle_mem_coboundaries₁_iff`: the forms
  whose period cocycle vanishes, and those for which it is a coboundary.
* `TauCeti.PrincipalBundle.IsConnectionForm.periodCocycle_surjective`: every cocycle is a period
  cocycle.
* `TauCeti.PrincipalBundle.IsConnectionForm.coe_adFramedDeformationSpaceEquivCocycles₁_coboundary`:
  compatibility with the coboundaries.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Adv. Math. 54 (1984),
  200–225, §1 (the tangent space of the representation variety as group cocycles, and its
  identification with the de Rham cohomology of the flat adjoint bundle).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke Math. J. 80
  (1995), 737–756, §2 (the based gauge group and the framed moduli space).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.UniversalCover (basepointLift)
open TauCeti.PrincipalBundle.WithHorizontalLeafTopology (universalCoverLift
  universalCoverLift_smul proj_universalCoverLift
  gaugeCurvature_eq_zero_of_continuous_proj
  universalCoverLift_basepointLift)

namespace TauCeti

namespace PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type} {G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- The representation `𝔤_(Ad ρ)` of the fundamental group on the Lie algebra: the adjoint
representation composed with the holonomy representation `ρ` based at `x₀`. -/
abbrev adHolonomyRep
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) :
    Rep ℝ (FundamentalGroup B b₀) :=
  Rep.of ((Lie.adjointRepresentation ℝ IG G).comp
    (WithHorizontalLeafTopology.holonomy hp x₀ hx₀))

omit [PrincipalBundle G P] in
/-- The representation `𝔤_(Ad ρ)` acts by the adjoint operators of the holonomies. Not `@[simp]`:
`simp` already proves it by unfolding the representation. -/
theorem adHolonomyRep_ρ_apply
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)
    (γ : FundamentalGroup B b₀) (v : GroupLieAlgebra IG G) :
    (adHolonomyRep hp x₀ hx₀).ρ γ v = Lie.adjointContinuousLinearMap (I := IG)
      (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ) v :=
  Lie.adjointRepresentation_apply _ v

omit [PrincipalBundle G P] in
/-- The coboundary of `v` is `γ ↦ Ad(ρ γ) v - v`. -/
private theorem d₀₁_adHolonomyRep_apply
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
    (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀) (v : EG)
    (γ : FundamentalGroup B b₀) :
    (groupCohomology.d₀₁ (adHolonomyRep hp x₀ hx₀)).hom v γ =
      HSub.hSub (α := EG) (β := EG) (Lie.adjointContinuousLinearMap (I := IG)
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ) v) v :=
  (groupCohomology.d₀₁_hom_apply (adHolonomyRep hp x₀ hx₀) v γ).trans
    (congrArg (HSub.hSub (α := EG) (β := EG) · v) (adHolonomyRep_ρ_apply hp x₀ hx₀ γ v))

namespace IsConnectionForm

/-- For a connection form with continuous leaf projection, the covariant derivative of each
adjoint section is covariantly closed. -/
private theorem adCovariantDeriv_mem_ker_of_continuous_proj
    [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hp : Continuous (WithHorizontalLeafTopology.proj (A := A)))
    (ξ : adTensorialForms G P IB IG 0) :
    adCovariantDeriv hβ hA ξ ∈ LinearMap.ker (adCovariantExtDeriv hβ hA) :=
  adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA
    (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero
      (gaugeCurvature_eq_zero_of_continuous_proj hβ hA hp)) ξ

variable [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
  [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A)

section Primitive

variable (hp : IsCoveringMap (WithHorizontalLeafTopology.proj (A := A))) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-! ### The covariant derivative on the universal cover -/

section Pull

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]

/-- The pullback of forms along the horizontal lift of the universal cover. -/
private abbrev pull (k : ℕ) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k →ₗ[ℝ]
    SmoothForm IB (UniversalCover b₀) EG k :=
  SmoothForm.mpullback (universalCoverLift hp x₀ hx₀)
    (hp.contMDiff_universalCoverLift x₀ hx₀)

private theorem pull_self : pull hp x₀ hx₀ 1 A = 0 := by
  refine SmoothBundleForm.ext_eval₁ fun e v ↦ ?_
  rw [SmoothForm.mpullback_apply_one]
  exact mem_horizontalDistribution.1 (hp.mfderiv_universalCoverLift_mem x₀ hx₀ e v)

private theorem pull_gaugeCovariantDeriv
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0) :
    pull hp x₀ hx₀ 1 (gaugeCovariantDeriv β A ξ) =
      mextDerivₗ IB 0 (pull hp x₀ hx₀ 0 ξ) := by
  rw [mpullback_gaugeCovariantDeriv, pull_self, gaugeCovariantDeriv_zero]

private theorem pull_gaugeCovariantExtDeriv
    (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    pull hp x₀ hx₀ 2 (gaugeCovariantExtDeriv β A b) =
      mextDerivₗ IB 1 (pull hp x₀ hx₀ 1 b) := by
  rw [mpullback_gaugeCovariantExtDeriv, pull_self, gaugeCovariantExtDeriv_zero]

end Pull

/-! ### Primitives on the universal cover -/

variable [T2Space B]

/-- On the universal cover, the pullback of a tensorial one-form `b` with `d_A b = 0` along the
horizontal lift has exactly one primitive vanishing at the constant path. -/
private theorem existsUnique_primitive (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    ∃! f : SmoothForm IB (UniversalCover b₀) EG 0,
      mextDerivₗ IB 0 f = pull hp x₀ hx₀ 1 b.val ∧ f.val (basepointLift b₀) 0 = 0 := by
  have hb : mextDerivₗ IB 1 (pull hp x₀ hx₀ 1 b.val) = 0 := by
    rw [← pull_gaugeCovariantExtDeriv, ← coe_adCovariantExtDeriv hβ hA, LinearMap.mem_ker.1
      b.property, Submodule.coe_zero, map_zero]
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top
    (pull hp x₀ hx₀ 1 b.val).isSmoothForm ((mextDerivₗ_apply IB 1 _).symm.trans
      (congrArg Subtype.val hb))
  set f : SmoothForm IB (UniversalCover b₀) EG 0 := ⟨ψ, hψ.mem_smoothBundleForms⟩
  have hf : mextDerivₗ IB 0 f = pull hp x₀ hx₀ 1 b.val :=
    Subtype.ext ((mextDerivₗ_apply IB 0 f).trans hdψ)
  refine ⟨f - SmoothForm.ofFunction (ContMDiffMap.const (f.val (basepointLift b₀) 0)),
    ⟨?_, ?_⟩, fun f' ⟨hf', hf₀'⟩ ↦ ?_⟩
  · rw [map_sub, mextDerivₗ_ofFunction_const, sub_zero, hf]
  · rw [Submodule.coe_sub, Pi.sub_apply, sub_apply, SmoothForm.ofFunction_const_apply_zero,
      sub_self]
  · refine SmoothBundleForm.ext fun e v ↦ ?_
    have h := SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq (hf'.trans hf.symm) e
      (basepointLift b₀)
    rw [hf₀'] at h
    rw [Subsingleton.elim v 0, Submodule.coe_sub, Pi.sub_apply, sub_apply,
      SmoothForm.ofFunction_const_apply_zero]
    exact (eq_add_of_sub_eq h).trans (by abel)

/-- The **horizontal primitive** of a tensorial one-form `b` with `d_A b = 0` is
the unique function `f : X → 𝔤` on the universal cover with `df = s^* b` which vanishes at the
constant path, where `s` is the horizontal lift of the universal cover based at `x₀`. -/
def horizontalPrimitive : LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ]
    SmoothForm IB (UniversalCover b₀) EG 0 where
  toFun b := (existsUnique_primitive hβ hA hp x₀ hx₀ b).choose
  map_add' b b' := by
    have h := (existsUnique_primitive hβ hA hp x₀ hx₀ b).choose_spec.1
    have h' := (existsUnique_primitive hβ hA hp x₀ hx₀ b').choose_spec.1
    refine ((existsUnique_primitive hβ hA hp x₀ hx₀ (b + b')).choose_spec.2 _ ⟨?_, ?_⟩).symm
    · rw [map_add, h.1, h'.1, Submodule.coe_add, Submodule.coe_add, map_add]
    · rw [Submodule.coe_add, Pi.add_apply, add_apply, h.2, h'.2, add_zero]
  map_smul' c b := by
    have h := (existsUnique_primitive hβ hA hp x₀ hx₀ b).choose_spec.1
    refine ((existsUnique_primitive hβ hA hp x₀ hx₀ (c • b)).choose_spec.2 _ ⟨?_, ?_⟩).symm
    · rw [map_smul, h.1, Submodule.coe_smul, Submodule.coe_smul, map_smul, RingHom.id_apply]
    · rw [Submodule.coe_smul, Pi.smul_apply, smul_apply, h.2, smul_zero]

/-- The differential of the horizontal primitive of `b` is the pullback of `b` along the horizontal
lift. -/
theorem mextDerivₗ_horizontalPrimitive (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    mextDerivₗ IB 0 (horizontalPrimitive hβ hA hp x₀ hx₀ b) =
      SmoothForm.mpullback (universalCoverLift hp x₀ hx₀)
        (hp.contMDiff_universalCoverLift x₀ hx₀)
          ((b : adTensorialForms G P IB IG 1) :
            SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :=
  (existsUnique_primitive hβ hA hp x₀ hx₀ b).choose_spec.1.1

/-- The horizontal primitive vanishes at the constant path. Not `@[simp]`: `simp` rewrites the
left-hand side first, both the constant path (`TauCeti.UniversalCover.basepointLift_coe`) and the
empty tuple `0` (`Matrix.zero_empty`). -/
theorem horizontalPrimitive_basepointLift (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    (horizontalPrimitive hβ hA hp x₀ hx₀ b).val (basepointLift b₀) 0 = 0 :=
  (existsUnique_primitive hβ hA hp x₀ hx₀ b).choose_spec.1.2

/-- The values of the horizontal primitive of `b` are the increments from the constant path of any
primitive of the pullback of `b` along the horizontal lift. -/
theorem horizontalPrimitive_apply_eq_sub {b : LinearMap.ker (adCovariantExtDeriv hβ hA)}
    {f : SmoothForm IB (UniversalCover b₀) EG 0}
    (hf : mextDerivₗ IB 0 f = SmoothForm.mpullback (universalCoverLift hp x₀ hx₀)
      (hp.contMDiff_universalCoverLift x₀ hx₀) ((b : adTensorialForms G P IB IG 1) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)) (e : UniversalCover b₀) :
    (horizontalPrimitive hβ hA hp x₀ hx₀ b).val e 0 =
      f.val e 0 - f.val (basepointLift b₀) 0 := by
  have h := SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq
    (hf.trans (mextDerivₗ_horizontalPrimitive hβ hA hp x₀ hx₀ b).symm) e (basepointLift b₀)
  rw [horizontalPrimitive_basepointLift, sub_zero] at h
  rw [← h, sub_sub_cancel]

end Primitive

variable [T2Space B]
  (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj (A := A)) Gᵐᵒᵖ) {b₀ : B}
  (x₀ : ManifoldTotalSpace G P) (hx₀ : ManifoldTotalSpace.proj G P x₀ = b₀)

/-- **Equivariance of the horizontal primitive**: `f (γ • e) = Ad(ρ γ) f(e) + f (γ • e₀)`, where
`ρ` is the holonomy representation based at `x₀` and `e₀` is the constant path. -/
theorem horizontalPrimitive_smul (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (γ : FundamentalGroup B b₀) (e : UniversalCover b₀) :
    (horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b).val (γ • e) 0 =
      HAdd.hAdd (α := EG) (β := EG)
        (Lie.adjointContinuousLinearMap (I := IG) (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ)
          ((horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b).val e 0))
        ((horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b).val
          (γ • (basepointLift b₀ : UniversalCover b₀)) 0) := by
  set f := horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b
  -- The coefficient map is read as a linear map of the model space `EG`.
  let L : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG)
    (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ)
  -- `γ^* f - Ad(ρ γ) ∘ f` is constant, because `γ^* s^* b = Ad(ρ γ) ∘ s^* b`.
  have hd : mextDerivₗ IB 0 (SmoothForm.mpullback (γ • · : UniversalCover b₀ → _)
      (contMDiff_const_smul γ) f) = mextDerivₗ IB 0 (SmoothForm.mapCoeff L f) := by
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_mapCoeff,
      mextDerivₗ_horizontalPrimitive]
    exact (mem_adTensorialForms.1 b.val.property).mpullback_smul_mpullback
      (hp.isCoveringMap.contMDiff_universalCoverLift x₀ hx₀) (universalCoverLift_smul hp x₀ hx₀ γ)
  have h := SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq hd e (basepointLift b₀)
  simp only [SmoothForm.mpullback_apply_zero, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply] at h
  rw [show f.val (basepointLift b₀) 0 = 0 from horizontalPrimitive_basepointLift .., map_zero L,
    sub_zero] at h
  exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)

/-! ### The period cocycle -/

/-- The **period cocycle** of a tensorial one-form `b` with `d_A b = 0` is
the one-cocycle `γ ↦ f (γ • e₀)` of the fundamental group with values in `𝔤_(Ad ρ)`, where `f` is
the horizontal primitive of `b` and `e₀` is the constant path. -/
def periodCocycle : LinearMap.ker (adCovariantExtDeriv hβ hA) →ₗ[ℝ]
    groupCohomology.cocycles₁ (adHolonomyRep hp x₀ hx₀) where
  toFun b := ⟨fun γ ↦ (horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b).val
      (γ • (basepointLift b₀ : UniversalCover b₀)) 0,
    (groupCohomology.mem_cocycles₁_iff _).2 fun γ δ ↦ by
      rw [mul_smul]
      refine (horizontalPrimitive_smul hβ hA hp x₀ hx₀ b γ _).trans ?_
      exact congrArg (· + _) (adHolonomyRep_ρ_apply hp x₀ hx₀ γ _).symm⟩
  map_add' b b' := groupCohomology.cocycles₁_ext fun γ ↦ by
    simp only [map_add, Submodule.coe_add, Pi.add_apply, add_apply]
    -- Cocycles are coerced to functions by `Subtype.val`, which commutes with addition by
    -- definition; Mathlib states this only for subtraction (`cocycles₁.coe_sub`).
    rfl
  map_smul' c b := groupCohomology.cocycles₁_ext fun γ ↦ by
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_apply, RingHom.id_apply]
    -- Cocycles are coerced to functions by `Subtype.val`, which commutes with scalar
    -- multiplication by definition.
    rfl

/-- The period cocycle is the value of the horizontal primitive on the orbit of the constant
path. -/
theorem periodCocycle_apply (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (γ : FundamentalGroup B b₀) :
    periodCocycle hβ hA hp x₀ hx₀ b γ = (horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b).val
      (γ • (basepointLift b₀ : UniversalCover b₀)) 0 :=
  (rfl)

/-- **The period cocycle on loops**: on the class of a `C¹` loop `c` with holonomy `h` based at
`x₀`, the period cocycle of `b` takes the value `-Ad(h) v`, where `v` is the horizontal period of
`b` along `c`, the line integral of `b` along the horizontal lift of `c` through `x₀`. -/
theorem periodCocycle_ofCurve (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) {c : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB 1 c) {s t : ℝ} (hs : c s = b₀) (ht : c t = b₀) :
    periodCocycle hβ hA hp x₀ hx₀ b (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
        (horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) c s t
          x₀ : EG)) := by
  obtain ⟨C, hC, rfl, hCs, hCt⟩ := UniversalCover.exists_contMDiff_lift_ofCurve hc hs ht
  set γ := FundamentalGroup.ofCurve hc.continuous hs ht
  set f := horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b
  have hsm := hp.isCoveringMap.contMDiff_universalCoverLift x₀ hx₀
  -- The horizontal period is the increment of the primitive along the lift `C` of the loop.
  have hper : horizontalPeriod A (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
      (UniversalCover.proj ∘ C) s t x₀ =
        f.val (γ⁻¹ • (basepointLift b₀ : UniversalCover b₀)) 0 := by
    have hlift := hp.isCoveringMap.universalCoverLift_comp_eq_horizontalLift x₀ hx₀
      hA (hC.mdifferentiable (by simp)) s
    rw [hCs, universalCoverLift_basepointLift] at hlift
    have hpb : TauCeti.mpullback IB (IB.prod IG) (universalCoverLift hp.isCoveringMap x₀ hx₀)
        (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val =
        mextDeriv (RoughForm.ofFunction IB fun x ↦ f.val x 0) := by
      rw [← SmoothForm.coe_mpullback _ hsm,
        ← mextDerivₗ_horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b,
        mextDerivₗ_apply, ← RoughForm.eq_ofFunction]
    rw [horizontalPeriod_def, ← hlift,
      pathIntegral_comp_eq_sub_of_mpullback_eq (hsm.mdifferentiable (by simp))
        (f.contMDiff_apply_zero.of_le (by simp)) hpb hC, hCt, hCs,
      horizontalPrimitive_basepointLift, sub_zero]
  -- The equivariance of the primitive at `γ⁻¹ • e₀` reads `0 = Ad(ρ γ) f(γ⁻¹ • e₀) + f(γ • e₀)`.
  have h := horizontalPrimitive_smul hβ hA hp x₀ hx₀ b γ
    (γ⁻¹ • (basepointLift b₀ : UniversalCover b₀))
  rw [smul_inv_smul, horizontalPrimitive_basepointLift, ← hper,
    WithHorizontalLeafTopology.holonomy_ofCurve hA hp hx₀
      (hc.mdifferentiable one_ne_zero) hs ht] at h
  exact (periodCocycle_apply ..).trans (eq_neg_of_add_eq_zero_right (α := EG) h.symm)

/-- **The period cocycle of a covariant derivative is a coboundary**: for a section `ξ` of the
adjoint bundle, the period cocycle of `d_A ξ` is `γ ↦ Ad(ρ γ) ξ(x₀) - ξ(x₀)`. -/
@[simp]
theorem coe_periodCocycle_adCovariantDeriv (ξ : adTensorialForms G P IB IG 0) :
    ⇑(periodCocycle hβ hA hp x₀ hx₀ ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_adCovariantExtDeriv hβ hA
          (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero
            (gaugeCurvature_eq_zero_of_continuous_proj hβ hA hp.continuous)) ξ⟩) =
      (groupCohomology.d₀₁ (adHolonomyRep hp x₀ hx₀)).hom (evalAdTensorialForms IB IG x₀ ξ) := by
  funext γ
  -- The pullback of `ξ` along the horizontal lift is a primitive of the pullback of `d_A ξ`.
  have h := horizontalPrimitive_apply_eq_sub hβ hA hp.isCoveringMap x₀ hx₀
    (b := ⟨adCovariantDeriv hβ hA ξ,
      adCovariantDeriv_mem_ker_of_continuous_proj hβ hA hp.continuous ξ⟩)
    (f := pull hp.isCoveringMap x₀ hx₀ 0 ξ.val)
    (by rw [coe_adCovariantDeriv, pull_gaugeCovariantDeriv])
      (γ • (basepointLift b₀ : UniversalCover b₀))
  rw [SmoothForm.mpullback_apply_zero, SmoothForm.mpullback_apply_zero,
    universalCoverLift_smul hp x₀ hx₀, universalCoverLift_basepointLift,
    (mem_adTensorialForms.1 ξ.property).apply_op_smul_zero, inv_inv] at h
  rw [← evalAdTensorialForms_apply] at h
  exact (periodCocycle_apply ..).trans (h.trans (d₀₁_adHolonomyRep_apply hp x₀ hx₀ _ γ).symm)

variable [PathConnectedSpace B]

/-- A tensorial one-form `b` with `d_A b = 0` whose horizontal primitive is equivariant,
`f (γ • e) = Ad(ρ γ) f(e)`, is the covariant derivative of a section of the adjoint bundle which
vanishes at `x₀`: the section whose pullback along the horizontal lift is `f`. -/
private theorem exists_adCovariantDeriv_eq (b : LinearMap.ker (adCovariantExtDeriv hβ hA))
    (hb : periodCocycle hβ hA hp x₀ hx₀ b = 0) :
    ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv hβ hA ξ = b := by
  have hs := hp.isCoveringMap.contMDiff_universalCoverLift x₀ hx₀
  have hsp := proj_universalCoverLift hp.isCoveringMap x₀ hx₀
  set f := horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b
  have hf (γ : FundamentalGroup B b₀) : f.val (γ • (basepointLift b₀ : UniversalCover b₀)) 0 = 0 :=
    (periodCocycle_apply hβ hA hp x₀ hx₀ b γ).symm.trans (DFunLike.congr_fun hb γ)
  obtain ⟨ξ, hξ, hξf⟩ := exists_isAdTensorialForm_mpullback_eq hs hsp
    (universalCoverLift_smul hp x₀ hx₀) (α := f) fun γ ↦ SmoothBundleForm.ext fun e v ↦ by
      rw [Subsingleton.elim v 0, SmoothForm.mpullback_apply_zero,
        horizontalPrimitive_smul hβ hA hp, hf γ]
      exact (add_zero (M := EG) _).trans (DFunLike.congr_fun (SmoothForm.mapCoeff_val_apply
        (F := EG) (G := EG) (Lie.adjointContinuousLinearMap (I := IG) _) f e) 0).symm
  refine ⟨⟨ξ, mem_adTensorialForms.2 hξ⟩, ?_, Subtype.ext ?_⟩
  · rw [evalAdTensorialForms_apply, ← universalCoverLift_basepointLift hp.isCoveringMap x₀ hx₀,
      ← SmoothForm.mpullback_apply_zero _ hs, hξf]
    exact horizontalPrimitive_basepointLift hβ hA hp.isCoveringMap x₀ hx₀ b
  · rw [coe_adCovariantDeriv]
    refine (hA.isAdTensorialForm_gaugeCovariantDeriv hβ hξ).eq_of_mpullback_eq
      (mem_adTensorialForms.1 b.val.property) hs hsp ?_
    refine (pull_gaugeCovariantDeriv hp.isCoveringMap x₀ hx₀ ξ).trans ?_
    rw [← mextDerivₗ_horizontalPrimitive hβ hA hp.isCoveringMap x₀ hx₀ b]
    exact congrArg _ hξf

/-- **The period cocycle of `b` vanishes exactly when `b` is based exact**: `b = d_A ξ` for a
section `ξ` of the adjoint bundle with `ξ(x₀) = 0`. -/
theorem periodCocycle_eq_zero_iff (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    periodCocycle hβ hA hp x₀ hx₀ b = 0 ↔
      ∃ ξ, evalAdTensorialForms IB IG x₀ ξ = 0 ∧ adCovariantDeriv hβ hA ξ = b := by
  refine ⟨exists_adCovariantDeriv_eq hβ hA hp x₀ hx₀ b, fun ⟨ξ, hξ, hξb⟩ ↦ ?_⟩
  obtain rfl : b = ⟨adCovariantDeriv hβ hA ξ,
    adCovariantDeriv_mem_ker_of_continuous_proj hβ hA hp.continuous ξ⟩ :=
      Subtype.ext hξb.symm
  refine groupCohomology.cocycles₁_ext fun γ ↦ ?_
  rw [coe_periodCocycle_adCovariantDeriv hβ hA, hξ]
  exact congrFun (map_zero (groupCohomology.d₀₁ (adHolonomyRep hp x₀ hx₀)).hom) γ

/-- **The period cocycle of `b` is a coboundary exactly when `b` is exact**: `b = d_A ξ` for a
section `ξ` of the adjoint bundle. -/
theorem coe_periodCocycle_mem_coboundaries₁_iff
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    ⇑(periodCocycle hβ hA hp x₀ hx₀ b) ∈
        groupCohomology.coboundaries₁ (adHolonomyRep hp x₀ hx₀) ↔
      ∃ ξ, adCovariantDeriv hβ hA ξ = b := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨ξ, hξb⟩ ↦ ?_⟩
  · -- Subtract `d_A ξ` for a section `ξ` with `ξ(x₀) = v`.
    obtain ⟨ξ, hξ⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
    obtain ⟨ξ', -, hξ'⟩ := (periodCocycle_eq_zero_iff hβ hA hp x₀ hx₀
      (b - ⟨adCovariantDeriv hβ hA ξ,
        adCovariantDeriv_mem_ker_of_continuous_proj hβ hA hp.continuous ξ⟩)).1
        (by
          rw [map_sub, sub_eq_zero]
          refine DFunLike.coe_injective ?_
          rw [coe_periodCocycle_adCovariantDeriv hβ hA, hξ]
          exact hv.symm)
    exact ⟨ξ' + ξ, by rw [map_add, hξ', Submodule.coe_sub, sub_add_cancel]⟩
  · obtain rfl : b = ⟨adCovariantDeriv hβ hA ξ,
      adCovariantDeriv_mem_ker_of_continuous_proj hβ hA hp.continuous ξ⟩ :=
      Subtype.ext hξb.symm
    exact ⟨_, (coe_periodCocycle_adCovariantDeriv hβ hA hp x₀ hx₀ ξ).symm⟩

/-- The submodule quotiented out by the framed deformation space is the kernel of the period
cocycle. -/
private theorem comap_map_eq_ker_periodCocycle :
    ((LinearMap.ker (evalAdTensorialForms IB IG x₀)).map (adCovariantDeriv hβ hA)).comap
        (LinearMap.ker (adCovariantExtDeriv hβ hA)).subtype =
      LinearMap.ker (periodCocycle hβ hA hp x₀ hx₀) := by
  ext b
  rw [LinearMap.mem_ker, periodCocycle_eq_zero_iff hβ hA, Submodule.mem_comap,
    Submodule.mem_map]
  simp only [LinearMap.mem_ker, Submodule.subtype_apply]

/-- The **period cocycle map** `T_fr → Z¹(π₁(B, b₀); 𝔤_(Ad ρ))` induced by the period cocycle on
the framed deformation space. It is injective
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceToCocycles₁_injective`), and
bijective over a σ-compact base
(`TauCeti.PrincipalBundle.IsConnectionForm.adFramedDeformationSpaceEquivCocycles₁`). -/
def adFramedDeformationSpaceToCocycles₁ :
    adFramedDeformationSpace hβ hA x₀ →ₗ[ℝ]
      groupCohomology.cocycles₁ (adHolonomyRep hp x₀ hx₀) :=
  Submodule.liftQ _ (periodCocycle hβ hA hp x₀ hx₀)
    (comap_map_eq_ker_periodCocycle hβ hA hp x₀ hx₀).le

/-- The cocycle of the class of a form `b` is the period cocycle of `b`. -/
@[simp]
theorem adFramedDeformationSpaceToCocycles₁_mk
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adFramedDeformationSpaceToCocycles₁ hβ hA hp x₀ hx₀
        (adFramedDeformationSpace.mk hβ hA x₀ b) = periodCocycle hβ hA hp x₀ hx₀ b := by
  rw [adFramedDeformationSpaceToCocycles₁, adFramedDeformationSpace.mk_apply,
    Submodule.liftQ_apply]

/-- **The period cocycle map is injective**: a class in the framed deformation space is determined
by its period cocycle. -/
theorem adFramedDeformationSpaceToCocycles₁_injective :
    Injective (adFramedDeformationSpaceToCocycles₁ hβ hA hp x₀ hx₀) :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _
    (comap_map_eq_ker_periodCocycle hβ hA hp x₀ hx₀).ge)

variable [SigmaCompactSpace B]

omit [PrincipalBundle G P] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] in
/-- Every one-cocycle `c` with values in `𝔤_(Ad ρ)` has a smooth equivariant primitive: a
zero-form `f` on the universal cover with `f (γ • e) = Ad(ρ γ) f(e) + c γ`. -/
private theorem exists_smoothForm_smul_eq
    (c : groupCohomology.cocycles₁ (adHolonomyRep hp x₀ hx₀)) :
    ∃ f : SmoothForm IB (UniversalCover b₀) EG 0, ∀ γ e, f.val (γ • e) 0 =
      HAdd.hAdd (α := EG) (β := EG) (Lie.adjointContinuousLinearMap (I := IG)
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ) (f.val e 0)) (c γ) := by
  obtain ⟨f, hf, hfγ⟩ := UniversalCover.exists_contMDiff_smul_eq_apply (I := IB) (x₀ := b₀)
    (F := EG) (Representation.affineHom (V := EG) (adHolonomyRep hp x₀ hx₀).ρ c
      ((groupCohomology.mem_cocycles₁_iff _).1 c.property))
  let f' : C^∞⟮IB, UniversalCover b₀; 𝓘(ℝ, EG), EG⟯ := ⟨f, hf⟩
  refine ⟨SmoothForm.ofFunction f', fun γ e ↦ ?_⟩
  rw [congrFun (SmoothForm.ofFunction_apply_zero f') _,
    congrFun (SmoothForm.ofFunction_apply_zero f') _]
  exact (hfγ γ e).trans <| (Representation.affineHom_apply ..).trans <|
    congrArg (HAdd.hAdd (α := EG) (β := EG) · (c γ)) (adHolonomyRep_ρ_apply hp x₀ hx₀ γ (f e))

/-- **Every cocycle is a period cocycle**, over a connected σ-compact Hausdorff base. -/
theorem periodCocycle_surjective : Surjective (periodCocycle hβ hA hp x₀ hx₀) := by
  intro c
  have hs := hp.isCoveringMap.contMDiff_universalCoverLift x₀ hx₀
  have hsp := proj_universalCoverLift hp.isCoveringMap x₀ hx₀
  obtain ⟨f, hf⟩ := exists_smoothForm_smul_eq hp x₀ hx₀ c
  -- The differential of `f` satisfies `γ^* df = Ad(ρ γ) ∘ df`, so it descends to a tensorial `b`.
  obtain ⟨b, hb, hbf⟩ := exists_isAdTensorialForm_mpullback_eq hs hsp
    (universalCoverLift_smul hp x₀ hx₀) (α := mextDerivₗ IB 0 f) fun γ ↦ by
      let L : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG)
        (WithHorizontalLeafTopology.holonomy hp x₀ hx₀ γ)
      -- The value `c γ` is read as a vector of the model space `EG`.
      let v₀ : EG := c γ
      have h : SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) f =
          SmoothForm.mapCoeff L f + SmoothForm.ofFunction (ContMDiffMap.const v₀) :=
        SmoothBundleForm.ext fun e v ↦ by
          rw [Subsingleton.elim v 0, SmoothForm.mpullback_apply_zero, Submodule.coe_add,
            Pi.add_apply, add_apply, SmoothForm.ofFunction_const_apply_zero,
            SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
          exact hf γ e
      rw [← SmoothForm.mextDerivₗ_mpullback, h, map_add, mextDerivₗ_ofFunction_const,
        add_zero, SmoothForm.mextDerivₗ_mapCoeff]
  have hb' : (⟨b, mem_adTensorialForms.2 hb⟩ : adTensorialForms G P IB IG 1) ∈
      LinearMap.ker (adCovariantExtDeriv hβ hA) := by
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    rw [coe_adCovariantExtDeriv]
    refine (hA.isAdTensorialForm_gaugeCovariantExtDeriv hβ hb).eq_of_mpullback_eq
      (mem_adTensorialForms.1 (Submodule.zero_mem _)) hs hsp ?_
    refine (pull_gaugeCovariantExtDeriv hp.isCoveringMap x₀ hx₀ b).trans ?_
    rw [hbf, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply,
      Submodule.coe_zero, map_zero]
  -- The period cocycle of `b` differs from `c` by the coboundary of `v = f(e₀)`.
  obtain ⟨ξ, hξ⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀
    (f.val (basepointLift b₀) 0)
  refine ⟨⟨_, hb'⟩ - ⟨adCovariantDeriv hβ hA ξ,
    adCovariantDeriv_mem_ker_of_continuous_proj hβ hA hp.continuous ξ⟩, ?_⟩
  rw [map_sub, sub_eq_iff_eq_add]
  refine groupCohomology.cocycles₁_ext fun γ ↦ ?_
  have h₁ := (horizontalPrimitive_apply_eq_sub hβ hA hp.isCoveringMap x₀ hx₀
    (b := ⟨_, hb'⟩) hbf.symm
    (γ • (basepointLift b₀ : UniversalCover b₀))).trans (congrArg (· - _) (hf γ _))
  have h₂ := (congrFun (coe_periodCocycle_adCovariantDeriv hβ hA hp x₀ hx₀ ξ) γ).trans
    (d₀₁_adHolonomyRep_apply hp x₀ hx₀ _ γ)
  rw [hξ] at h₂
  refine (periodCocycle_apply ..).trans (h₁.trans ?_)
  refine Eq.trans ?_ (congrArg (HAdd.hAdd (α := EG) (β := EG) (c γ)) h₂.symm)
  exact (add_sub_right_comm (α := EG) _ _ _).trans (add_comm (G := EG) _ _)

/-! ### The comparison isomorphisms -/

/-- **The framed deformation space is the space of group cocycles.** For a flat connection `A` over
a connected σ-compact Hausdorff base, with holonomy representation `ρ` based at `x₀`, the period
cocycle induces an isomorphism from the framed deformation space of `A` at `x₀` onto
`Z¹(π₁(B, b₀); 𝔤_(Ad ρ))`. -/
def adFramedDeformationSpaceEquivCocycles₁ :
    adFramedDeformationSpace hβ hA x₀ ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (adHolonomyRep hp x₀ hx₀) :=
  LinearEquiv.ofBijective (adFramedDeformationSpaceToCocycles₁ hβ hA hp x₀ hx₀)
    ⟨adFramedDeformationSpaceToCocycles₁_injective hβ hA hp x₀ hx₀, fun c ↦
      let ⟨b, hb⟩ := periodCocycle_surjective hβ hA hp x₀ hx₀ c
      ⟨_, (adFramedDeformationSpaceToCocycles₁_mk hβ hA hp x₀ hx₀ b).trans hb⟩⟩

/-- The cocycle of the class of a form `b` is the period cocycle of `b`. -/
@[simp]
theorem adFramedDeformationSpaceEquivCocycles₁_mk
    (b : LinearMap.ker (adCovariantExtDeriv hβ hA)) :
    adFramedDeformationSpaceEquivCocycles₁ hβ hA hp x₀ hx₀
        (adFramedDeformationSpace.mk hβ hA x₀ b) = periodCocycle hβ hA hp x₀ hx₀ b := by
  rw [adFramedDeformationSpaceEquivCocycles₁]
  exact (LinearEquiv.ofBijective_apply _ _).trans
    (adFramedDeformationSpaceToCocycles₁_mk hβ hA hp x₀ hx₀ b)

/-- **The cocycle of a class on loops**: on the class of a `C²` loop `c` with holonomy `h` based at
`x₀`, the cocycle of a class `x` of the framed deformation space takes the value `-Ad(h) v`, where
`v` is the period of `x` along `c`
(`TauCeti.PrincipalBundle.adFramedDeformationSpace.horizontalPeriod`). -/
theorem adFramedDeformationSpaceEquivCocycles₁_ofCurve
    (x : adFramedDeformationSpace hβ hA x₀) {c : ℝ → B} (hc : ContMDiff 𝓘(ℝ, ℝ) IB 2 c) {s t : ℝ}
    (hs : c s = b₀) (ht : c t = b₀) :
    adFramedDeformationSpaceEquivCocycles₁ hβ hA hp x₀ hx₀ x
        (FundamentalGroup.ofCurve hc.continuous hs ht) =
      Neg.neg (α := EG) (Lie.adjointContinuousLinearMap (I := IG) (holonomy A c s t x₀)
        (adFramedDeformationSpace.horizontalPeriod hβ hA x₀ hc (ht.trans hs.symm) x)) := by
  obtain ⟨b, rfl⟩ := adFramedDeformationSpace.mk_surjective hβ hA x₀ x
  rw [adFramedDeformationSpaceEquivCocycles₁_mk, adFramedDeformationSpace.horizontalPeriod_mk,
    periodCocycle_ofCurve (hc := hc.of_le (by norm_num))]

/-- **The coboundaries correspond**: the coboundary `𝔤 → T_fr` of the framed deformation space
corresponds to the coboundary `v ↦ (γ ↦ Ad(ρ γ) v - v)` of group cohomology. -/
theorem coe_adFramedDeformationSpaceEquivCocycles₁_coboundary (v : EG) :
    ⇑(adFramedDeformationSpaceEquivCocycles₁ hβ hA hp x₀ hx₀
        (adFramedDeformationSpace.coboundary hβ hA x₀
          (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero
            (gaugeCurvature_eq_zero_of_continuous_proj hβ hA hp.continuous)) v)) =
      (groupCohomology.d₀₁ (adHolonomyRep hp x₀ hx₀)).hom v := by
  obtain ⟨ξ, rfl⟩ := evalAdTensorialForms_surjective (IB := IB) (IG := IG) x₀ v
  rw [← coe_periodCocycle_adCovariantDeriv hβ hA, evalAdTensorialForms_apply,
    adFramedDeformationSpace.coboundary_eval, adFramedDeformationSpaceEquivCocycles₁_mk]

end IsConnectionForm

end PrincipalBundle

end TauCeti
