/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieGroup
public import TauCeti.Geometry.Symplectic.AtiyahBott.StabilizerMoment

/-!
# The moment map of a Lie group acting through the stabilizer of a connection

Let `P → Σ` be a principal `G`-bundle over a connected closed oriented surface, `κ` a symmetric
`Ad`-invariant bilinear form on the Lie algebra of `G`, and `Θ` a connection form on `P`. The moment
map of the stabilizer `Z_Θ` of `Θ` (`TauCeti.PrincipalBundle.stabilizerMoment`) sends a tensorial
one-form `η` to a functional on the space of parallel sections of `ad P`, the Lie algebra of `Z_Θ`.

Let `K` be a Lie group with a homomorphism `j : K → Z_Θ` whose evaluation at a point `x₀` of `P` is
smooth, such as the centralizer in `G` of the holonomy of `Θ` at `x₀`. Then `K` acts on the
connections `Θ + η`, and its moment map `μ` takes values in the dual of the Lie algebra `𝔨` of `K`:
it is the composition of the moment map of `Z_Θ` with the map `ξ ↦ ξ_P` from `𝔨` to the parallel
sections (`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap`). This file shows that
`μ` is equivariant for the coadjoint action of `K`, that it satisfies the moment map equation, and
that, if `K` is the centralizer of the holonomy, its zero level is that of the moment map of `Z_Θ`.

## Main definitions

* `TauCeti.PrincipalBundle.stabilizerMomentOfHom`: the moment map `μ` of `K`.

## Main results

* `TauCeti.PrincipalBundle.stabilizerMomentOfHom_smul`: `μ` is homogeneous of degree two.
* `TauCeti.PrincipalBundle.stabilizerMomentOfHom_gaugePullback`: `μ` is equivariant.
* `TauCeti.PrincipalBundle.hasDerivAt_stabilizerMomentOfHom_add_smul`: the moment map equation.
* `TauCeti.PrincipalBundle.stabilizerMomentOfHom_eq_zero_iff`,
  `TauCeti.PrincipalBundle.stabilizerMomentOfHom_centralizer_eq_zero_iff`: the zero level of `μ`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §9.
-/

public section

noncomputable section

open Bundle Function Manifold Module
open scoped ContDiff Manifold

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
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EG]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)
  [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [PreconnectedSpace B]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2)) (hκs : ∀ u v, κ u v = κ v u)
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  {j : K →* gaugeStabilizer Θ} {x₀ : ManifoldTotalSpace G P}
  (hj : ContMDiff IK IG ∞ ((evalGaugeStabilizer Θ x₀).comp j))

/-- The **moment map of a Lie group `K` acting through the stabilizer** of a connection form `Θ`
over a connected closed oriented surface, on the tensorial one-forms `η`: the functional
`ξ ↦ ∫_Σ κ(F_{Θ + η} - F_Θ, ξ_P)` on the Lie algebra of `K`, where `ξ_P` is the parallel section of
`ξ`. -/
def stabilizerMomentOfHom (η : adTensorialForms G P IB IG 1) :
    Module.Dual ℝ (GroupLieAlgebra IK K) :=
  stabilizerMoment hβ hΘ hκ o hκs η ∘ₗ hΘ.gaugeStabilizerLieMap hβ hj

/-- The component of the moment map of `K` at `ξ` is that of the moment map of the stabilizer at the
parallel section of `ξ`. -/
theorem stabilizerMomentOfHom_apply (η : adTensorialForms G P IB IG 1)
    (ξ : GroupLieAlgebra IK K) :
    stabilizerMomentOfHom hβ hΘ hκ o hκs hj η ξ =
      stabilizerMoment hβ hΘ hκ o hκs η (hΘ.gaugeStabilizerLieMap hβ hj ξ) :=
  (rfl)

/-- The moment map of `K` vanishes at the connection `Θ`. -/
@[simp]
theorem stabilizerMomentOfHom_zero : stabilizerMomentOfHom hβ hΘ hκ o hκs hj 0 = 0 := by
  ext ξ
  rw [stabilizerMomentOfHom_apply, stabilizerMoment_zero, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- The moment map of `K` is homogeneous of degree two. -/
@[simp]
theorem stabilizerMomentOfHom_smul (t : ℝ) (η : adTensorialForms G P IB IG 1) :
    stabilizerMomentOfHom hβ hΘ hκ o hκs hj (t • η) =
      t ^ 2 • stabilizerMomentOfHom hβ hΘ hκ o hκs hj η := by
  ext ξ
  rw [stabilizerMomentOfHom_apply, stabilizerMoment_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, stabilizerMomentOfHom_apply]

/-- **The moment map of `K` is equivariant** for the coadjoint action, where `k` acts on tensorial
one-forms by the pullback along the gauge transformation of `j(k)⁻¹`. -/
theorem stabilizerMomentOfHom_gaugePullback (k : K) (η : adTensorialForms G P IB IG 1) :
    stabilizerMomentOfHom hβ hΘ hκ o hκs hj (gaugePullback (j k : gaugeGroup G P IB IG)⁻¹ η) =
      Lie.coadjointRepresentation ℝ IK K k (stabilizerMomentOfHom hβ hΘ hκ o hκs hj η) := by
  ext ξ
  rw [Lie.coadjointRepresentation_apply, stabilizerMomentOfHom_apply, stabilizerMomentOfHom_apply,
    ← stabilizerMoment_gaugePullback_of_mem_gaugeStabilizer hβ hΘ hκ o hκs
      (inv_mem (j k).property) η]
  refine congrArg _ (Subtype.ext ?_)
  have h := hΘ.gaugeStabilizerLieMap_adjointContinuousLinearMap hβ hj k
    (Lie.adjointContinuousLinearMap (I := IK) k⁻¹ ξ)
  rwa [Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv] at h

/-- **The moment map equation** for `K`: at a tensorial one-form `η` and in the direction `b`, the
derivative of the component `⟨μ, ξ⟩` is `Ω(ξ_η, b)`, where `Ω` is the Atiyah–Bott form and
`ξ_η = -d_{Θ + η} ξ_P` is the infinitesimal action at `Θ + η` of the parallel section of `ξ`. -/
theorem hasDerivAt_stabilizerMomentOfHom_add_smul (η b : adTensorialForms G P IB IG 1)
    (ξ : GroupLieAlgebra IK K) :
    HasDerivAt (fun t : ℝ ↦ stabilizerMomentOfHom hβ hΘ hκ o hκs hj (η + t • b) ξ)
      (atiyahBottForm hκ o (-adCovariantDeriv hβ
        (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
          (hΘ.gaugeStabilizerLieMap hβ hj ξ)) b) 0 := by
  simpa only [stabilizerMomentOfHom_apply] using
    hasDerivAt_stabilizerMoment_add_smul hβ hΘ hκ o hκs η b (hΘ.gaugeStabilizerLieMap hβ hj ξ)

/-- If every parallel section of `ad P` comes from the Lie algebra of `K`, then the moment maps of
`K` and of the stabilizer have the same zero level. -/
theorem stabilizerMomentOfHom_eq_zero_iff (hsurj : Surjective (hΘ.gaugeStabilizerLieMap hβ hj))
    (η : adTensorialForms G P IB IG 1) :
    stabilizerMomentOfHom hβ hΘ hκ o hκs hj η = 0 ↔ stabilizerMoment hβ hΘ hκ o hκs η = 0 := by
  rw [stabilizerMomentOfHom, ← LinearMap.zero_comp (hΘ.gaugeStabilizerLieMap hβ hj),
    LinearMap.cancel_right hsurj]

/-- **The zero level for the centralizer of the holonomy.** Let `Θ` have central curvature, for
instance let it be flat, and let `κ` be nondegenerate. Let `K` be the centralizer of the holonomy of
`Θ` at `x₀`, as an embedded Lie subgroup of `G`
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), acting through its isomorphism with the
stabilizer of `Θ`. Then the moment map of `K` vanishes at `η` if and only if the residual curvature
`F_{Θ + η} - F_Θ` is `d_Θ b` for some tensorial one-form `b`. -/
theorem stabilizerMomentOfHom_centralizer_eq_zero_iff (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hF : ∀ x v z, β ((gaugeCurvature β Θ).val x v) z = 0)
    (d : Lie.EmbeddedLieSubgroupData IG (Subgroup.centralizer (holonomySet Θ x₀)) EK)
    (η : adTensorialForms G P IB IG 1) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    stabilizerMomentOfHom hβ hΘ hκ o hκs
        (hΘ.contMDiff_evalGaugeStabilizer_comp_gaugeStabilizerEquivCentralizer_symm d) η = 0 ↔
      ∃ b, adCovariantExtDeriv hβ hΘ b =
        adCurvature hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) -
          adCurvature hβ hΘ := by
  let _ := d.chartedSpace
  have := d.lieGroup
  rw [stabilizerMomentOfHom_eq_zero_iff hβ hΘ hκ o hκs _
    (hΘ.gaugeStabilizerLieMap_centralizer_bijective hβ d _).surjective,
    stabilizerMoment_eq_zero_iff hβ hΘ hκ o hκs hκ' hF]

end TauCeti.PrincipalBundle
