/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Holonomy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Holonomy
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.Lie.Algebra

/-!
# Lie groups acting through the stabilizer of a connection

Let `P → B` be a smooth principal `G`-bundle over a connected base, `A` a connection form on `P`
and `x₀` a point of `P`. The stabilizer `Z_A` of `A` in the gauge group is isomorphic to the
centralizer in `G` of the holonomy of `A` at `x₀`, by evaluation at `x₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerEquivCentralizer`). So it is a Lie group.
To use this without choosing charts on `Z_A`, this file considers a Lie group `K` with a
homomorphism `j : K → Z_A` for which the map `k ↦ j(k)(x₀)` to `G` is smooth. Only the statement
about the exponential map uses this smoothness.

The derivative of `j` at the identity is a linear map from the Lie algebra `𝔨` of `K` to the space
`H⁰_A(ad P)` of parallel sections of the adjoint bundle: it sends `ξ` to the parallel section
`ξ_P` whose value at `x₀` is the derivative of `k ↦ j(k)(x₀)` in the direction `ξ`. It satisfies
`j(exp ξ) = exp(ξ_P)`, as gauge functions on `P`, if `K` is finite-dimensional. If `K` is the
centralizer of the holonomy, a closed subgroup of `G`, and `j` is the inverse of the isomorphism
given by evaluation at `x₀`, then `ξ ↦ ξ_P` is a bijection of `𝔨` with `H⁰_A(ad P)`.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap`: the map `ξ ↦ ξ_P`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.coe_apply_mulInvariantExp`: `j(exp ξ) = exp(ξ_P)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap_adjointContinuousLinearMap`: the
  map `ξ ↦ ξ_P` is equivariant.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap_injective_iff`: the map
  `ξ ↦ ξ_P` is injective exactly when the derivative of `k ↦ j(k)(x₀)` is.
* `TauCeti.PrincipalBundle.IsConnectionForm.gaugeStabilizerLieMap_centralizer_bijective`: for the
  centralizer of the holonomy, acting through the inverse of the evaluation isomorphism, `ξ ↦ ξ_P`
  is a bijection onto the parallel sections.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the stabilizer of a
  connection and its Lie algebra `H⁰_A(ad P)`).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  [IG.Boundaryless]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

namespace IsConnectionForm

variable [PreconnectedSpace B] [IB.Boundaryless] [FiniteDimensional ℝ EB]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hA : IsConnectionForm A)
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  (j : K →* gaugeStabilizer A) (x₀ : ManifoldTotalSpace G P)

omit [IG.Boundaryless] in
include hA in
private theorem groupLieAlgebraMap_mem_holonomyInvariants (ξ : GroupLieAlgebra IK K) :
    ((evalGaugeStabilizer A x₀).comp j).groupLieAlgebraMap IK IG ξ ∈ holonomyInvariants A x₀ := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  -- Every holonomy commutes with the values at `x₀` of the stabilizer.
  refine mem_holonomyInvariants.2 fun g hg ↦
    MonoidHom.adjointContinuousLinearMap_groupLieAlgebraMap_of_commute _ (fun k ↦ ?_) ξ
  have hk : (evalGaugeStabilizer A x₀).comp j k ∈ Subgroup.centralizer (holonomySet A x₀) :=
    hA.range_evalGaugeStabilizer x₀ ▸ ⟨j k, rfl⟩
  exact Subgroup.mem_centralizer_iff.1 hk g hg

/-- **The derivative of a homomorphism to the stabilizer of a connection.** Let `K` be a Lie group
and `j` a homomorphism from `K` to the stabilizer of the connection form `A`. This is the linear map
from the Lie algebra of `K` to the parallel sections of the adjoint bundle which sends `ξ` to the
section whose value at `x₀` is the derivative of `k ↦ j(k)(x₀)` at the identity in the direction
`ξ`. As for `mfderiv`, it is zero if `k ↦ j(k)(x₀)` is not differentiable there. -/
def gaugeStabilizerLieMap : GroupLieAlgebra IK K →ₗ[ℝ] LinearMap.ker (adCovariantDeriv hβ hA) :=
  (hA.kerAdCovariantDerivEquivHolonomyInvariants hβ x₀).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _
      (((evalGaugeStabilizer A x₀).comp j).groupLieAlgebraMap IK IG).toLinearMap
      (groupLieAlgebraMap_mem_holonomyInvariants hA j x₀)

/-- The value at `x₀` of the parallel section of `ξ` is the derivative of `k ↦ j(k)(x₀)`. -/
theorem evalKerAdCovariantDeriv_gaugeStabilizerLieMap (ξ : GroupLieAlgebra IK K) :
    evalKerAdCovariantDeriv hβ hA x₀ (hA.gaugeStabilizerLieMap hβ j x₀ ξ) =
      ((evalGaugeStabilizer A x₀).comp j).groupLieAlgebraMap IK IG ξ := by
  rw [← kerAdCovariantDerivEquivHolonomyInvariants_apply, gaugeStabilizerLieMap,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.codRestrict_apply, ContinuousLinearMap.coe_coe]

/-- The value at `x₀` of the parallel section of `ξ` is the derivative of `k ↦ j(k)(x₀)`. This is
the simp-normal form of `evalKerAdCovariantDeriv_gaugeStabilizerLieMap`, whose left side `simp`
rewrites by `TauCeti.PrincipalBundle.evalKerAdCovariantDeriv_apply` and `Matrix.zero_empty`. -/
@[simp]
theorem gaugeStabilizerLieMap_val_apply (ξ : GroupLieAlgebra IK K) :
    ((hA.gaugeStabilizerLieMap hβ j x₀ ξ : adTensorialForms G P IB IG 0) :
        SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x₀ ![] =
      ((evalGaugeStabilizer A x₀).comp j).groupLieAlgebraMap IK IG ξ := by
  rw [← Matrix.zero_empty, ← evalKerAdCovariantDeriv_apply,
    evalKerAdCovariantDeriv_gaugeStabilizerLieMap]

/-- The map `ξ ↦ ξ_P` is injective exactly when the derivative of `k ↦ j(k)(x₀)` at the identity
is. -/
theorem gaugeStabilizerLieMap_injective_iff :
    Injective (hA.gaugeStabilizerLieMap (IK := IK) hβ j x₀) ↔
      Injective (((evalGaugeStabilizer A x₀).comp j).groupLieAlgebraMap IK IG) := by
  rw [← (hA.evalKerAdCovariantDeriv_injective hβ x₀).of_comp_iff]
  exact iff_of_eq (congrArg Injective
    (funext (hA.evalKerAdCovariantDeriv_gaugeStabilizerLieMap hβ j x₀)))

/-- **The exponential map of a Lie group acting through the stabilizer**: `j(exp ξ)` is the gauge
function `exp(ξ_P)`, where `ξ_P` is the parallel section of `ξ`. -/
theorem coe_apply_mulInvariantExp [FiniteDimensional ℝ EK] [LieGroup IK ∞ K]
    {j : K →* gaugeStabilizer A} {x₀ : ManifoldTotalSpace G P}
    (hj : ContMDiff IK IG ∞ ((evalGaugeStabilizer A x₀).comp j)) (ξ : GroupLieAlgebra IK K) :
    haveI : T2Space G := IG.t2Space_of_lieGroup ∞
    haveI : T2Space K := IK.t2Space_of_lieGroup ∞
    (j (mulInvariantExp ξ) : gaugeGroup G P IB IG) =
      ⟨_, mulInvariantExp_mem_gaugeGroup
        (mem_adTensorialForms.1 (hA.gaugeStabilizerLieMap hβ j x₀ ξ).val.property)⟩ := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : T2Space K := IK.t2Space_of_lieGroup ∞
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  have : CompleteSpace EB := FiniteDimensional.completeSpace ℝ EB
  -- Both sides fix `A`, so it is enough to compare their values at `x₀`.
  refine hA.eq_of_mem_gaugeStabilizer_of_apply_eq (x₀ := x₀) (j _).property
    (hA.mulInvariantExp_mem_gaugeStabilizer hβ
      (LinearMap.mem_ker.1 (hA.gaugeStabilizerLieMap hβ j x₀ ξ).property)) ?_
  have h := MonoidHom.map_mulInvariantExp ((evalGaugeStabilizer A x₀).comp j) hj ξ
  rwa [MonoidHom.comp_apply, evalGaugeStabilizer_apply,
    ← hA.evalKerAdCovariantDeriv_gaugeStabilizerLieMap hβ j x₀, evalKerAdCovariantDeriv_apply] at h

/-- **The derivative of a homomorphism to the stabilizer is equivariant**: the parallel section of
`Ad_k ξ` is the transform of that of `ξ` by `j(k)`. -/
theorem gaugeStabilizerLieMap_adjointContinuousLinearMap [LieGroup IK ∞ K] (k : K)
    (ξ : GroupLieAlgebra IK K) :
    (hA.gaugeStabilizerLieMap hβ j x₀ (Lie.adjointContinuousLinearMap (I := IK) k ξ) :
        adTensorialForms G P IB IG 0) =
      gaugePullback (j k : gaugeGroup G P IB IG)⁻¹ (hA.gaugeStabilizerLieMap hβ j x₀ ξ) := by
  have h := gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer hβ hA
    (inv_mem (j k).property) (hA.gaugeStabilizerLieMap hβ j x₀ ξ).property
  refine congrArg Subtype.val (a₂ := ⟨_, h⟩) (hA.evalKerAdCovariantDeriv_injective hβ x₀ ?_)
  rw [evalKerAdCovariantDeriv_gaugeStabilizerLieMap,
    MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    ← hA.evalKerAdCovariantDeriv_gaugeStabilizerLieMap hβ j x₀, evalKerAdCovariantDeriv_apply,
    evalKerAdCovariantDeriv_apply, coe_gaugePullback,
    (mem_adTensorialForms.1
      (hA.gaugeStabilizerLieMap hβ j x₀ ξ).val.property).mpullback_gaugeMap_apply
        (contMDiff_of_mem_gaugeGroup (SetLike.coe_mem _))]
  simp only [MonoidHom.comp_apply, evalGaugeStabilizer_apply, InvMemClass.coe_inv, Pi.inv_apply,
    inv_inv]

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [IB.Boundaryless] [FiniteDimensional ℝ EB] in
/-- The isomorphism of the centralizer of the holonomy of `A` at `x₀`, as an embedded Lie subgroup
of `G`, with the stabilizer of `A` is smooth in the sense used in this file: its evaluation at `x₀`
is the inclusion of the centralizer in `G`. -/
theorem contMDiff_evalGaugeStabilizer_comp_gaugeStabilizerEquivCentralizer_symm
    [CompleteSpace EB] [CompleteSpace EG] [BoundarylessManifold IB B]
    (d : Lie.EmbeddedLieSubgroupData IG (Subgroup.centralizer (holonomySet A x₀)) EK) :
    letI := d.chartedSpace
    ContMDiff 𝓘(ℝ, EK) IG ∞ ((evalGaugeStabilizer A x₀).comp
      (hA.gaugeStabilizerEquivCentralizer x₀).symm.toMonoidHom) := by
  let _ := d.chartedSpace
  refine d.contMDiff_subtypeVal.congr fun k ↦ ?_
  rw [MonoidHom.comp_apply, evalGaugeStabilizer_apply]
  exact hA.gaugeStabilizerEquivCentralizer_symm_apply_apply x₀ k

/-- **The Lie algebra of the centralizer of the holonomy is the space of parallel sections.** For
the centralizer `K` of the holonomy of `A` at `x₀`, as an embedded Lie subgroup of `G`, and its
isomorphism with the stabilizer of `A`, the map `ξ ↦ ξ_P` from the Lie algebra of `K` to the
parallel sections of the adjoint bundle is bijective. -/
theorem gaugeStabilizerLieMap_centralizer_bijective
    (d : Lie.EmbeddedLieSubgroupData IG (Subgroup.centralizer (holonomySet A x₀)) EK) :
    letI := d.chartedSpace
    Bijective (hA.gaugeStabilizerLieMap (IK := 𝓘(ℝ, EK)) hβ
      (hA.gaugeStabilizerEquivCentralizer x₀).symm.toMonoidHom x₀) := by
  let _ := d.chartedSpace
  -- Evaluating the isomorphism with the stabilizer at `x₀` gives the inclusion of the centralizer.
  have he : (evalGaugeStabilizer A x₀).comp
      (hA.gaugeStabilizerEquivCentralizer x₀).symm.toMonoidHom =
        (Subgroup.centralizer (holonomySet A x₀)).subtype := by
    ext g
    simp
  refine ⟨(hA.gaugeStabilizerLieMap_injective_iff hβ _ x₀).2
    (he ▸ d.injective_groupLieAlgebraMap_subtype), fun ζ ↦ ?_⟩
  -- The value of `ζ` at `x₀` is a holonomy invariant, so it is tangent to the centralizer.
  obtain ⟨ξ, hξ⟩ := d.mem_range_groupLieAlgebraMap_subtype_iff.2
    (mem_holonomyInvariants_iff_forall_mulInvariantExp_smul_mem_centralizer.1
      (hA.evalKerAdCovariantDeriv_mem_holonomyInvariants hβ (x₀ := x₀) ζ))
  refine ⟨ξ, hA.evalKerAdCovariantDeriv_injective hβ x₀ ?_⟩
  rw [evalKerAdCovariantDeriv_gaugeStabilizerLieMap, ← hξ, he, ContinuousLinearMap.coe_coe]

end IsConnectionForm

end TauCeti.PrincipalBundle
