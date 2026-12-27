/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic

import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Geometry.Lie.Adjoint.Normalizer
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.CartanChart
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical

/-!
# The isotropy algebra at a principal point of a Hamiltonian space

Let a Lie group `G` act smoothly and properly on a manifold `M` with a two-form `σ`, with
equivariant momentum map `μ : M → 𝔤*`. Let `x` be a principal point of `M`, a point near which the
orbit type is constant (`TauCeti.MulAction.principalPoints`), at which `σ` is nondegenerate, and let
`ν = μ x`. The isotropy algebra `𝔤_x` lies in the Lie algebra `𝔤_ν` of the coadjoint stabilizer
`G_ν`. This file shows that it is an ideal of `𝔤_ν`, stable under `G_ν` if that group is
connected.

* The stabilizer `G_x` acts trivially on `𝔤_ν ⧸ 𝔤_x`: for `k ∈ G_x` and `ζ ∈ 𝔤_ν`, the element
  `Ad_k ζ - ζ` lies in `𝔤_x`
  (`adjointContinuousLinearMap_sub_mem_isotropy_of_mem_principalPoints`). By equivariance,
  `dμ_x(v)` takes the value `dμ_x(d(k⁻¹ •) v)(ζ)` at `Ad_k ζ`. At a principal point `d(k⁻¹ •) v - v`
  is tangent to the orbit of `x` (`ProperSMul.exists_mem_orbitTangent_mfderiv_smul_eq_add`), and
  `dμ_x(ξ_M(x))(ζ) = ν ⁅ζ, ξ⁆ = 0`. So `Ad_k ζ - ζ` is killed by the image of `dμ_x`, whose
  annihilator is `𝔤_x`.
* Differentiating along the one-parameter subgroups of `G_x` gives `⁅𝔤_x, 𝔤_ν⁆ ⊆ 𝔤_x`
  (`lie_mem_isotropy_of_mem_principalPoints`).
* So the Lie algebra of `G_ν` lies in that of the normalizer of `𝔤_x`, and `Ad_k` preserves `𝔤_x`
  for every `k ∈ G_ν` when `G_ν` is connected
  (`adjointContinuousLinearMap_mem_isotropy_of_mem_principalPoints`).

For the coadjoint orbit of `ν` every point is principal, and `𝔤_x = 𝔤_ν` at `x = ν`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `adjointContinuousLinearMap_sub_mem_isotropy_of_mem_principalPoints`: `Ad_k ζ - ζ ∈ 𝔤_x` for
  `k ∈ G_x` and `ζ ∈ 𝔤_ν`.
* `lie_mem_isotropy_of_mem_principalPoints`: `⁅𝔤_x, 𝔤_ν⁆ ⊆ 𝔤_x`.
* `adjointContinuousLinearMap_mem_isotropy_of_mem_principalPoints`: the connected group `G_ν`
  preserves `𝔤_x`.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

open Filter Module MulAction Topology TauCeti.MulAction
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- **The stabilizer of a principal point acts trivially on `𝔤_ν ⧸ 𝔤_x`.** Let `x` be a principal
point of a Hamiltonian space at which the form is nondegenerate, with `ν = μ x`. If `k` fixes `x`
and `ζ` lies in the coadjoint isotropy algebra `𝔤_ν`, then `Ad_k ζ - ζ` lies in the isotropy
algebra `𝔤_x`. -/
theorem adjointContinuousLinearMap_sub_mem_isotropy_of_mem_principalPoints
    (h : σ.IsEquivariantMomentMap μ) {x : M} (hσ : (σ.bilinFormAt x).Nondegenerate)
    (hx : x ∈ principalPoints G M) {k : G} (hk : k ∈ stabilizer G x) {ζ : GroupLieAlgebra I G}
    (hζ : ζ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)) :
    adjointContinuousLinearMap (I := I) k ζ - ζ ∈
      (InfinitesimalAction.fundamental I G I' M).isotropy x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  rw [← h.toIsMomentMap.mem_criticalPoints_iff_mem_isotropy hσ, mem_criticalPoints]
  ext v
  have hk' : k⁻¹ ∈ stabilizer G x := inv_mem hk
  obtain ⟨w, hw, hvw⟩ := ProperSMul.exists_mem_orbitTangent_mfderiv_smul_eq_add I I' hx hk' v
  obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).mp hw
  -- `dμ_x (d(k⁻¹ •) v) = Ad*_{k⁻¹} (dμ_x v)`, read on `ζ`. The differentials at `k⁻¹ • x = x` are
  -- compared as linear maps on the model space `E'`, which is every tangent space by definition.
  have hd : h.differential x v (adjointContinuousLinearMap (I := I) k ζ) =
      h.differential x (v + InfinitesimalAction.fundamental I G I' M ξ x) ζ := by
    have h₁ := congr($(h.differential_smul_mfderiv k⁻¹ x v) ζ)
    rw [coadjointRepresentation_apply, inv_inv] at h₁
    rw [← h₁, ← hvw]
    exact congrArg (fun y : M ↦ (h.differential y : E' →ₗ[ℝ] Dual ℝ (GroupLieAlgebra I G))
      (mfderiv I' I' (fun y : M ↦ k⁻¹ • y) x v) ζ) (mem_stabilizer_iff.mp hk')
  -- `𝔤_ν` pairs to zero with the image under `dμ_x` of the orbit directions:
  -- `dμ_x(ξ_M(x))(ζ) = ⁅ξ, ν⁆ ζ = ν ⁅ζ, ξ⁆ = -⁅ζ, ν⁆ ξ = 0`.
  have hξ : h.differential x (InfinitesimalAction.fundamental I G I' M ξ x) ζ = 0 := by
    have hζξ : μ x ⁅ξ, ζ⁆ = 0 := by
      rw [← Dual.lie_apply_eq_apply_lie, (mem_lieAnnihilator ..).mp hζ, LinearMap.zero_apply]
    rw [h.differential_apply_of_momentCocycle_eq_zero (h.momentCocycle_eq_zero x),
      Dual.lie_apply_eq_apply_lie, ← lie_skew, map_neg, hζξ, neg_zero]
  rw [← h.differential_apply]
  simp only [map_sub, hd, map_add, LinearMap.add_apply, hξ, add_zero, sub_self, zero_apply]

/-- **The isotropy algebra of a principal point is an ideal of `𝔤_ν`.** Let `x` be a principal point
of a Hamiltonian space at which the form is nondegenerate, with `ν = μ x`. Then
`⁅𝔤_x, 𝔤_ν⁆ ⊆ 𝔤_x`. -/
theorem lie_mem_isotropy_of_mem_principalPoints (h : σ.IsEquivariantMomentMap μ) {x : M}
    (hσ : (σ.bilinFormAt x).Nondegenerate) (hx : x ∈ principalPoints G M)
    {ξ ζ : GroupLieAlgebra I G} (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x)
    (hζ : ζ ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ x)) :
    ⁅ξ, ζ⁆ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  -- `⁅ξ, ζ⁆` is the derivative at `0` of the curve `t ↦ Ad_{exp (t ξ)} ζ - ζ` in `𝔤_x`. The tangent
  -- Lie algebra is the model space `E` by definition, and the derivative is taken there.
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let S := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  have hd := (hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) ξ ζ).sub_const ζ
  have hS (t : ℝ) : tangentAd (I := I) (mulInvariantExp (I := I) (t • ξ)) ζ - ζ ∈ S := by
    rw [tangentAd_apply]
    exact h.adjointContinuousLinearMap_sub_mem_isotropy_of_mem_principalPoints hσ hx
      (mem_isotropy_fundamental_iff.mp hξ t) hζ
  refine (Submodule.isClosed_of_finiteDimensional S).mem_of_tendsto hd.tendsto_slope
    (Eventually.of_forall fun t ↦ ?_)
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem (hS t) (hS 0))

/-- **The isotropy algebra of a principal point is stable under `G_ν`.** Let `x` be a principal
point of a Hamiltonian space at which the form is nondegenerate, and suppose that the coadjoint
stabilizer `G_ν` of `ν = μ x` is connected, as it is for a compact connected group. Then `Ad_k`
preserves the isotropy algebra `𝔤_x` for every `k` in `G_ν`. -/
theorem adjointContinuousLinearMap_mem_isotropy_of_mem_principalPoints
    (h : σ.IsEquivariantMomentMap μ) {x : M} (hσ : (σ.bilinFormAt x).Nondegenerate)
    (hx : x ∈ principalPoints G M)
    (hconn : IsPreconnected ((coadjointRepresentation ℝ I G).stabilizer (μ x) : Set G)) {k : G}
    (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (μ x)) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    adjointContinuousLinearMap (I := I) k ξ ∈
      (InfinitesimalAction.fundamental I G I' M).isotropy x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let S := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule.comap
    e.toLinearEquiv.toLinearMap
  -- By connectedness it is enough that the Lie algebra of `G_ν` normalizes `𝔤_x`.
  have hle := le_of_lieSubalgebraOfSubgroup_le (I := I)
    (isClosed_stabilizer_coadjointRepresentation I (μ x)) hconn
    (isClosed_adjointNormalizer S) fun Z hZ ↦ by
      rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
        BoundarylessManifold.isInteriorPoint] at hZ
      refine mem_lieSubalgebraOfSubgroup_adjointNormalizer.mpr fun Y hY ↦ ?_
      rw [← lie_skew]
      refine S.neg_mem ?_
      -- Membership in `S` is membership of the image under `e` in `𝔤_x`, by definition.
      change e ⁅Y, Z⁆ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x
      rw [LieEquiv.map_lie]
      exact h.lie_mem_isotropy_of_mem_principalPoints hσ hx hY hZ
  have hk' := mem_adjointNormalizer_iff_forall_mem.mp (hle hk) (e.symm ξ) (by simpa [S] using hξ)
  have hAd : e (Ad (I := I) k (e.symm ξ)) = adjointContinuousLinearMap (I := I) k ξ := by
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, tangentAd_apply]
    exact congrArg _ (e.apply_symm_apply ξ)
  exact hAd ▸ hk'

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
