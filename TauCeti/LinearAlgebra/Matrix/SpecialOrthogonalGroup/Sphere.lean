/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.IsometricSMul
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Orbit
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# `SO(n)` on the unit sphere

The special orthogonal group `SO(n) = Matrix.specialOrthogonalGroup ι ℝ`, with `n` the cardinality
of `ι`, acts on `EuclideanSpace ℝ ι` by its linear isometries, `g • x = Matrix.toEuclideanLin g x`.
For `n ≥ 2` it acts transitively on each sphere about the origin, and for `n ≥ 3` the stabilizer
`K_η` of a vector `η` acts transitively on the vectors of a given norm and a given inner product
with `η`. Hence the double cosets `K_η g K_η` are classified by the single number `⟪η, g η⟫`,
which on the unit sphere is the cosine of the angle between `η` and `g η`.

## Main results

* `Matrix.SpecialOrthogonalGroup.exists_smul_eq`: for `n ≥ 2`, two vectors of the same norm are
  related by a rotation.
* `Matrix.SpecialOrthogonalGroup.exists_mul_mul_eq_iff_inner`: for `n ≥ 3`,
  `h ∈ K_η g K_η` exactly when `⟪η, g η⟫ = ⟪η, h η⟫`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, AMS, 1980, §7.

The proofs are adapted from lean-SFVK (https://github.com/bjbraams/lean-SFVK),
`SFVK/Spheres/SphereMeasure.lean`.
-/

public section

open Matrix
open scoped InnerProductSpace Matrix.UnitaryGroup

section Euclidean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthogonality for the standard quadratic form is Euclidean orthogonality. -/
theorem EuclideanSpace.isOrtho_toQuadraticForm'_one_iff (x y : EuclideanSpace ℝ ι) :
    (toQuadraticForm' (1 : Matrix ι ι ℝ)).IsOrtho x.ofLp y.ofLp ↔ ⟪x, y⟫_ℝ = 0 := by
  rw [← QuadraticMap.isOrtho_polarBilin, QuadraticMap.polarBilin_apply_apply,
    TauCeti.polar_toQuadraticForm'_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]
  simp

/-- The standard special orthogonal comparison acts on Euclidean coordinates as the original
automorphism. -/
theorem TauCeti.standardSpecialOrthogonalGroupEquiv_smul
    (e : TauCeti.QuadraticMap.specialOrthogonalGroup (toQuadraticForm' (1 : Matrix ι ι ℝ)))
    (x : EuclideanSpace ℝ ι) :
    TauCeti.standardSpecialOrthogonalGroupEquiv
      ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ) e • x =
        WithLp.toLp 2 ((e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) x.ofLp) := by
  rw [Submonoid.smul_def, Matrix.smul_eq_toEuclideanLin, Matrix.toLpLin_apply,
    TauCeti.coe_standardSpecialOrthogonalGroupEquiv_apply, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_toLinearMap]

end Euclidean

namespace Matrix.SpecialOrthogonalGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transitivity.** For `n ≥ 2`, `SO(n)` carries every vector to every vector of the same
norm. -/
theorem exists_smul_eq (hn : 2 ≤ Fintype.card ι) {η ξ : EuclideanSpace ℝ ι} (h : ‖η‖ = ‖ξ‖) :
    ∃ g : specialOrthogonalGroup ι ℝ, g • η = ξ := by
  obtain ⟨A, hA, hAx⟩ := Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq hn
    (x := η.ofLp) (y := ξ.ofLp)
    (by rw [EuclideanSpace.dotProduct_ofLp_self, EuclideanSpace.dotProduct_ofLp_self, h])
  refine ⟨⟨A, hA⟩, WithLp.ofLp_injective 2 ?_⟩
  rw [WithLp.ofLp_smul, Submonoid.smul_def, Matrix.smul_eq_mulVec]
  exact hAx

/-- For `n ≥ 2`, `SO(n)` acts transitively on the unit sphere. -/
theorem isPretransitive_sphere (hn : 2 ≤ Fintype.card ι) :
    MulAction.IsPretransitive (specialOrthogonalGroup ι ℝ)
      (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := exists_smul_eq hn (η := x) (ξ := y)
      (by rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y])
    refine ⟨g, Subtype.ext ?_⟩
    rw [coe_specialUnitaryGroup_smul_unitSphere_eq_smul]
    exact hg

/-- For `n ≥ 3`, the stabilizer of `η` carries a vector `p` to every vector `q` of the same norm
and the same inner product with `η`. -/
theorem exists_mem_stabilizer_smul_eq (hn : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    {p q : EuclideanSpace ℝ ι} (hnorm : ‖p‖ = ‖q‖) (hinner : ⟪η, p⟫_ℝ = ⟪η, q⟫_ℝ) :
    ∃ k ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η, k • p = q := by
  by_cases hpq : p = q
  · exact ⟨1, Subgroup.one_mem _, by rw [hpq, one_smul]⟩
  let E := EuclideanSpace ℝ ι
  obtain ⟨z, hz₀, hzη, hzq⟩ := TauCeti.exists_ne_zero_inner_eq_zero
    (by rwa [finrank_euclideanSpace]) η q
  have hdη : ⟪p - q, η⟫_ℝ = 0 := by rw [real_inner_comm, inner_sub_right, hinner, sub_self]
  -- the product of the reflections in `z` and in `p - q`
  let Q := toQuadraticForm' (1 : Matrix ι ι ℝ)
  have hQnorm (x : E) : Q x.ofLp = ‖x‖ ^ 2 := by
    rw [TauCeti.toQuadraticForm'_one_apply, EuclideanSpace.dotProduct_ofLp_self]
  have hzQ : Q z.ofLp ≠ 0 := by
    rw [hQnorm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hz₀)
  have hdQ : Q (p.ofLp - q.ofLp) ≠ 0 := by
    rw [← WithLp.ofLp_sub, hQnorm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  let : Invertible (Q z.ofLp) := (isUnit_iff_ne_zero.mpr hzQ).invertible
  let : Invertible (Q (p.ofLp - q.ofLp)) := (isUnit_iff_ne_zero.mpr hdQ).invertible
  let e := QuadraticMap.reflectionPairSpecialOrthogonal Q z.ofLp (p.ofLp - q.ofLp)
  have hQ : Q p.ofLp = Q q.ofLp := by
    rw [hQnorm, hQnorm, hnorm]
  have hdη' : Q.IsOrtho (p.ofLp - q.ofLp) η.ofLp := by
    simpa only [WithLp.ofLp_sub] using
      (EuclideanSpace.isOrtho_toQuadraticForm'_one_iff (p - q) η).mpr hdη
  refine ⟨TauCeti.standardSpecialOrthogonalGroupEquiv
      ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ) e,
    MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩ <;>
    rw [TauCeti.standardSpecialOrthogonalGroupEquiv_smul]
  · rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply,
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _ hdη',
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _
        ((EuclideanSpace.isOrtho_toQuadraticForm'_one_iff _ _).mpr hzη), WithLp.toLp_ofLp]
  · rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply,
      TauCeti.QuadraticMap.reflection_sub_apply_eq_of_map_eq Q _ _ hQ,
      TauCeti.QuadraticMap.reflection_apply_of_isOrtho Q _
        ((EuclideanSpace.isOrtho_toQuadraticForm'_one_iff _ _).mpr hzq), WithLp.toLp_ofLp]

/-- **Double cosets.** For `n ≥ 3` and any vector `η`, `h ∈ K_η g K_η` exactly when
`⟪η, g η⟫ = ⟪η, h η⟫`, where `K_η` is the stabilizer of `η`. -/
theorem exists_mul_mul_eq_iff_inner (hn : 3 ≤ Fintype.card ι) (η : EuclideanSpace ℝ ι)
    (g h : specialOrthogonalGroup ι ℝ) :
    (∃ k₁ ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η,
        ∃ k₂ ∈ MulAction.stabilizer (specialOrthogonalGroup ι ℝ) η, h = k₁ * g * k₂) ↔
      ⟪η, g • η⟫_ℝ = ⟪η, h • η⟫_ℝ := by
  constructor
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    rw [MulAction.mem_stabilizer_iff] at hk₁ hk₂
    rw [mul_smul, mul_smul, hk₂, ← TauCeti.inner_smul_smul_of_isIsometricSMul k₁, hk₁]
  · intro hinner
    obtain ⟨k₁, hk₁, heq⟩ := exists_mem_stabilizer_smul_eq hn η
      ((IsIsometricSMul.norm_smul g η).trans (IsIsometricSMul.norm_smul h η).symm)
      hinner
    refine ⟨k₁, hk₁, (k₁ * g)⁻¹ * h, MulAction.mem_stabilizer_iff.mpr ?_, by group⟩
    rw [mul_smul, ← heq, ← mul_smul k₁, inv_smul_smul]

end Matrix.SpecialOrthogonalGroup
