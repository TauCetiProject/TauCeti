/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Line projections and orthonormal bases

A symmetric projection has one-dimensional range exactly when it is the rank-one operator of
a unit vector. In a complete space this also characterizes star projections of rank one.

The line projections of a finitely indexed orthonormal basis sum to the identity
(`OrthonormalBasis.sum_rankOne_eq_id`). Conversely, a finite family of line projections summing
to the identity comes from an orthonormal basis (`
exists_orthonormalBasis_eq_rankOne_iff_isSymmetricProjection_and_finrank_range_eq_one_and_sum_eq_one
`).
In a complete space the characterization can be expressed using star projections.
This is a finite operator-sum characterization. An infinite-dimensional basis would require a
convergence statement for partial sums. For a specified finite family of unit vectors,
`TauCeti.exists_orthonormalBasis_of_sum_rankOne_eq_one` recovers the basis with exactly those
vectors. The frame-operator formulation is `TauCeti.exists_orthonormalBasis_of_frameOperator_eq_id`.

Two unit vectors defining the same line projection differ by a scalar of norm one
(`InnerProductSpace.rankOne_self_eq_rankOne_self_iff`). Thus a phase-invariant function on unit
vectors has a well-defined value on each line projection, and the characterization expresses its
basis-sum condition in terms of projections. For this frame-function condition, see A. M. Gleason,
*Measures on the Closed Subspaces of a Hilbert Space*, 1957, §1.

The projection of `w` onto the line `𝕜 ∙ v` has norm `‖⟪v, w⟫‖ / ‖v‖`
(`Submodule.norm_starProjection_singleton_apply`). Composed with a symmetric operator `T`, it is
`x ↦ ‖v‖⁻² ⟪T v, x⟫ v`, of operator norm `‖T v‖ / ‖v‖`
(`LinearMap.IsSymmetric.norm_starProjection_singleton_comp`). In the other order, any continuous
linear map `T` composed with this projection is the normalized rank-one operator
`x ↦ ‖v‖⁻² ⟪v, x⟫ T v` (`ContinuousLinearMap.comp_starProjection_singleton`).
-/

public section

namespace ContinuousLinearMap

open InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A continuous linear operator is a symmetric projection with one-dimensional range exactly
when it is the rank-one operator of a unit vector. -/
theorem isSymmetricProjection_and_finrank_range_eq_one_iff {p : E →L[𝕜] E} :
    p.IsSymmetricProjection ∧ Module.finrank 𝕜 p.range = 1 ↔
      ∃ v : E, ‖v‖ = 1 ∧ p = rankOne 𝕜 v v := by
  constructor
  · rintro ⟨hp, hrank⟩
    let : Nontrivial p.range := Module.nontrivial_of_finrank_eq_succ hrank
    let : NormedSpace ℝ p.range := NormedSpace.restrictScalars ℝ 𝕜 p.range
    obtain ⟨v, hv⟩ := exists_norm_eq p.range zero_le_one
    have hv_unit : ‖(v : E)‖ = 1 := (Submodule.norm_coe v).trans hv
    have hv_ne : (v : E) ≠ 0 := norm_ne_zero_iff.mp (hv_unit.trans_ne one_ne_zero)
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hrank v.property hv_ne
    have hproj := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp
    rw [hspan] at hproj
    obtain ⟨_, hproj⟩ := hproj
    refine ⟨v, hv_unit, coe_inj.mp hproj |>.trans ?_⟩
    rw [Submodule.starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne, hv_unit]
    simp
  · rintro ⟨v, hv, rfl⟩
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    exact ⟨isSymmetricProjection_rankOne_self hv,
      Module.rank_eq_one_iff_finrank_eq_one.mp (rank_rankOne hv_ne hv_ne)⟩

/-- A continuous linear operator is a star projection with one-dimensional range exactly when
it is the rank-one operator of a unit vector. -/
theorem isStarProjection_and_finrank_range_eq_one_iff [CompleteSpace E] {p : E →L[𝕜] E} :
    IsStarProjection p ∧ Module.finrank 𝕜 p.range = 1 ↔
      ∃ v : E, ‖v‖ = 1 ∧ p = rankOne 𝕜 v v := by
  rw [isStarProjection_iff_isSymmetricProjection,
    isSymmetricProjection_and_finrank_range_eq_one_iff]

/-- A continuous linear map `T` composed with the orthogonal projection onto the line `𝕜 ∙ v` is
the normalized rank-one operator `x ↦ ‖v‖⁻² ⟪v, x⟫ T v`. For `v = 0` both sides are `0`. -/
theorem comp_starProjection_singleton {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (v : E) :
    T ∘L (𝕜 ∙ v).starProjection = TauCeti.rankOneDivNormSq 𝕜 (T v) v := by
  ext x
  simp [Submodule.starProjection_singleton, TauCeti.rankOneDivNormSq_apply, div_eq_inv_mul]

end ContinuousLinearMap

namespace TauCeti

open InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A finite family of unit vectors whose rank-one projections sum to the identity forms an
orthonormal basis with those vectors. -/
theorem exists_orthonormalBasis_of_sum_rankOne_eq_one [Fintype ι] {v : ι → E}
    (hv : ∀ i, ‖v i‖ = 1) (hsum : ∑ i, rankOne 𝕜 (v i) (v i) = 1) :
    ∃ b : OrthonormalBasis ι 𝕜 E, ⇑b = v := by
  apply exists_orthonormalBasis_of_frameOperator_eq_id hv
  ext x
  simpa only [sum_apply, rankOne_apply, one_apply_eq_self, frameOperator_apply,
    LinearMap.id_apply] using DFunLike.congr_fun hsum x

/-- A finite family of operators consists of the line projections of an orthonormal basis
exactly when the operators are symmetric projections with one-dimensional ranges and sum to the
identity. -/
theorem
exists_orthonormalBasis_eq_rankOne_iff_isSymmetricProjection_and_finrank_range_eq_one_and_sum_eq_one
    [Fintype ι] {p : ι → E →L[𝕜] E} :
    (∃ b : OrthonormalBasis ι 𝕜 E, ∀ i, p i = rankOne 𝕜 (b i) (b i)) ↔
      (∀ i, (p i).IsSymmetricProjection ∧ Module.finrank 𝕜 (p i).range = 1) ∧ ∑ i, p i = 1 := by
  simp only [ContinuousLinearMap.isSymmetricProjection_and_finrank_range_eq_one_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨fun i ↦ ⟨b i, b.norm_eq_one i, hb i⟩,
      (Finset.sum_congr rfl fun i _ ↦ hb i).trans b.sum_rankOne_eq_id⟩
  · rintro ⟨hunit, hsum⟩
    choose v hv hp using hunit
    simp_rw [hp] at hsum
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_sum_rankOne_eq_one hv hsum
    exact ⟨b, fun i ↦ by simpa only [congrFun hb i] using hp i⟩

/-- A finite family of operators on a complete space consists of the line projections of an
orthonormal basis exactly when the operators are star projections of rank one and sum to the
identity. -/
theorem
    exists_orthonormalBasis_eq_rankOne_iff_isStarProjection_and_finrank_range_eq_one_and_sum_eq_one
    [Fintype ι] [CompleteSpace E] {p : ι → E →L[𝕜] E} :
    (∃ b : OrthonormalBasis ι 𝕜 E, ∀ i, p i = rankOne 𝕜 (b i) (b i)) ↔
      (∀ i, IsStarProjection (p i) ∧ Module.finrank 𝕜 (p i).range = 1) ∧ ∑ i, p i = 1 := by
  simp only [ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection]
  exact (
exists_orthonormalBasis_eq_rankOne_iff_isSymmetricProjection_and_finrank_range_eq_one_and_sum_eq_one
  )

end TauCeti

namespace Submodule

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The projection of `w` onto the line `𝕜 ∙ v` has norm `‖⟪v, w⟫‖ / ‖v‖`. -/
theorem norm_starProjection_singleton_apply (v w : E) :
    ‖(𝕜 ∙ v).starProjection w‖ = ‖⟪v, w⟫_𝕜‖ / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [starProjection_singleton, norm_smul, norm_div, RCLike.norm_ofReal,
    abs_of_nonneg (by positivity)]
  field_simp

end Submodule

namespace LinearMap.IsSymmetric

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The longitudinal part of a symmetric operator.** For a symmetric operator `T`, the projection
onto the line `𝕜 ∙ v` composed with `T` has operator norm `‖T v‖ / ‖v‖`: it is
`x ↦ ‖v‖⁻² ⟪T v, x⟫ v`. -/
theorem norm_starProjection_singleton_comp {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (v : E) : ‖(𝕜 ∙ v).starProjection ∘L T‖ = ‖T v‖ / ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hcomp : InnerProductSpace.rankOne 𝕜 v v ∘L T = InnerProductSpace.rankOne 𝕜 v (T v) := by
    ext x
    simpa using congrArg (· • v) (hT v x).symm
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [Submodule.starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne,
    ContinuousLinearMap.smul_comp, hcomp, norm_smul, InnerProductSpace.norm_rankOne, norm_inv,
    norm_pow, RCLike.norm_ofReal, abs_norm]
  field_simp

end LinearMap.IsSymmetric
