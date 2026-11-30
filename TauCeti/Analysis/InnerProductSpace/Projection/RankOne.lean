/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Analysis.InnerProductSpace.RankOne

/-!
# Line projections and orthonormal bases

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
-/

public section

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
