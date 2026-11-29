/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Frame.Basic

/-!
# Line projections and orthonormal bases

An operator is an orthogonal projection onto a line exactly when it is the rank-one operator
of a unit vector (`ContinuousLinearMap.isStarProjection_finrank_range_eq_one_iff`).
The line projections of an orthonormal basis sum to the identity
(`OrthonormalBasis.sum_rankOne_eq_id`), and conversely a
finite family of line projections summing to the identity comes from an orthonormal basis
(`TauCeti.exists_orthonormalBasis_eq_rankOne_iff` and
`TauCeti.exists_orthonormalBasis_eq_rankOne_iff_isStarProjection`).
For a specified family of unit vectors, `TauCeti.exists_orthonormalBasis_of_sum_rankOne_eq_one`
recovers the basis with exactly those vectors. The frame-operator formulation is
`TauCeti.exists_orthonormalBasis_of_frameOperator_eq_id`.

Two unit vectors defining the same line projection differ by a scalar of norm one. Thus a
phase-invariant function on unit vectors has a well-defined value on each line projection, and
the characterization expresses its basis-sum condition in terms of projections. For this
frame-function condition, see A. M. Gleason, *Measures on the Closed Subspaces of a Hilbert
Space*, 1957, §1.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open InnerProductSpace in
/-- An operator is a star projection with one-dimensional range exactly when it is the
rank-one operator of a unit vector. -/
theorem isStarProjection_finrank_range_eq_one_iff [CompleteSpace E]
    {p : E →L[𝕜] E} :
    IsStarProjection p ∧ Module.finrank 𝕜 p.range = 1 ↔
      ∃ v : E, ‖v‖ = 1 ∧ p = rankOne 𝕜 v v := by
  constructor
  · rintro ⟨hp, hrank⟩
    have hpos : 0 < Module.finrank 𝕜 p.range := by simp [hrank]
    let : FiniteDimensional 𝕜 p.range := Module.finite_of_finrank_pos hpos
    let : Nontrivial p.range := Module.finrank_pos_iff.mp hpos
    let : NormedSpace ℝ p.range := NormedSpace.restrictScalars ℝ 𝕜 p.range
    obtain ⟨v, hv⟩ := exists_norm_eq p.range zero_le_one
    have hv0 : (v : E) ≠ 0 := by
      intro h
      have h' : v = 0 := Subtype.ext h
      simp [h'] at hv
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hrank v.property hv0
    have hproj := isStarProjection_iff_eq_starProjection_range.mp hp
    rw [hspan] at hproj
    obtain ⟨_, hproj⟩ := hproj
    refine ⟨v, hv, hproj.trans ?_⟩
    ext x
    exact (Submodule.starProjection_unit_singleton 𝕜 (v := (v : E)) hv x).trans
      (rankOne_apply (𝕜 := 𝕜) (v : E) (v : E) x).symm
  · rintro ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    exact ⟨isStarProjection_rankOne_self hv,
      Module.rank_eq_one_iff_finrank_eq_one.mp (rank_rankOne hv0 hv0)⟩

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

/-- A finite family consists of the projections onto the lines of an orthonormal basis exactly
when each term is the rank-one projection of a unit vector and the terms sum to the identity. -/
theorem exists_orthonormalBasis_eq_rankOne_iff [Fintype ι] {p : ι → E →L[𝕜] E} :
    (∃ b : OrthonormalBasis ι 𝕜 E, ∀ i, p i = rankOne 𝕜 (b i) (b i)) ↔
      (∀ i, ∃ v : E, ‖v‖ = 1 ∧ p i = rankOne 𝕜 v v) ∧ (∑ i, p i = 1) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨fun i ↦ ⟨b i, b.norm_eq_one i, hb i⟩,
      (Finset.sum_congr rfl fun i _ ↦ hb i).trans b.sum_rankOne_eq_id⟩
  · rintro ⟨hunit, hsum⟩
    choose v hv hp using hunit
    simp_rw [hp] at hsum
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_of_sum_rankOne_eq_one hv hsum
    exact ⟨b, fun i ↦ by simpa only [congrFun hb i] using hp i⟩

/-- A finite family of operators consists of the line projections of an orthonormal basis
exactly when the operators are star projections of rank one and sum to the identity. -/
theorem exists_orthonormalBasis_eq_rankOne_iff_isStarProjection [Fintype ι] [CompleteSpace E]
    {p : ι → E →L[𝕜] E} :
    (∃ b : OrthonormalBasis ι 𝕜 E, ∀ i, p i = rankOne 𝕜 (b i) (b i)) ↔
      (∀ i, IsStarProjection (p i) ∧ Module.finrank 𝕜 (p i).range = 1) ∧ ∑ i, p i = 1 := by
  simpa only [ContinuousLinearMap.isStarProjection_finrank_range_eq_one_iff] using
    (exists_orthonormalBasis_eq_rankOne_iff (p := p))

end TauCeti
